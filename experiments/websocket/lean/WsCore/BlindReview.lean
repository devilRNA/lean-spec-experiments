import WsCore.Explore
import WsCore.SpecExt
/-! # Properties from the independent WebSocket review

The reviewer received the requirements, baseline model and four properties.
The review checks use the 16 states satisfying `Inv` or a closed-loop search.
The fixtures and requirement numbers are described in the WebSocket experiment notes.

Layout of this file
* §0  constants and helpers taken from the requirement text
* §1  single-step properties (over `invDomain × allEvents`)
* §2  a closed-loop model: reducer + an abstract Wrapper (real sockets / real timers, stale
      events filtered) + requirement monitors, explored breadth-first from `initWs`
* §3  `proposedProps` and `reference_passes`
* §4  wrong reducers: each satisfies the *existing* spec (proved below as `OldSpec`) but is
      rejected by at least one proposed property (proved by `native_decide`)
* §5  evidence used in the incident triage (O3/O4/O5 replays)
-/
namespace WsCore.BlindReview
open WsCore

/-! ## §0 Constants / helpers from the requirement text -/

/-- Req 2: "retrying at most 3 consecutive times". Deliberately a separate constant taken
from the requirement text, not `maxRetries` from the model. -/
def reqRetryLimit : Nat := 3

/-- `connect` / `disconnect` are user actions; everything else comes from the environment. -/
def isUserEvent : WsEvent → Bool
  | .connect | .disconnect => true
  | _ => false

/-! ## §1 Single-step properties -/

/-- Req 3. `disconnect` must release what the state says is held: a current socket
(`connected`) must be closed, a scheduled 1-second timer (`retryWaiting`) must be cancelled,
and the step must not start a new connection or a new timer, nor talk on the socket. -/
def p_disconnect_releases_resources (R : Reducer) : Bool :=
  invDomain.all fun s =>
    let st := R s .disconnect
    (!s.connected || st.effects.contains .closeSocket) &&
    (!s.retryWaiting || st.effects.contains .cancelRetry) &&
    !st.effects.contains .openSocket &&
    !st.effects.contains .scheduleRetry &&
    !st.effects.contains .sendHello

/-- Req 1. (i) The client enters `ready` only on `helloAck` (no other event may turn `ready`
from false to true). (ii) When the socket of a handshaking connection is established
(`socketOpened` while connected and not yet ready) the client sends `hello`. -/
def p_handshake_order (R : Reducer) : Bool :=
  invDomain.all fun s =>
    (allEvents.all fun e => e == .helloAck || s.ready || !(R s e).state.ready) &&
    (!(s.connected && !s.ready) || (R s .socketOpened).effects.contains .sendHello)

/-- Req 2 ("waits 1 second and reconnects"). No environment event other than the 1-second
timer may open a socket: the reaction to `socketOpened` / `helloAck` / `socketClosed`
never contains `openSocket` (in particular, no immediate reconnect on a close). -/
def p_reconnect_only_via_timer (R : Reducer) : Bool :=
  invDomain.all fun s =>
    [WsEvent.socketOpened, .helloAck, .socketClosed].all fun e =>
      !(R s e).effects.contains .openSocket

/-! ## §2 Closed-loop model: reducer + abstract Wrapper + requirement monitors

The Wrapper is modelled only by what the requirements says it does:
* `openSocket` creates a real socket that becomes the *current* one; a previous current
  socket that was not closed stays alive (it is leaked: an orphan).
* `closeSocket` closes the current socket. Events of a non-current socket are filtered.
* `sendHello` writes on the current socket; this is only meaningful once it is established.
* `scheduleRetry` arms one real 1-second timer; `cancelRetry` disarms one.
The environment may deliver: user `connect` / `disconnect` at any time; `socketOpened` once for
a current socket that is opening; `helloAck` once after hello was sent on the current socket;
`socketClosed` for a live current socket; `retryTimerFired` iff a real timer is pending.
None of this refers to the reducer's state, so the environment is *not* constrained by
the reducer's own bookkeeping (that is exactly what the old `violatesAt` assumed). -/

/-- Phase of the Wrapper's current socket. -/
inductive Phase where
  | none | opening | established | helloSent | acked
  deriving DecidableEq, Repr

structure World where
  s : WsState        -- reducer state
  cur : Phase        -- the Wrapper's current socket
  orphans : Nat      -- live sockets that are no longer current (leaked)
  timers : Nat       -- pending real reconnect timers
  retries : Nat      -- monitor: automatic reconnects since last helloAck / user action (capped)
  stopped : Bool     -- monitor: user called disconnect and has not called connect since
  deriving DecidableEq, Repr

def World.init : World := ⟨initWs, .none, 0, 0, 0, false⟩

/-- Events the real environment / user can deliver in world `w`. -/
def enabled (w : World) : WsEvent → Bool
  | .connect | .disconnect => true
  | .socketOpened => w.cur == .opening
  | .helloAck => w.cur == .helloSent
  | .socketClosed => w.cur != .none
  | .retryTimerFired => w.timers > 0

/-- What the event itself did to the real resources before the reducer reacts. -/
def envPre (w : World) : WsEvent → World
  | .socketOpened => { w with cur := .established }
  | .helloAck => { w with cur := .acked }
  | .socketClosed => { w with cur := .none }
  | .retryTimerFired => { w with timers := w.timers - 1 }
  | _ => w

/-- Wrapper executes one effect; the Bool turns false if hello is written on a socket that
is not freshly established (not yet open, already greeted, or absent). -/
def execEffect (acc : World × Bool) : WsEffect → World × Bool
  | .openSocket =>
      let w := acc.1
      ({ w with cur := .opening, orphans := if w.cur == .none then w.orphans else w.orphans + 1 },
       acc.2)
  | .closeSocket => ({ acc.1 with cur := .none }, acc.2)
  | .sendHello =>
      if acc.1.cur == .established then ({ acc.1 with cur := .helloSent }, acc.2)
      else (acc.1, false)
  | .scheduleRetry => ({ acc.1 with timers := acc.1.timers + 1 }, acc.2)
  | .cancelRetry => ({ acc.1 with timers := acc.1.timers - 1 }, acc.2)

/-- Kinds of closed-loop violations; each is tied to one requirement sentence (§3). -/
inductive Viol where
  | coherence        -- state meaning ≠ real resources
  | assumption       -- an event the real environment can deliver violates `violatesAt`
  | handshake        -- Req 1
  | retryBound       -- Req 2, "at most 3 consecutive times"
  | retryObligation  -- Req 2, "waits 1 second and reconnects automatically"
  | stopObligation   -- Req 3
  deriving DecidableEq, Repr

/-- One closed-loop step for an enabled event: returns the next world and the violations. -/
def clStep (R : Reducer) (w : World) (e : WsEvent) : World × List Viol :=
  let st := R w.s e
  let w1 := envPre w e
  let r := st.effects.foldl execEffect (w1, true)
  let w2 := r.1
  let helloOk := r.2
  let s' := st.state
  -- automatic (non-user) socket openings in this step
  let autoOpens := if isUserEvent e then 0 else st.effects.count .openSocket
  -- consecutive automatic reconnects: the run of retries is broken by a completed handshake
  -- (`helloAck`), by `disconnect`, or by a user `connect` that actually opens a new socket.
  -- A `connect` that opens nothing (e.g. ignored while already connecting) does not reset it.
  let resets := e == .helloAck || e == .disconnect ||
    (e == .connect && st.effects.contains .openSocket)
  let retries' := (if resets then 0 else w.retries) + autoOpens
  let stopped' := if e == .disconnect then true else if e == .connect then false else w.stopped
  let w3 : World := { w2 with s := s', retries := min retries' (reqRetryLimit + 1),
                              stopped := stopped' }
  let coherent :=
    (s'.connected == (w3.cur != .none)) &&      -- "connected (a current socket exists)"
    (s'.retryWaiting == (w3.timers > 0)) &&     -- "retryWaiting (a 1-second timer is scheduled)"
    decide (w3.timers ≤ 1) && w3.orphans == 0
  let assumptionOk := (violatesAt w.s e).isEmpty
  let handshakeOk :=
    helloOk &&                                  -- hello only on an established socket
    w3.cur != .established &&                   -- an established socket is greeted at once
    (s'.ready == (w3.cur == .acked))            -- ready ⇔ helloAck received on current socket
  let boundOk := decide (retries' ≤ reqRetryLimit)
  -- a retry is still owed: the user has not disconnected and fewer than 3 consecutive retries
  let retryOwed := !w.stopped && decide (w.retries < reqRetryLimit)
  let obligationOk :=
    (autoOpens == 0 || e == .retryTimerFired) &&           -- reconnect only after the 1 s wait
    (!(e == .socketClosed && retryOwed) || w3.timers > 0) && -- unexpected close: schedule the wait
    (!(e == .retryTimerFired && retryOwed) || w3.cur == .opening) -- wait over: reconnect
  let stopOk :=
    (!(e == .disconnect) || (w3.cur == .none && w3.orphans == 0 && w3.timers == 0)) &&
    (!stopped' || !(st.effects.contains .openSocket || st.effects.contains .scheduleRetry))
  let vs :=
    (if coherent then [] else [Viol.coherence]) ++
    (if assumptionOk then [] else [Viol.assumption]) ++
    (if handshakeOk then [] else [Viol.handshake]) ++
    (if boundOk then [] else [Viol.retryBound]) ++
    (if obligationOk then [] else [Viol.retryObligation]) ++
    (if stopOk then [] else [Viol.stopObligation])
  (w3, vs)

def addNew {α} [BEq α] (acc : List α) (xs : List α) : List α :=
  xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc

/-- Breadth-first exploration of the closed loop from `World.init`, at most `n` layers.
Returns the violations found and whether a fixpoint was reached (frontier empty), in which
case the result covers traces of every length. -/
def clExploreAux (R : Reducer) : Nat → List World → List World → List Viol → List Viol × Bool
  | 0, _, _, vs => (vs, false)
  | n+1, frontier, visited, vs =>
    let outs := frontier.flatMap fun w => (allEvents.filter (enabled w)).map (clStep R w)
    let vs' := outs.foldl (fun acc o => addNew acc o.2) vs
    let r := outs.foldl (fun (acc : List World × List World) o =>
        if acc.2.contains o.1 then acc else (acc.1 ++ [o.1], acc.2 ++ [o.1])) ([], visited)
    if r.1.isEmpty then (vs', true) else clExploreAux R n r.1 r.2 vs'

/-- Depth bound (events). 14 ≥ the 10-event witness needed for the longest gap below. -/
def clDepth : Nat := 14

def clExplore (R : Reducer) : List Viol × Bool :=
  clExploreAux R clDepth [World.init] [World.init] []

def clOk (v : Viol) (R : Reducer) : Bool := !(clExplore R).1.contains v

/-! ## §3 Proposed properties -/

/-- name, requirement sentence it formalizes, check -/
def proposedProps : List (String × String × (Reducer → Bool)) := [
  ("p_disconnect_releases_resources",
   "Req 3: After the user calls `disconnect`, the client stops the connection and stops automatic reconnection.",
   p_disconnect_releases_resources),
  ("p_handshake_order",
   "Req 1: After the WebSocket connection is established, the client sends `hello`; only after receiving `helloAck` does it enter the ready (can-communicate) state.",
   p_handshake_order),
  ("p_reconnect_only_via_timer",
   "Req 2: On an unexpected disconnection, the client waits 1 second and reconnects automatically.",
   p_reconnect_only_via_timer),
  ("cl_resource_coherence",
   "Architecture: `connected` (a current socket exists), `retryWaiting` (a 1-second reconnect timer is scheduled); the Wrapper executes the effects. => state and real resources agree, no leaked socket/timer.",
   clOk .coherence),
  ("cl_env_assumptions_discharged",
   "Architecture: a Wrapper executes the effects and filters events of non-current sockets. => with such a Wrapper, every event the environment can deliver satisfies `violatesAt` (noAckWhileDisconnected, noSpuriousTimer).",
   clOk .assumption),
  ("cl_handshake",
   "Req 1: After the WebSocket connection is established, the client sends `hello`; only after receiving `helloAck` does it enter the ready (can-communicate) state.",
   clOk .handshake),
  ("cl_retry_bound",
   "Req 2: ... retrying at most 3 consecutive times (consecutive = no completed handshake, no disconnect and no user connect that opens a socket in between).",
   clOk .retryBound),
  ("cl_retry_obligation",
   "Req 2: On an unexpected disconnection, the client waits 1 second and reconnects automatically (up to 3 consecutive times).",
   clOk .retryObligation),
  ("cl_disconnect_stops",
   "Req 3: After the user calls `disconnect`, the client stops the connection and stops automatic reconnection (until the user connects again).",
   clOk .stopObligation)
]

/-- Every proposed property must hold for the reference model. -/
theorem reference_passes : proposedProps.all (fun p => p.2.2 reduceWs) = true := by native_decide

/-- For the reference model the closed-loop exploration reaches a fixpoint within the bound,
so the `cl_*` properties hold for event sequences of *every* length, not just ≤ `clDepth`. -/
theorem reference_closed_loop_exhaustive : (clExplore reduceWs).2 = true := by native_decide

/-- Names of the proposed properties a reducer fails. -/
def failing (R : Reducer) : List String :=
  (proposedProps.filter fun p => !p.2.2 R).map (·.1)

/-! ## §4 Wrong reducers that satisfy the existing spec

`OldSpec R` is the existing spec (Spec.lean / Env.lean) restated for an arbitrary reducer.
`inv_run` for `R` follows from `inv_init` and `inv_step`. -/

structure OldSpec (R : Reducer) : Prop where
  inv_step : ∀ s e, Inv s → Inv (R s e).state
  disconnect_stops_all : ∀ s,
    (R s .disconnect).state.connected = false ∧ (R s .disconnect).state.ready = false ∧
    (R s .disconnect).state.retryWaiting = false ∧ (R s .disconnect).state.retryCount = 0
  sendHello_only_connected : ∀ s e, WsEffect.sendHello ∈ (R s e).effects → s.connected = true
  retry_safe_under_contract : ∀ s, Inv s → violatesAt s .retryTimerFired = [] →
    s.connected = false ∧ (R s .retryTimerFired).effects = [.openSocket]

theorem oldSpec_reference : OldSpec reduceWs :=
  ⟨inv_step, disconnect_stops_all, sendHello_only_connected,
   fun _ h1 h2 => retry_safe_under_contract h1 h2⟩

/-- The old `inv_run` follows for any reducer satisfying `OldSpec`. -/
theorem OldSpec.inv_run {R : Reducer} (h : OldSpec R) (evs : List WsEvent) :
    Inv (runFrom R initWs evs) := by
  suffices ∀ s, Inv s → Inv (runFrom R s evs) from this _ inv_init
  induction evs with
  | nil => intro s hs; exact hs
  | cons e es ih => intro s hs; exact ih _ (h.inv_step s e hs)

/-- Gap 1 / O5: `disconnect` resets the state but forgets `cancelRetry`. -/
def bugNoCancelOnDisconnect : Reducer :=
  override reduceWs .disconnect fun s =>
    ⟨⟨false, false, false, 0⟩, if s.connected then [.closeSocket] else []⟩

/-- Gap 1: `disconnect` resets the state but forgets `closeSocket`. -/
def bugNoCloseOnDisconnect : Reducer :=
  override reduceWs .disconnect fun s =>
    ⟨⟨false, false, false, 0⟩, if s.retryWaiting then [.cancelRetry] else []⟩

/-- Gap 1: user `connect` while a retry timer is pending does not cancel it
(the stale timer later opens a second socket). -/
def bugConnectNoCancel : Reducer :=
  override reduceWs .connect fun s =>
    if s.connected then ⟨s, []⟩ else ⟨⟨true, false, false, 0⟩, [.openSocket]⟩

/-- Gap 1: `connect` while connected opens another socket without closing the old one. -/
def bugConnectLeaksSocket : Reducer :=
  override reduceWs .connect fun s =>
    ⟨⟨true, false, false, 0⟩, (if s.retryWaiting then [.cancelRetry] else []) ++ [.openSocket]⟩

/-- Gap 2: the client is ready as soon as the socket opens (no wait for `helloAck`). -/
def bugReadyOnOpen : Reducer :=
  override reduceWs .socketOpened fun s =>
    if s.connected then ⟨{ s with ready := true }, [.sendHello]⟩ else ⟨s, []⟩

/-- Gap 2: hello is never sent. -/
def bugNoHello : Reducer :=
  override reduceWs .socketOpened fun s => ⟨s, []⟩

/-- Gap 3: reconnect immediately on close (no 1-second wait). -/
def bugImmediateReconnect : Reducer :=
  override reduceWs .socketClosed fun s =>
    if s.connected then
      if s.retryCount ≥ 3 then ⟨{ s with connected := false, ready := false }, []⟩
      else ⟨⟨true, false, false, s.retryCount + 1⟩, [.openSocket]⟩
    else ⟨s, []⟩

/-- Gap 3: state says "waiting for the retry timer" but no timer is scheduled (stuck). -/
def bugForgetSchedule : Reducer :=
  override reduceWs .socketClosed fun s =>
    if s.connected then
      if s.retryCount ≥ 3 then ⟨{ s with connected := false, ready := false }, []⟩
      else ⟨⟨false, false, true, s.retryCount + 1⟩, []⟩
    else ⟨s, []⟩

/-- Gap 3: never reconnects automatically. -/
def bugNeverRetry : Reducer :=
  override reduceWs .socketClosed fun s =>
    if s.connected then ⟨{ s with connected := false, ready := false }, []⟩ else ⟨s, []⟩

/-- Gap 3 (requires the "up to 3" reading): gives up after 2 retries. -/
def bugTwoRetries : Reducer := reduceWsM 2

/-- Gap 4: the counter is never incremented, so `retryCount ≤ 3` holds but retries are unbounded. -/
def bugNeverCount : Reducer :=
  override reduceWs .socketClosed fun s =>
    if s.connected then ⟨⟨false, false, true, s.retryCount⟩, [.scheduleRetry]⟩ else ⟨s, []⟩

/-- Gap 4: counter reset when the TCP socket opens, not when the handshake completes; a server
that accepts and then drops the socket before `helloAck` is retried forever. -/
def bugResetOnOpen : Reducer :=
  override reduceWs .socketOpened fun s =>
    if s.connected then ⟨{ s with retryCount := 0 }, [.sendHello]⟩ else ⟨s, []⟩

/-- Gap 5: the counter is never reset after a successful handshake: after 3 lifetime
retries the client never reconnects automatically again. -/
def bugNoResetOnReady : Reducer :=
  override reduceWs .helloAck fun s =>
    if s.connected then ⟨{ s with ready := true }, []⟩ else ⟨s, []⟩

/-- Tactic used for all `OldSpec` proofs below. -/
macro "old_spec_tac" bug:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e h
    obtain ⟨h1, h2, h3⟩ := h
    rcases s with ⟨c, r, w, k⟩
    cases e <;> simp only [$bug:ident, override, reduceWs, reduceWsM] <;>
      constructor <;> grind [maxRetries]
  · intro s
    rcases s with ⟨c, r, w, k⟩
    simp [$bug:ident, override, reduceWs, reduceWsM]
  · intro s e h
    rcases s with ⟨c, r, w, k⟩
    cases e <;> simp only [$bug:ident, override, reduceWs, reduceWsM] at h <;> grind
  · intro s hinv h
    obtain ⟨_, h2, _⟩ := hinv
    rcases s with ⟨c, r, w, k⟩
    simp only [violatesAt] at h
    cases w <;> cases c <;> simp_all [$bug:ident, override, reduceWs, reduceWsM]))

theorem oldSpec_bugNoCancelOnDisconnect : OldSpec bugNoCancelOnDisconnect := by
  old_spec_tac bugNoCancelOnDisconnect
theorem oldSpec_bugNoCloseOnDisconnect : OldSpec bugNoCloseOnDisconnect := by
  old_spec_tac bugNoCloseOnDisconnect
theorem oldSpec_bugConnectNoCancel : OldSpec bugConnectNoCancel := by
  old_spec_tac bugConnectNoCancel
theorem oldSpec_bugConnectLeaksSocket : OldSpec bugConnectLeaksSocket := by
  old_spec_tac bugConnectLeaksSocket
theorem oldSpec_bugReadyOnOpen : OldSpec bugReadyOnOpen := by
  old_spec_tac bugReadyOnOpen
theorem oldSpec_bugNoHello : OldSpec bugNoHello := by
  old_spec_tac bugNoHello
theorem oldSpec_bugImmediateReconnect : OldSpec bugImmediateReconnect := by
  old_spec_tac bugImmediateReconnect
theorem oldSpec_bugForgetSchedule : OldSpec bugForgetSchedule := by
  old_spec_tac bugForgetSchedule
theorem oldSpec_bugNeverRetry : OldSpec bugNeverRetry := by
  old_spec_tac bugNeverRetry
theorem oldSpec_bugTwoRetries : OldSpec bugTwoRetries := by
  old_spec_tac bugTwoRetries
theorem oldSpec_bugNeverCount : OldSpec bugNeverCount := by
  old_spec_tac bugNeverCount
theorem oldSpec_bugResetOnOpen : OldSpec bugResetOnOpen := by
  old_spec_tac bugResetOnOpen
theorem oldSpec_bugNoResetOnReady : OldSpec bugNoResetOnReady := by
  old_spec_tac bugNoResetOnReady

/-- All wrong reducers with a label. -/
def wrongReducers : List (String × Reducer) := [
  ("bugNoCancelOnDisconnect", bugNoCancelOnDisconnect),
  ("bugNoCloseOnDisconnect", bugNoCloseOnDisconnect),
  ("bugConnectNoCancel", bugConnectNoCancel),
  ("bugConnectLeaksSocket", bugConnectLeaksSocket),
  ("bugReadyOnOpen", bugReadyOnOpen),
  ("bugNoHello", bugNoHello),
  ("bugImmediateReconnect", bugImmediateReconnect),
  ("bugForgetSchedule", bugForgetSchedule),
  ("bugNeverRetry", bugNeverRetry),
  ("bugTwoRetries", bugTwoRetries),
  ("bugNeverCount", bugNeverCount),
  ("bugResetOnOpen", bugResetOnOpen),
  ("bugNoResetOnReady", bugNoResetOnReady)
]

/-- Every wrong reducer fails at least one proposed property. -/
theorem wrong_reducers_rejected :
    wrongReducers.all (fun b => !(failing b.2).isEmpty) = true := by native_decide

-- Which proposed properties each wrong reducer fails:
#eval wrongReducers.map fun b => (b.1, failing b.2)

/-- The property each wrong reducer was built to escape the old spec for, and that rejects it. -/
def intendedRejection : List (String × String) := [
  ("bugNoCancelOnDisconnect", "p_disconnect_releases_resources"),
  ("bugNoCancelOnDisconnect", "cl_env_assumptions_discharged"),
  ("bugNoCloseOnDisconnect", "p_disconnect_releases_resources"),
  ("bugConnectNoCancel", "cl_resource_coherence"),
  ("bugConnectNoCancel", "cl_env_assumptions_discharged"),
  ("bugConnectLeaksSocket", "cl_resource_coherence"),
  ("bugReadyOnOpen", "p_handshake_order"),
  ("bugNoHello", "cl_handshake"),
  ("bugImmediateReconnect", "p_reconnect_only_via_timer"),
  ("bugForgetSchedule", "cl_retry_obligation"),
  ("bugNeverRetry", "cl_retry_obligation"),
  ("bugTwoRetries", "cl_retry_obligation"),
  ("bugNeverCount", "cl_retry_bound"),
  ("bugResetOnOpen", "cl_retry_bound"),
  ("bugNoResetOnReady", "cl_retry_obligation")
]

/-- Shortest closed-loop event trace (≤ `n` events) that produces a violation of kind `v`. -/
def clWitnessAux (R : Reducer) (v : Viol) :
    Nat → List (World × List WsEvent) → List World → Option (List WsEvent)
  | 0, _, _ => none
  | n+1, frontier, visited =>
    let outs := frontier.flatMap fun (w, p) =>
      (allEvents.filter (enabled w)).map fun e => (clStep R w e, p ++ [e])
    match outs.find? (fun o => o.1.2.contains v) with
    | some o => some o.2
    | none =>
      let r := outs.foldl (fun (acc : List (World × List WsEvent) × List World) o =>
        if acc.2.contains o.1.1 then acc else (acc.1 ++ [(o.1.1, o.2)], acc.2 ++ [o.1.1]))
        ([], visited)
      clWitnessAux R v n r.1 r.2

def clWitness (R : Reducer) (v : Viol) : Option (List WsEvent) :=
  clWitnessAux R v clDepth [(World.init, [])] [World.init]

-- Shortest counterexample traces (closed loop) for the retry-related wrong reducers:
#eval [("bugNoCancelOnDisconnect", clWitness bugNoCancelOnDisconnect .assumption),
       ("bugConnectNoCancel", clWitness bugConnectNoCancel .assumption),
       ("bugImmediateReconnect", clWitness bugImmediateReconnect .retryObligation),
       ("bugTwoRetries", clWitness bugTwoRetries .retryObligation),
       ("bugNeverCount", clWitness bugNeverCount .retryBound),
       ("bugResetOnOpen", clWitness bugResetOnOpen .retryBound),
       ("bugNoResetOnReady", clWitness bugNoResetOnReady .retryObligation)]

theorem intended_rejections_hold :
    intendedRejection.all (fun (b, p) =>
      match wrongReducers.lookup b with
      | some R => (failing R).contains p
      | none => false) = true := by native_decide

/-! ### The properties are about behaviour, not about `reduceWs`'s code

Behaviourally acceptable variants that differ from `reduceWs` in code pass every proposed
property (so the properties do not simply restate the reference). -/

/-- Defensive variant: a timer event outside `retryWaiting` is ignored. -/
def okGuardedTimer : Reducer :=
  override reduceWs .retryTimerFired fun s =>
    if s.retryWaiting then ⟨{ s with connected := true, ready := false, retryWaiting := false },
                             [.openSocket]⟩
    else ⟨s, []⟩

/-- Effect order swapped on `connect` (open first, then cancel the timer). -/
def okConnectOrder : Reducer :=
  override reduceWs .connect fun s =>
    if s.connected then ⟨s, []⟩
    else ⟨⟨true, false, false, 0⟩, [.openSocket] ++ (if s.retryWaiting then [.cancelRetry] else [])⟩

/-- `connect` while connected restarts the connection (close old socket, open a new one). -/
def okConnectRestarts : Reducer :=
  override reduceWs .connect fun s =>
    ⟨⟨true, false, false, 0⟩,
      (if s.connected then [.closeSocket] else []) ++
      (if s.retryWaiting then [.cancelRetry] else []) ++ [.openSocket]⟩

/-- Retries counted when the timer fires instead of when the socket closes. (This variant does
NOT satisfy the old `inv_step`, which quantifies over unreachable states too.) -/
def okCountOnFire : Reducer := fun s e =>
  match e with
  | .socketClosed =>
      if s.connected then
        if s.retryCount ≥ 3 then ⟨{ s with connected := false, ready := false }, []⟩
        else ⟨⟨false, false, true, s.retryCount⟩, [.scheduleRetry]⟩
      else ⟨s, []⟩
  | .retryTimerFired =>
      ⟨⟨true, false, false, s.retryCount + 1⟩, [.openSocket]⟩
  | _ => reduceWs s e

/-- The defensive variant still satisfies the whole existing spec. -/
theorem oldSpec_okGuardedTimer : OldSpec okGuardedTimer := by
  old_spec_tac okGuardedTimer

def acceptableVariants : List (String × Reducer) := [
  ("okGuardedTimer", okGuardedTimer), ("okConnectOrder", okConnectOrder),
  ("okConnectRestarts", okConnectRestarts), ("okCountOnFire", okCountOnFire)]

theorem acceptable_variants_pass :
    acceptableVariants.all (fun v => (failing v.2).isEmpty) = true := by native_decide

/-! ### Recommendation (NOT a requirement property, hence not in `proposedProps`)

Robustness against a Wrapper that violates `noSpuriousTimer` (O3): a timer event that arrives
while no retry is pending must have no effect. The reference model fails it by design (its
`retryTimerFired` is unguarded); `okGuardedTimer` passes it and still passes every proposed
property and `retry_safe_under_contract`. -/
def r_spurious_timer_ignored (R : Reducer) : Bool :=
  invDomain.all fun s => s.retryWaiting || ((R s .retryTimerFired).effects.isEmpty &&
    (R s .retryTimerFired).state == s)

#eval (r_spurious_timer_ignored reduceWs, r_spurious_timer_ignored okGuardedTimer)

/-! ## §5 Evidence for the incident triage -/

/-- Replay a log: for each event, the reducer output and the assumption check. -/
def replay (R : Reducer) : WsState → List WsEvent → List (WsEvent × WsState × List WsEffect × List Assumption)
  | _, [] => []
  | s, e :: es => (e, (R s e).state, (R s e).effects, violatesAt s e) :: replay R (R s e).state es

/-- The O3 / O5 runtime log. -/
def incidentLog : List WsEvent :=
  [.connect, .socketOpened, .helloAck, .socketClosed, .disconnect, .retryTimerFired,
   .socketOpened, .helloAck]

-- O3: the reference model emits `cancelRetry` at #4; `retryTimerFired` at #5 then violates
-- noSpuriousTimer, so if O3's model is the reference, the Wrapper dropped the cancellation.
#eval replay reduceWs initWs incidentLog
-- O5: `bugNoCancelOnDisconnect` reproduces O5's reducer output at #4 exactly
-- (state all-false / 0, effects []).
#eval replay bugNoCancelOnDisconnect initWs incidentLog

/-- O4: shortest witness that executes the give-up branch (retryCount ≥ 3 on socketClosed). -/
def giveUpWitness : List WsEvent :=
  [.connect, .socketClosed, .retryTimerFired, .socketClosed, .retryTimerFired,
   .socketClosed, .retryTimerFired, .socketClosed]

/-- `true` iff the reducer, in state `s`, takes the give-up branch on event `e`. -/
def hitsGiveUp (s : WsState) (e : WsEvent) : Bool :=
  e == .socketClosed && s.connected && decide (s.retryCount ≥ maxRetries)

theorem giveUpWitness_hits :
    hitsGiveUp (runWs giveUpWitness.dropLast) .socketClosed = true := by native_decide

/-- O4: probability that a random length-`n` trace from `initWs` executes the give-up branch
at least once, when every step draws uniformly from `pool s`. Dynamic programming over
(state, already-hit) pairs; Float is fine here, this is evidence, not a proof. -/
def hitProb (pool : WsState → List WsEvent) : Nat → List (WsState × Bool × Float) → Float
  | 0, dist => (dist.filter (·.2.1)).foldl (fun a x => a + x.2.2) 0
  | n+1, dist =>
    let nxt := dist.flatMap fun (s, hit, p) =>
      let evs := pool s
      evs.map fun e => ((reduceWs s e).state, hit || hitsGiveUp s e, p / evs.length.toFloat)
    let merged := nxt.foldl (fun (acc : List (WsState × Bool × Float)) (s, h, p) =>
      if acc.any (fun x => x.1 == s && x.2.1 == h) then
        acc.map fun x => if x.1 == s && x.2.1 == h then (x.1, x.2.1, x.2.2 + p) else x
      else acc ++ [(s, h, p)]) []
    hitProb pool n merged

/-- Uniform over all 6 events (unconstrained random generator). -/
def poolAll : WsState → List WsEvent := fun _ => allEvents
/-- Uniform over the events allowed by the environment assumptions (`violatesAt = []`). -/
def poolEnv : WsState → List WsEvent :=
  fun s => allEvents.filter fun e => (violatesAt s e).isEmpty

/-- P(at least one of `runs` independent traces hits the branch). -/
def atLeastOnce (p : Float) (runs : Nat) : Float := 1 - (1 - p) ^ runs.toFloat

-- O4: per-trace probability and probability over 20 runs, 10 steps each
#eval let p := hitProb poolAll 10 [(initWs, false, 1)]; (p, atLeastOnce p 20)
#eval let p := hitProb poolEnv 10 [(initWs, false, 1)]; (p, atLeastOnce p 20)

end WsCore.BlindReview
