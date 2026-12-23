import WsCore
/-!
# Negative test for the original disconnect rule
`ts/test/a_baseline.ts` checks that the unsolved goal concerns `retryWaiting`.
-/
open WsCore

theorem v0_disconnect_stops_all (s : WsState) :
    (reduceWsV0 s .disconnect).state.connected = false ∧
    (reduceWsV0 s .disconnect).state.ready = false ∧
    (reduceWsV0 s .disconnect).state.retryWaiting = false ∧
    (reduceWsV0 s .disconnect).state.retryCount = 0 := by
  simp [reduceWsV0, override]
