import WsCore.BlindReview

/-! Replay the shortest counterexample found by the independent retry monitor. -/
open WsCore WsCore.BlindReview

def showTrace (events : List WsEvent) : IO Unit := do
  let mut w := World.init
  IO.println "step  event             retryCount  automatic opens"
  for (e, i) in events.zipIdx do
    unless enabled w e do throw (IO.userError "disabled event")
    let (next, violations) := clStep bugResetOnOpen w e
    let name := (reprStr e).splitOn "." |>.getLast!
    let step := toString (i + 1)
    let label := " ".pushn ' ' (3 - step.length) ++ step ++ "  " ++ name.pushn ' ' (18 - name.length)
    let over := violations.contains .retryBound
    unless next.s.retryCount ≤ maxRetries && over == (i + 1 == events.length) do
      throw (IO.userError "unexpected counter or violation")
    let note := if over then "  <-- retry limit exceeded" else ""
    IO.println s!"{label}{next.s.retryCount}           {next.retries}{note}"
    w := next
  unless w.retries == 4 do throw (IO.userError "expected a fourth automatic open")

#eval do
  let some events := clWitness bugResetOnOpen .retryBound
    | throw (IO.userError "expected a retry counterexample")
  showTrace events
