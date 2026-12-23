import Dns.Proofs
open Dns

/-! Replay the same race with and without an atomic version check at the endpoint.
A fifth plan is available for the recovery experiment. -/
def scenario : Params := ⟨1, 2, 5, 1⟩

def recordAfter (d : Design) (actions : List Act) : Option (List (Option Nat)) :=
  (replay scenario d (init scenario) actions).map Sys.dns

def protectedTrace : List Act :=
  baseEmptyTrace.map fun a => if a == .write 0 2 0 then .reject 0 2 0 else a

def withNewPlan := baseEmptyTrace ++ [.gen 5, .pick 1 5, .write 1 5 0]

-- The outer Option distinguishes an impossible step from a reachable empty record.
example : recordAfter .base baseEmptyTrace = some [none] := by decide
example : recordAfter .recheck baseEmptyTrace = some [none] := by decide
example : recordAfter .cas protectedTrace = some [some 4] := by decide
example : recordAfter .base withNewPlan = some [some 5] := by decide
example : recordAfter .baseReplace baseEmptyTrace = some [none] := by decide
example : recordAfter .baseReplace withNewPlan = none := by decide
example : recordAfter .baseActive baseEmptyTrace = some [none] := by decide
example : recordAfter .baseActive withNewPlan = none := by decide

def showRace (d : Design) (prefixSteps : List Act) : IO Unit := do
  let steps := prefixSteps ++ [Act.gen 5, Act.pick 1 5, Act.write 1 5 0]
  let mut s := init scenario
  let mut cells := [d.name]
  for a in steps do
    let some next := replay scenario d s [a]
      | cells := cells ++ [s!"blocked at {reprStr a}"]
        break
    s := next
    if (match a with | .write .. | .reject .. | .delete .. => true | _ => false) then
      cells := cells ++ [match s.dns.head! with | none => "empty" | some v => s!"v{v}"]
  IO.println (" -> ".intercalate cells)

#eval do
  IO.println "design -> B writes v4 -> A attempts v2 -> delete v1 -> delete v2 -> B attempts v5"
  showRace .base baseEmptyTrace
  showRace .recheck baseEmptyTrace
  showRace .cas protectedTrace
  showRace .baseReplace baseEmptyTrace
  showRace .baseActive baseEmptyTrace
