import WsCore
import WsCore.Mutants
import WsCore.BlindReview
/-! Cross-check proposed properties against the held-out mutants and vice versa. -/
open WsCore

def mark (b : Bool) : String := if b then "." else "X"

#eval do
  let props := BlindReview.proposedProps
  IO.println s!"proposed properties: {props.length}"
  for (n, _, p) in props do
    IO.println s!"  {mark (p reduceWs)} reference  {n}"
  IO.println ""
  for m in mutants do
    let killers := props.filterMap fun (x : String × String × (Reducer → Bool)) =>
      if x.2.2 m.R then none else some x.1
    IO.println s!"{m.name} [{m.kind}] killed by {killers.length}: {killers}"

#guard (mutants.filter fun m => m.kind == "bug" &&
  BlindReview.proposedProps.any (fun p => !p.2.2 m.R)).length == 9
#guard (BlindReview.wrongReducers.filter fun m => props.all (fun p => p.check m.2)).map Prod.fst ==
  ["bugReadyOnOpen", "bugNoHello", "bugResetOnOpen"]

#eval do
  IO.println "\n--- reviewer's reducers × our 13 properties ---"
  for (n, R) in BlindReview.wrongReducers ++ BlindReview.acceptableVariants do
    let fails := props.filterMap fun (p : PropCheck) => if p.check R then none else some p.id
    IO.println s!"{n}: fails {fails.length}: {fails}"
