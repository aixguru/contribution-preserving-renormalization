module
import Lake.Check.Compare
import Lake.Check.Axioms
import Lean.Util.FoldConsts
open Lean
set_option linter.deprecated false
def targets : Array Name := #[ `Wells.ContributionField.phase_coordinate_bijective,  `Wells.ContributionField.forest_renormalized_bounded_ball,  `Wells.ContributionField.phase_compact_vertex_bound,  `Wells.ContributionField.spectator_counterexample_exists,  `Wells.ContributionField.pe_ledger_reconstruct,  `Wells.ContributionField.pe_actual_response_integral]
def fixedDefinitions : Array Name := #[ `Wells.ContributionField.forestChartPrescription,  `Wells.ContributionField.correctedChartIntegral,  `Wells.ContributionField.combinedFactorizationDefect,  `Wells.ContributionField.peGraphResponse,  `Wells.ContributionField.peLedgerShare]
def legal : Array Name := #[ `propext,  `Quot.sound,  `Classical.choice]
def primitives : Array Name := #[ `Nat.add,  `Nat.sub,  `Nat.mul,  `Nat.pow,  `Nat.gcd,  `Nat.div,  `Nat.mod,  `Nat.beq,  `Nat.ble,  `Nat.land,  `Nat.lor,  `Nat.xor,  `Nat.shiftLeft,  `Nat.shiftRight,  `String.ofList,  `Char.ofNat,  `List,  `eagerReduce,  `Nat,  `String,  `String.mk,  `Char,  `optParam,  `autoParam,  `semiOutParam,  `outParam]

public def main : IO UInt32 := do
  let ch ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk "Challenge.export" .read)
  let so ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk "Solution.export" .read)
  for n in targets do
    let some a := ch.constMap[n]? | throw (IO.userError s!"missing Challenge {n}")
    let some b := so.constMap[n]? | throw (IO.userError s!"missing Solution {n}")
    IO.println s!"THEOREM_TYPE {n} {a.type == b.type}"
  for n in fixedDefinitions do
    let some a := ch.constMap[n]? | throw (IO.userError s!"missing Challenge {n}")
    let some b := so.constMap[n]? | throw (IO.userError s!"missing Solution {n}")
    IO.println s!"FIXED_DEFINITION {n} type={a.type == b.type} body={a.value? == b.value?}"
  let mut work : Array Name := primitives
  let mut checked : Std.HashSet Name := {}
  let skip := Std.HashSet.ofArray (targets ++ legal)
  for n in targets ++ legal do
    let some a := ch.constMap[n]? | throw (IO.userError s!"missing Challenge {n}")
    work := work ++ a.type.getUsedConstants
  let mut mismatches : Nat := 0
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if checked.contains n then continue
    checked := checked.insert n
    match ch.constMap[n]?, so.constMap[n]? with
    | some a, some b =>
      if !skip.contains n && a != b then
        mismatches := mismatches + 1
        if mismatches ≤ 40 then
          IO.println s!"DEPENDENCY_MISMATCH {n} type={a.type == b.type} body={a.value? == b.value?}"
      if skip.contains n then
        work := work ++ a.type.getUsedConstants
      else
        let refs := (Lake.Check.runForUsedConsts a (fun k => modify (·.push k)) : StateM (Array Name) Unit).run' #[]
        work := work ++ refs
    | _, _ =>
      mismatches := mismatches + 1
      if mismatches ≤ 40 then
        IO.println s!"DEPENDENCY_MISSING {n}"
  IO.println s!"DEPENDENCY_MISMATCH_COUNT {mismatches}"
  match Lake.Check.compareAt ch so (targets ++ legal) #[] primitives with
  | .error e => IO.eprintln s!"PINNED_COMPARATOR_MATCH_FAILED {e}"; return 1
  | .ok _ => IO.println "PINNED_COMPARATOR_MATCH_PASSED"
  match Lake.Check.checkAxioms so targets fixedDefinitions legal with
  | .error e => IO.eprintln s!"PINNED_AXIOM_CHECK_FAILED {e}"; return 1
  | .ok _ => IO.println "PINNED_AXIOM_CHECK_PASSED"; return 0
