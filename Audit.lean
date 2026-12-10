import Proofs
import Sanity
import CDS.QuantumParallelRead
import CDS.QuantumSanity

/-! The audit. The examples check that `Proofs.lean` proves the five numbered
results of `Statement.lean`. The printed lists are the axioms on which
the main theorems, the main parts of their proofs and the controls depend.
The last command checks every theorem of the project: it finds the local
modules by their source files, in this folder and in `CDS`, and collects the
axioms of every theorem that they declare, including generated theorems. It
also checks that the statement file imports only Mathlib. -/

example : CDS.ApproximateDisclosure := CDS.approximateDisclosure
example : CDS.ExactFromConstantError := CDS.exactFromConstantError
example : CDS.PerfectDisclosure := CDS.perfectDisclosure
example : CDS.LinearCostDisclosure := CDS.linearCostDisclosure
example : CDS.Quantum.PolynomialDisclosureAndRouting := CDS.Quantum.polynomialDisclosureAndRouting
example : CDS.Quantum.ExactFromConstantError := CDS.Quantum.exactFromConstantError

#print axioms CDS.approximateDisclosure
#print axioms CDS.exactFromConstantError
#print axioms CDS.perfectDisclosure
#print axioms CDS.linearCostDisclosure
#print axioms CDS.Quantum.polynomialDisclosureAndRouting
#print axioms CDS.Quantum.exactFromConstantError
#print axioms CDS.Retrieval.Sch.exists_weighted
#print axioms CDS.Retrieval.Sch.exists
#print axioms CDS.approximateDisclosure_bounds
#print axioms CDS.Slot.hit_prob_exact
#print axioms CDS.Sites.errors
#print axioms CDS.Code.exists_nested
#print axioms CDS.Pulse.sharpBound_isBigO
#print axioms CDS.Code.exists_code
#print axioms CDS.Protocol.amplify_correct_exp
#print axioms CDS.Protocol.amplify_private_exp
#print axioms CDS.Protocol.amplify_correct
#print axioms CDS.Protocol.amplify_private
#print axioms CDS.Protocol.exists_replace
#print axioms CDS.Exact.perfect
#print axioms CDS.Sanity.masked_perfect
#print axioms CDS.Sanity.masked_bits
#print axioms CDS.Sanity.perfect_errors
#print axioms CDS.Sanity.cleartext_rejected
#print axioms CDS.Sanity.silent_rejected

#print axioms CDS.Quantum.Parallel.exists_amplified
#print axioms CDS.Quantum.Hidden.repair_asymmetric
#print axioms CDS.Quantum.Pad.liftBit_correct
#print axioms CDS.Quantum.Pad.polynomial
#print axioms CDS.Quantum.Pad.polynomialHybridDisclosure
#print axioms CDS.Quantum.Routing.joint_isometry
#print axioms CDS.Quantum.Measure.encoder_isometry
#print axioms CDS.Quantum.Measure.of_routers
#print axioms CDS.Quantum.Sanity.diamond_dephase_ge_one
#print axioms CDS.Quantum.Complement.mirror_privacy
#print axioms CDS.Quantum.Complement.mirror_perfect

open Lean in
run_cmd do
  let env ← getEnv
  let mut modules := #[]
  for entry in ← (System.FilePath.mk ".").readDir do
    if entry.path.extension == some "lean" then
      if let some stem := entry.path.fileStem then
        modules := modules.push (Name.mkSimple stem)
  for entry in ← (System.FilePath.mk "CDS").readDir do
    if entry.path.extension == some "lean" then
      if let some stem := entry.path.fileStem then
        modules := modules.push (Name.mkStr `CDS stem)
  unless modules.contains `Proofs && modules.contains `Sanity &&
      modules.contains `CDS.Interfaces do
    throwError "Run the audit from the Lean project directory."
  for mod in modules do
    unless mod == `Audit || env.header.moduleNames.contains mod do
      throwError "Local module {mod} is missing from the audit imports."
  let some statement := env.getModuleIdx? `Statement
    | throwError "The statement file is missing from the audit imports."
  for imp in env.header.moduleData[statement]!.imports do
    unless imp.module == `Init || imp.module == `Mathlib do
      throwError "The statement file imports {imp.module}."
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[idx]! && info.isTheorem then
        let deps ← collectAxioms name
        unless deps.all allowed.contains do
          throwError "Unexpected dependency of {name}: {deps}"
        count := count + 1
  logInfo m!"Checked {count} theorem declarations in {modules.size - 1} local modules."
