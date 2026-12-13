import Kpz
import Lean.Util.CollectAxioms

/-! A local stand-in for `leanprover/comparator`, for machines where Comparator's sandbox is not
available. Run from the project root, after `lake build Kpz ComparatorChallenges`:

    lake env lean CheckChallenges.lean

All challenges share one environment separate from the solution library. For every
`ComparatorChallenges/*.json` the check verifies that

* the declarations belong to the specified challenge module;
* each listed definition has the same type and the same value in both;
* each listed theorem has the same statement in both;
* the statements and definitions refer to nothing declared in this project except the listed
  definitions (so they are stated in Mathlib's terms alone);
* the solution's proofs use no axiom outside the permitted list.

The challenge files prove their theorems with `sorry`, as Comparator expects, so building
`ComparatorChallenges` prints one warning ``declaration uses `sorry` `` per file.

Unlike Comparator it does not replay the proofs in a second kernel or run in a sandbox. -/

open Lean Elab Command

private def strs (j : Json) (k : String) : Except String (Array Name) := do
  let arr ← (← j.getObjVal? k).getArr?
  arr.mapM fun x => do return (← x.getStr?).toName

private def projectModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m.getRoot == `Kpz || m.getRoot == `ComparatorChallenges
  | none => true

run_cmd do
  let dir : System.FilePath := "ComparatorChallenges"
  let mut cases := #[]
  for entry in ← dir.readDir do
    unless entry.path.extension == some "json" do continue
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile entry.path))
    let chalMod := (← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "challenge_module")).getStr?)).toName
    cases := cases.push (entry.fileName, j, chalMod)
  if cases.isEmpty then throwError "no challenge configurations found"
  let chal ← importModules (cases.map fun (_, _, m) => { module := m }) {}
  let sol ← getEnv
  for (file, j, chalMod) in cases do
    let solMod := (← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "solution_module")).getStr?)).toName
    let thms ← IO.ofExcept (strs j "theorem_names")
    let defs ← IO.ofExcept (strs j "definition_names")
    let permitted ← IO.ofExcept (strs j "permitted_axioms")
    unless sol.header.moduleNames.contains solMod do
      throwError "{file}: the solution module {solMod} is not part of the library"
    for n in defs ++ thms do
      let some a := chal.find? n | throwError "{file}: {n} is missing from the challenge"
      let some i := chal.getModuleIdxFor? n | throwError "{file}: missing module for {n}"
      unless chal.header.moduleNames[i.toNat]! == chalMod do
        throwError "{file}: {n} is not declared in {chalMod}"
      let some b := sol.find? n | throwError "{file}: {n} is missing from the solution"
      unless a.type == b.type do
        throwError "{file}: {n} has different types in challenge and solution"
      if defs.contains n then
        unless a.value? == b.value? && a.value?.isSome do
          throwError "{file}: definition {n} differs between challenge and solution"
      let used := a.type.getUsedConstants ++ (if defs.contains n then a.value!.getUsedConstants else #[])
      for c in used do
        if projectModule sol c && !defs.contains c then
          -- Auxiliary proof terms generated inside a listed definition are allowed when the
          -- challenge has them with the same statement.
          unless defs.any (·.isPrefixOf c) do
            throwError "{file}: {n} refers to the project declaration {c}, which is not a listed definition"
          let (some a', some b') := (chal.find? c, sol.find? c)
            | throwError "{file}: auxiliary declaration {c} is missing on one side"
          unless a'.type == b'.type do
            throwError "{file}: auxiliary declaration {c} differs between challenge and solution"
    for n in thms do
      let axioms ← collectAxioms n
      for ax in axioms do
        unless permitted.contains ax do
          throwError "{file}: {n} depends on the axiom {ax}"
      logInfo m!"{file}: {n} matches its challenge statement; axioms {axioms}"
  logInfo m!"Checked {cases.size} challenge configuration(s)."
