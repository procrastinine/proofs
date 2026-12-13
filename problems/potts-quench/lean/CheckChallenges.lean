import Quench.Headline.Main
import Lean.Util.CollectAxioms

/-!
# Comparing the public statements with the proved theorems

Run `lake env lean CheckChallenges.lean` after building both libraries.
The compiled modules are read separately, so that identically named
definitions cannot hide discrepancies. The dependency graph of the
Mathlib imports is already present in the solution environment. The
checker compares elaborated expressions and restricts the
statements to their declared vocabulary and Mathlib. The axiom check
concerns the actual solutions. This local comparison does not run the
Comparator sandbox or replay proofs in an independent kernel.
-/

open Lean Elab Command

private def names (j : Json) (k : String) : Except String (Array Name) := do
  (← (← j.getObjVal? k).getArr?).mapM fun x => do return (← x.getStr?).toName

private def fieldName (j : Json) (k : String) : Except String Name := do
  return (← (← j.getObjVal? k).getStr?).toName

private def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

private def external (env : Environment) (n : Name) : Bool :=
  let m := origin env n
  !m.isAnonymous && m.getRoot != `Quench && m.getRoot != `ComparatorChallenges

private def standard : Array Name := #[`propext, `Quot.sound, `Classical.choice]

/-- Inspect the file's own declarations, including proofs factored out by
elaboration. No declaration from any other challenge is added to the map. -/
private def readChallenge (chal : Name) : IO ModuleData := do
  let f ← findOLean chal
  let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f,
    OLeanLevel.private.adjustFileName f]
  let some part := parts[2]? | throw (IO.userError s!"Incomplete module {chal}")
  return part.1

private def mathlibImports (solution : Environment) (m : Name) : CommandElabM (Array Import) := do
  let some i := solution.header.moduleNames.idxOf? m | throwError "Missing {m}"
  let imports := solution.header.moduleData[i]!.imports
  for item in imports do
    unless item.module == `Init || item.module.getRoot == `Mathlib do
      throwError "{m} imports {item.module}"
  return imports

/-- Traverse the compiled import graph once for each set of allowed
imports. Loading an entire Lean environment per question would retain
a copy of Mathlib's memory mappings for each one. -/
private def dependencies (solution : Environment) (roots : Array Import) :
    CommandElabM NameSet := do
  let mut index : NameMap Nat := {}
  for h : i in [:solution.header.moduleNames.size] do
    index := index.insert solution.header.moduleNames[i] i
  let mut seen : NameSet := {}
  let mut pending := roots.toList
  while !pending.isEmpty do
    let m := pending.head!.module
    pending := pending.tail!
    if seen.contains m then continue
    if m.getRoot == `Quench || m.getRoot == `ComparatorChallenges then
      throwError "Unexpected dependency {m} in the Mathlib imports"
    let some i := index.find? m | throwError "Missing dependency {m}"
    seen := seen.insert m
    pending := solution.header.moduleData[i]!.imports.toList ++ pending
  return seen

private def compareOne (file : String) (problem : NameMap ConstantInfo) (base : NameSet)
    (solution : Environment)
    (defs thms : Array Name) : CommandElabM Unit := do
  for n in defs ++ thms do
    let some a := problem.find? n | throwError "{file} omits {n}"
    let some b := solution.find? n | throwError "{n} is absent from the solution"
    unless a.type == b.type && a.levelParams == b.levelParams do
      throwError "{file} and the library disagree on the type of {n}"
    let mut used := a.type.getUsedConstants
    if defs.contains n then
      unless origin solution n == `Quench.Headline.Defs &&
          a.isDefinition && b.isDefinition do
        throwError "{n} must be a definition from the Mathlib-only statement files"
      unless a.value?.isSome && a.value? == b.value? do
        throwError "{file} and the library disagree on the body of {n}"
      used := used ++ a.value!.getUsedConstants
    else
      unless origin solution n == `Quench.Headline.Main && a.isTheorem && b.isTheorem do
        throwError "{n} must be a theorem from Quench.Headline.Main"
    -- Lean factors proofs such as the typeclass witnesses for numerals out of
    -- definition bodies. Only their propositions matter by proof irrelevance.
    let mut seen : NameSet := {}
    let mut pending := used.toList
    while !pending.isEmpty do
      let c := pending.head!
      pending := pending.tail!
      if seen.contains c || defs.contains c ||
          (external solution c && base.contains (origin solution c) && !problem.contains c) then
        continue
      seen := seen.insert c
      let .str parent suffix := c | throwError "{file} uses the unlisted declaration {c} in {n}"
      let some p := problem.find? c | throwError "{file} omits {c}"
      let some s := solution.find? c | throwError "The solution omits {c}"
      unless defs.contains parent && suffix.startsWith "_proof_" &&
          (suffix.drop 7).toString.toNat?.isSome && p.isTheorem && s.isTheorem &&
          origin solution c == origin solution parent &&
          p.type == s.type && p.levelParams == s.levelParams do
        throwError "{file} uses the unlisted declaration {c} in {n}"
      pending := p.type.getUsedConstants.toList ++ pending
    let axioms ← collectAxioms n
    for ax in axioms do
      unless standard.contains ax do
        throwError "{n} depends on the unexpected axiom {ax}"
    if thms.contains n then
      logInfo m!"{file} agrees with {n}. Solution axioms {axioms}"

run_cmd do
  let solution ← getEnv
  let chain ← mathlibImports solution `Quench.Headline.Defs
  let base ← dependencies solution chain
  let dir : System.FilePath := "ComparatorChallenges"
  let entries ← dir.readDir
  let mut checked : Array Name := #[]
  for entry in entries do
    if entry.path.extension == some "lean" then
      unless ← (entry.path.withExtension "json").pathExists do
        throwError "Missing Comparator configuration for {entry.fileName}"
    unless entry.path.extension == some "json" do continue
    let file := entry.fileName
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile entry.path))
    let chal ← IO.ofExcept (fieldName config "challenge_module")
    let sol ← IO.ofExcept (fieldName config "solution_module")
    let thms ← IO.ofExcept (names config "theorem_names")
    let defs ← IO.ofExcept (names config "definition_names")
    let allowed ← IO.ofExcept (names config "permitted_axioms")
    unless sol == `Quench.Headline.Main && solution.header.moduleNames.contains sol do
      throwError "Wrong solution module in {file}"
    unless chal == ((entry.path.withExtension "").toString.replace "/" ".").toName do
      throwError "Wrong challenge module in {file}"
    unless ← (entry.path.withExtension "lean").pathExists do
      throwError "Missing statement for {file}"
    unless allowed.size == standard.size && standard.all allowed.contains do
      throwError "The permitted axioms in {file} differ from the three standard axioms"
    unless thms.size == 1 && !checked.contains thms[0]! && !defs.contains thms[0]! do
      throwError "Expected one distinct theorem per challenge in {file}"
    let data ← readChallenge chal
    unless data.imports == chain do
      throwError "Unexpected imports in {file}"
    let mut problem : NameMap ConstantInfo := {}
    for c in data.constants do
      if problem.contains c.name || base.contains (origin solution c.name) then
        throwError "{file} redeclares {c.name}"
      problem := problem.insert c.name c
    compareOne file problem base solution defs thms
    checked := checked ++ thms
  if checked.isEmpty then throwError "No Comparator statements found"
  for (name, data) in solution.header.moduleNames.zip solution.header.moduleData do
    if name == `Quench.Headline.Main then
      for info in data.constants do
        if info.isTheorem && info.name.getPrefix == `Quench.Headline && !checked.contains info.name then
          throwError "Missing challenge for {info.name}"
  logInfo m!"Checked {checked.size} independent statements."
