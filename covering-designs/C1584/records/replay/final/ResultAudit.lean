/-
Check Lean certificates against their formal statements. Called by
scripts/certificates/lean.py, from formal/, as

    lake env lean --run ../scripts/check_lean.lean <input.json>

The input is a JSON list of certificates, each with fields `id`,
`statementModule`, `statement` (the constant naming the bound, such as
`LeapsInBounds.Cage.LowerBound`), `args` (its arguments: natural numbers, or
lists of `[integer, natural number]` pairs for a `List (ℤ × ℕ)`),
`proofModule` and `theorem`. Prints a JSON object mapping the ID of each
certificate that fails to an error message.

The expected type is built directly as an expression, rather than parsed and
elaborated, so nothing in the submission (notation, macros, instances,
unification hints) can change what it means. The proof modules are loaded
without running any of their code: only their declarations are read, and the
type of each theorem is compared with the expected type by syntactic equality
or, failing that, by the kernel.

Every declaration in the proof modules is also replayed through the kernel on
top of the other imported modules, so a compiled proof module is trusted no
more than its source would be, even if it was tampered with.
-/
import Lean

open Lean

/-- Axioms a proof may depend on. Notably excludes `sorryAx` and
`Lean.ofReduceBool` (used by `native_decide`, which trusts the compiler). -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Cert where
  id : String
  statementModule : Name
  statement : Name
  args : List Expr
  proofModule : Name
  thm : Name

/-- A statement argument: a natural number, or a list of `[c, m]` pairs with
`c` an integer and `m` a natural number, as a `List (ℤ × ℕ)`. -/
def argOfJson (j : Json) : Except String Expr := do
  match j with
  | .arr pairs =>
    let pairs ← pairs.toList.mapM fun p => do
      let #[c, m] := (← p.getArr?) | throw s!"expected a pair [c, m], not {p}"
      return ((← fromJson? c : Int), (← fromJson? m : Nat))
    return toExpr pairs
  | _ => return mkNatLit (← fromJson? j)

def Cert.ofJson (j : Json) : Except String Cert := do
  let name (field : String) : Except String Name := return (← j.getObjValAs? String field).toName
  return {
    id := ← j.getObjValAs? String "id"
    statementModule := ← name "statementModule"
    statement := ← name "statement"
    args := ← (← j.getObjValAs? (List Json) "args").mapM argOfJson
    proofModule := ← name "proofModule"
    thm := ← name "theorem"
  }

/-- Check one certificate, returning an error message if it fails. -/
def check (env : Environment) (c : Cert) : IO (Option String) := do
  -- The statement must be the trusted one, not a declaration of the same name
  -- elsewhere. (Importing two declarations with the same name fails.)
  unless (env.getModuleIdxFor? c.statement).isSome &&
      env.getModuleIdxFor? c.statement == env.getModuleIdx? c.statementModule do
    return s!"{c.statement} is not declared in {c.statementModule}"
  let some info := env.find? c.thm
    | return s!"Unknown theorem {c.thm}"
  unless env.getModuleIdxFor? c.thm == env.getModuleIdx? c.proofModule do
    return s!"{c.thm} is not declared in {c.proofModule}"
  let .thmInfo val := info
    | return s!"{c.thm} is not a theorem"
  unless val.levelParams.isEmpty do
    return s!"{c.thm} has universe parameters"
  let expected := mkAppN (mkConst c.statement) c.args.toArray
  unless val.type == expected || Kernel.isDefEqGuarded env {} val.type expected do
    return s!"{c.thm} has type `{val.type}`, not `{expected}`"
  return none

/-- The constants that the declaration `c` refers to directly. -/
def directDeps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

/-- The disallowed axioms that each of `thms` depends on, for those that
depend on any. Walks the declarations directly rather than using
`collectAxioms`, which reads axiom lists stored in compiled modules, and those
come from the submission. All the theorems share one walk, which records who
uses each constant, so the theorems that reach a disallowed axiom can be found
by walking back from it. -/
def disallowedAxioms (env : Environment) (thms : List Name) : NameMap (List Name) := Id.run do
  let mut seen : NameSet := thms.foldl (·.insert ·) {}
  let mut stack := thms
  let mut users : NameMap (Array Name) := {}
  let mut disallowed : List Name := []
  while true do
    let c :: rest := stack | break
    stack := rest
    if let some (.axiomInfo _) := env.find? c then
      unless c ∈ allowedAxioms do disallowed := c :: disallowed
    for d in directDeps env c do
      users := users.insert d ((users.getD d #[]).push c)
      unless seen.contains d do
        seen := seen.insert d
        stack := d :: stack
  let thmSet : NameSet := thms.foldl (·.insert ·) {}
  let mut result : NameMap (List Name) := {}
  for ax in disallowed do
    let mut reached : NameSet := NameSet.empty.insert ax
    let mut queue := [ax]
    while true do
      let c :: rest := queue | break
      queue := rest
      if thmSet.contains c then
        result := result.insert c (ax :: result.getD c [])
      for u in users.getD c #[] do
        unless reached.contains u do
          reached := reached.insert u
          queue := u :: queue
  return result

/-- Modules whose compiled files come from the submission rather than from the
trusted build. -/
def isProofModule (module : Name) : Bool :=
  (`LeapsInBounds.Proofs).isPrefixOf module


-- Appended to the declaration and dependency checks from the pinned upstream file.
def compareTarget (env : Environment) (name expected : Name) : IO Unit := do
  let some (.thmInfo thm) := env.find? name | throw <| IO.userError s!"Missing {name}"
  let some (.defnInfo goal) := env.find? expected | throw <| IO.userError s!"Missing {expected}"
  unless env.getModuleIdxFor? expected == env.getModuleIdx? `C1584Expected &&
      env.getModuleIdxFor? name == env.getModuleIdx? `LeapsInBounds.Proofs.Geo.Result &&
      thm.levelParams.isEmpty && goal.levelParams.isEmpty &&
      (thm.type == goal.value || Kernel.isDefEqGuarded env {} thm.type goal.value) do
    throw <| IO.userError s!"Statement mismatch for {name}"

def main (args : List String) : IO UInt32 := do
  let [input] := args | throw <| IO.userError "Expected a certificate file"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile input)
  let certs ← IO.ofExcept <| json.getArr? >>= (·.toList.mapM Cert.ofJson)
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `LeapsInBounds.Statements.CoveringDesign},
                            {module := `C1584Expected},
                            {module := `LeapsInBounds.Proofs.Geo.Result}] {}
  unless certs.map (·.thm) == [`C1584.Geo.lower30, `C1584.Geo.upper30] do
    throw <| IO.userError "Wrong set of bounds"
  for c in certs do
    if let some e ← check env c then throw <| IO.userError e
  compareTarget env `C1584.Geo.exact30 `C1584Expected.both
  compareTarget env `C1584.Geo.minimum30 `C1584Expected.minimum
  let roots := [`C1584.Geo.lower30, `C1584.Geo.upper30, `C1584.Geo.exact30,
                `C1584.Geo.minimum30, `C1584.Geo.fitsThree_complete]
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
  unless (disallowedAxioms env roots).isEmpty do throw <| IO.userError "Disallowed axiom"
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut auxiliary : Array String := #[]
  let mut repeats : Array String := #[]
  let mut modules : Array (String × Nat) := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if isProofModule m then
      modules := modules.push (m.toString, data.constNames.size)
      for n in data.constNames, ci in data.constants do
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Proof axiom {n}"
        if ci.isUnsafe || ci.isPartial then
          auxiliary := auxiliary.push n.toString
        else
          for dep in ci.getUsedConstantsAsSet do
            let some d := env.find? dep | throw <| IO.userError s!"Missing {dep} in {n}"
            if d.isUnsafe || d.isPartial then
              throw <| IO.userError s!"Unsafe or partial reference in {n} to {dep}"
        if let some prior := seen[n]? then
          match prior, ci with
          | .thmInfo a, .thmInfo b =>
            unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
              throw <| IO.userError s!"Different duplicate types {n}"
          | _, _ => throw <| IO.userError s!"Duplicate non-theorem {n}"
          repeats := repeats.push n.toString
        seen := seen.insert n ci
  IO.println (Json.mkObj [
    ("modules",toJson modules), ("distinct",toJson seen.size),
    ("auxiliary",toJson auxiliary), ("duplicates",toJson repeats),
    ("axiomWalk",toJson (roots.map Name.toString)),
    ("types",toJson (roots.take 4 |>.map Name.toString))]).compress
  return 0
