/-
For Lean 4.33.1.  Module loading closely follows LeanChecker.lean in Lean.
Instead of reimporting local dependencies for each target, replay every project
module, sorted by its imports, into a single clean environment initially
containing only non-project dependencies. Use upstream Environment.replay.
-/
import Lean
import Lean.Replay
open Lean

def dataFor (root : System.FilePath) (n : Name) : IO ModuleData := do
  let file ← findOLean n
  unless ((← IO.FS.realPath file).toString.startsWith (root.toString ++ "/")) do
    throw <| IO.userError s!"Unexpected location {file} (expected under {root})"
  let mut files := #[file]
  let sev := OLeanLevel.server.adjustFileName file
  if ← sev.pathExists then
    files := files.push sev
    let pri := OLeanLevel.private.adjustFileName file
    if ← pri.pathExists then files := files.push pri
  let parts ← readModuleDataParts files
  let some d := parts.back? | throw <| IO.userError s!"Empty olean for {n}"
  return d.1

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [obj, order] := args | throw <| IO.userError "arguments: /path/to/obj order.txt"
  let base ← IO.FS.realPath obj
  let names := (← IO.FS.lines order).map (fun s => (s.splitOn ".").foldl Name.str Name.anonymous)
  let mut project : Std.HashSet Name := {}
  for n in names do
    if project.contains n then throw <| IO.userError s!"Repeated {n}"
    project := project.insert n
  let target := `Erdos101.erdos_101
  unless names.back? == some `ErdosGeometry101 do
    throw <| IO.userError "Wrong root"
  let mut stream : Array (Name × ModuleData) := #[]
  let mut external : Array Import := #[]
  let mut prior : Std.HashSet Name := {}
  for n in names do
    let mod ← dataFor base n
    for k in mod.imports do
      if project.contains k.module then
        unless prior.contains k.module do
          throw <| IO.userError s!"Not an import order: {n} before {k.module}"
      else
        unless [`Init,`Std,`Lean,`Mathlib,`Batteries].any (fun a => a.isPrefixOf k.module) do
          throw <| IO.userError s!"Unlisted dependency: {k.module}"
        if !(external.any (fun a => a.module == k.module)) then
          external := external.push k
    stream := stream.push (n,mod)
    prior := prior.insert n
  let mut env ← importModules external {} 0
  for m in env.header.moduleNames do
    if project.contains m then throw <| IO.userError s!"Contaminated environment: {m}"
  if (env.toKernelEnv.find? target).isSome then
    throw <| IO.userError "Root already present in upstream environment!"
  IO.println s!"UPSTREAM\t{external.size}\t{env.header.moduleNames.size}"
  let mut index := 0
  for (n,d) in stream do
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let mut skip := 0
    for k in d.constNames, ci in d.constants do
      if ci.isUnsafe || ci.isPartial then skip := skip + 1
      if ci.isAxiom then throw <| IO.userError s!"Local added axiom {k} in {n}"
      cs := cs.insert k ci
    try
      env ← env.replay cs
    catch e =>
      throw <| IO.userError s!"FAIL {index+1} {n}: {e}"
    index := index + 1
    IO.println s!"OK\t{index}\t{n}\t{d.constNames.size}\t{skip}"
    (← IO.getStdout).flush
  let some (.thmInfo _) := env.toKernelEnv.find? target |
    throw <| IO.userError "Final target was not replayed!"
  IO.println s!"REPLAYED\t{index}\t{target}"
