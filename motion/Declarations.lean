import Lean
import ErdosGeometry101

open Filter Asymptotics
#print axioms Erdos101.erdos_101
#print Erdos101.erdos_101
#print Erdos101.numLinesWithFourPointMax

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let core := env.checked.get
  let mut seen : Std.HashSet Name := {}
  let mut dirty : Array Name := #[``Erdos101.erdos_101]
  let mut live : Std.HashMap Name (Nat × Nat) := {}
  let mut libs : Std.HashSet Name := {}
  let mut used : Nat := 0
  let mut localConsts : Nat := 0
  while !dirty.isEmpty do
    let n := dirty.back!
    dirty := dirty.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := core.find? n | throwError "unresolved decl: {n}"
    if c.isAxiom then
      unless [``propext, ``Quot.sound, ``Classical.choice].contains n do
        throwError "Outside the standard set: {n}"
      logInfo m!"AXIOM {n}"
    if c.isUnsafe || c.isPartial then throwError m!"UNSAFE {n}"
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if m.toString.endsWith "101" || m.toString.startsWith "FormalConjectures" then
        let mut lines := 0
        if let some rr ← findDeclarationRanges? n then
          lines := rr.range.endPos.line+1-rr.range.pos.line
          IO.println s!"DECL\t{m}\t{n}\t{rr.range.pos.line}\t{rr.range.endPos.line}"
        else
          IO.println s!"DECL\t{m}\t{n}\t0\t0"
        let l := live.getD m (0,0)
        live := live.insert m (l.1+1,l.2+lines)
        localConsts := localConsts + 1
        used := used + lines
      else libs := libs.insert m
    for d in c.getUsedConstantsAsSet do
      if !seen.contains d then dirty := dirty.push d
  let localNames := env.header.moduleNames.filter fun n =>
    n.toString.endsWith "101" || n.toString.startsWith "FormalConjectures"
  logInfo m!"TOTAL {seen.size} LOCAL {localConsts} LIBS {libs.size} MODULES {live.size}/{localNames.size} LINES_WITH_OVERLAPS {used}"
  let wasted := localNames.filter fun n => !live.contains n
  for m in localNames do
    let k := live.getD m (0,0)
    IO.println s!"MOD\t{m}\t{k.1}\t{k.2}"
  logInfo m!"DEAD {wasted.size}"
