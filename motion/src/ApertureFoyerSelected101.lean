import ApertureFoyerReindex101
import PaletteTrial101
/- No analytic hypothesis on a relabeled table is needed: any actual V-indexed
physical choice on the selected occurrences provides the Nat-indexed conclusion. -/
namespace Aperture101.Burst.Meter
open Lean.Grind Classical Germ Motion.Foyer
open CapAD101 (Quad)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {V K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {α:Ultra} {A m:Nat} {β η:K}
  {tests:Nat→Trial V K A m β η} {X₁ Y₁:Nat→Nat→K}
  {W₁:Nat→Quad Nat→K×K} {idx:Nat→Nat}

theorem Selected.unwinds (sel:Selected tests α idx X₁ Y₁ W₁)
    (u:∀p₀:Nat→K,∀YY:Nat→V→K,∀WW:Nat→Quad V→K×K,
      α.p (fun n=>let t:=tests n;let p:=t.line (idx n);let c:=t.piece (idx n);
        Gauge c.1 c.2 p.x p.y p.Z (A:K) (p₀ n) (YY n) (WW n))→
      Unwinds α (fun n=>((tests n).piece (idx n)).1) (fun n=>((tests n).piece (idx n)).2)
        (fun n=>((tests n).line (idx n)).x) YY WW):
    Unwinds α (fun n=>(tests n).q.s) (fun n=>(tests n).q.t) X₁ Y₁ W₁:=by
  let p:=fun n=>(tests n).line (idx n)
  let c:=fun n=>(tests n).piece (idx n)
  let φ:=fun n=>(tests n).map (idx n)
  let Q:=fun n=>Analogue A (tests n).q (p n) (c n) (φ n) (X₁ n) (Y₁ n) (W₁ n) 1
  have withQ:α.p Q:=sel _ (by grind only)
  have one (n:Nat):∃b:K×(V→K)×(Quad V→K×K),Q n→
      Gauge (c n).1 (c n).2 (p n).x (p n).y (p n).Z (A:K) b.1 b.2.1 b.2.2 ∧
      ImageAt (tests n).q.s (tests n).q.t (X₁ n) (Y₁ n) (W₁ n) (φ n)
        (c n).1 (c n).2 (p n).x b.2.1 b.2.2:=by
    by_cases y:Q n
    · obtain ⟨⟨a,l⟩,⟨d,Y,W,g,x,v,w⟩,_⟩:=y
      exact ⟨(d,Y,W),fun _=>⟨g,a,(tests n).still.chart.1,
        congrArg Prod.fst l,congrArg Prod.snd l,x,v,w⟩⟩
    exact ⟨(0,fun _=>0,fun _=>(0,0)),fun q=>(y q).elim⟩
  obtain ⟨b,v⟩:=Classical.axiomOfChoice one
  have g:=u (fun n=>(b n).1) (fun n=>(b n).2.1) (fun n=>(b n).2.2)
    (α.more withQ (fun n q=>(v n q).1))
  exact g.image (φ:=φ) (α.more withQ (fun n q=>(v n q).2))

end
end Aperture101.Burst.Meter
