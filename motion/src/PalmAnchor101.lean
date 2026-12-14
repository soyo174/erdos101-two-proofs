import PalmMove101
namespace Array101.OrderCut
open Lean.Grind Classical Aperture101 Aperture101.Germ Aperture101.Meridian
open CapVal101 CapViewAD101
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
open Array101.Hol.Physical (Cages Pick sides)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1400000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {R : K} {k : Nat} {i j : Role}

variable {X Y : Nat → V → K} {W : Nat → Quad V → K×K}

theorem scene_from (cp : Supremum K) (g : Raw s t x y Z R)
    (h : A.p (fun n => Lines s t (X n) (Y n) (W n) R ∧ Cluster i j t (X n) (tiny K n))) :
    ∃u, Sample A dots t u X Y W ∧ FixedPair i j t u := by
  have b (v : V) : ∃q, v∈s → Follows A (fun n => X n v) q := by
    by_cases hv : v∈s
    · obtain ⟨q,b⟩ := bounded (x:=fun n => X n v) (t:=R) cp (A.more h fun _ z => z.1.bx _ hv)
      exact ⟨q,fun _ => b⟩
    exact ⟨0,fun t => (hv t).elim⟩
  let u : V → K := fun v => choose (b v)
  have slope (v) (hv : v∈s) : Follows A (fun n => X n v) (u v) := choose_spec (b v) hv
  have separated (v w : V) (p : v∈s) (q : w∈s) (z : A.p (fun n => X n v+1 ≤ X n w)) :
      u v+1≤u w := compare_limit (follows_add (slope _ p) (Follows.fixed A 1)) (slope _ q) z
  have ang : Gap dots t u := by
    intro e he f hf
    obtain ⟨a,b,c,d⟩ := g.gr.g.vertices _ he
    obtain ⟨a',b',c',d'⟩ := g.gr.g.vertices _ hf
    exact ⟨separated _ _ a b' (A.more h fun _ o => (o.1.gp _ he _ hf).1),
      separated _ _ b c' (A.more h fun _ o => (o.1.gp _ he _ hf).2.1),
      separated _ _ c d' (A.more h fun _ o => (o.1.gp _ he _ hf).2.2)⟩
  have ac : Clear t dots.A dots.C := fun _ m _ n =>
    role_unique (l:=.A) (q:=.C) g.gr (by intro h; cases h) m n
  have bd : Clear t dots.B dots.D := fun _ m _ n =>
    role_unique (l:=.B) (q:=.D) g.gr (by intro h; cases h) m n
  refine ⟨u,⟨g.gr.nd,ac,bd,ang,?_,fun _ he v att => A.more h fun _ o => o.1.sh _ he v att,
    fun _ he _ hf ne => A.more h fun _ o eq => ne (o.1.unique _ he _ hf eq)⟩,?_⟩
  · intro e he v att
    apply slope
    apply incident_mem g.gr he
    change e.a=v ∨ e.b=v ∨ e.c=v ∨ e.d=v at att
    unfold attends; grind
  intro e he f hf
  have eq (l : Role) (z : A.p (fun n =>
      Box (tiny K n) (X n (name l e)-X n (name l f)))) : u (name l e) = u (name l f) := by
    have left := slope _ (incident_mem g.gr he (chosen l e))
    have right := slope _ (incident_mem g.gr hf (chosen l f))
    have conv : Follows A (fun n => X n (name l e) - X n (name l f)) 0 := by
      intro d dp
      apply A.more (A.both z (tiny_follows (A:=A) cp d dp))
      intro n a
      unfold Box at *;grind
    have := same_limit (left.sub right) conv rfl
    grind
  exact ⟨eq _ (A.more h fun _ o => (o.2 _ he _ hf).1),
    eq _ (A.more h fun _ o => (o.2 _ he _ hf).2)⟩

structure Snapshot (V K : Type) where
  s : List V
  t : List (Quad V)
  x : V → K
  y : V → K
  z : Quad V → K×K

theorem anchored (A : Ultra) (cp : Supremum K) (q : List V → List (Quad V) → Prop)
    (source : ∀n, ∃d : Snapshot V K, Raw d.s d.t d.x d.y d.z R ∧ q d.s d.t ∧
      d.s.length≤k ∧ Cluster i j d.t d.x (tiny K n)) :
    ∃s t x X Y Z, Sample A dots t x X Y Z ∧ remain R i j t x X Y Z ∧
      q s t ∧ Aperture101.Ground dots s t := by
  obtain ⟨d,h⟩ := Classical.axiomOfChoice source
  obtain ⟨v,_,fix⟩ := A.some (faces k) (fun n f => face dots (d n).s (d n).t = f)
    (A.all (fun n => ⟨_,(h n).1.face_mem (h n).2.2.1,rfl⟩))
  obtain ⟨m,hm⟩ := Ultra.exists_at fix
  have a (n : Nat) : ∃p : (V → K) × (V → K) × (Quad V → K×K),
      face dots (d n).s (d n).t=v → Lines (d m).s (d m).t p.1 p.2.1 p.2.2 R ∧
        Cluster i j (d m).t p.1 (tiny K n) := by
    by_cases hit : face dots (d n).s (d n).t=v
    · obtain ⟨X,Y,W,b⟩ := (h n).1.move (s:=(d m).s) (t:=(d m).t)
        (h m).1.gr.g.vertices (hm.trans hit.symm) (h n).2.2.2
      exact ⟨(X,Y,W),fun _ => b⟩
    exact ⟨((d n).x,(d n).y,(d n).z),fun w => (hit w).elim⟩
  obtain ⟨p,b⟩ := Classical.axiomOfChoice a
  obtain ⟨x,s,r⟩ := scene_from (A:=A) (X:=fun n => (p n).1) (Y:=fun n => (p n).2.1)
    (W:=fun n => (p n).2.2) (i:=i) (j:=j) cp (h m).1 (A.more fix b)
  exact ⟨(d m).s,(d m).t,x,_,_,_,s,⟨r,_,_,_,_,(h m).1⟩,(h m).2.1,(h m).1.gr.g.vertices⟩

end
end Array101.OrderCut
#print axioms Array101.OrderCut.anchored
