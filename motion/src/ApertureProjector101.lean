import ApertureBackdrop101
/- Every finite anchored face carries true, no-five realizations at each limit, including moving per-edge restrictions. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}

abbrev Signal (K:Type) := Nat→K→K→K→K→K×K→Prop
def shinesOn (H:Signal K) (n:Nat) (X:V→K) (Z:Quad V→K×K) (e:Quad V) :=
  H n (X e.a) (X e.b) (X e.c) (X e.d) (Z e)

def Live (A:Ultra) (R:K) (H:Signal K) : Trait V (Quad V) K :=
  fun t _ X Y Z=>∃s:List V, A.p (fun n=>Raw s t (X n) (Y n) (Z n) R ∧
    ∀e∈t, shinesOn H n (X n) (Z n) e)
variable {H:Signal K}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem closed_live : ClosedTrait (Live (V:=V) A R H):=by
  rintro t x X Y Z ⟨s,e⟩ u sub
  exact ⟨s,A.more e fun _ p=>⟨p.1.restrict sub,fun _ h=>p.2 _ (sub.subset h)⟩⟩

theorem display (cp:Supremum K)
    (p:A.p (fun n=>Raw s t (X n) (Y n) (W n) R)) : ∃u, Sample A dots t u X Y W:=by
  obtain ⟨n,h⟩:=Ultra.exists_at p
  have g:=h.gr
  have b (v : V) : ∃q, v∈s → Follows A (fun n => X n v) q := by
    by_cases hv : v∈s
    · obtain ⟨q,b⟩ := bounded (x:=fun n => X n v) (t:=R) cp (A.more p fun _ z => z.bx _ hv)
      exact ⟨q,fun _ => b⟩
    exact ⟨0,fun h => (hv h).elim⟩
  let u : V → K := fun v => choose (b v)
  have slope (v) (hv : v∈s) : Follows A (fun n => X n v) (u v) := choose_spec (b v) hv
  have separated (v w : V) (a : v∈s) (b : w∈s) (z : A.p (fun n => X n v+1 ≤ X n w)) :
      u v+1≤u w := compare_limit (follows_add (slope _ a) (Follows.fixed A 1)) (slope _ b) z
  have ang : Gap dots t u := by
    intro e he f hf
    obtain ⟨a,b,c,d⟩ := g.g.vertices _ he
    obtain ⟨a',b',c',d'⟩ := g.g.vertices _ hf
    exact ⟨separated _ _ a b' (A.more p fun _ o => (o.gp _ he _ hf).1),
      separated _ _ b c' (A.more p fun _ o => (o.gp _ he _ hf).2.1),
      separated _ _ c d' (A.more p fun _ o => (o.gp _ he _ hf).2.2)⟩
  have ac : Array101.OrderCut.Clear t dots.A dots.C := fun _ m _ n =>
    role_unique (l:=.A) (q:=.C) g (by intro h; cases h) m n
  have bd : Array101.OrderCut.Clear t dots.B dots.D := fun _ m _ n =>
    role_unique (l:=.B) (q:=.D) g (by intro h; cases h) m n
  refine ⟨u,g.nd,ac,bd,ang,?_,fun _ he v att => A.more p fun _ o => (native o).sh _ he v att,
    fun _ he _ hf ne => A.more p fun _ o eq => ne (o.collision he hf eq)⟩
  intro e he v att
  apply slope
  apply incident_mem g he
  change e.a=v ∨ e.b=v ∨ e.c=v ∨ e.d=v at att
  unfold attends; grind

theorem project (A:Ultra) (cp:Supremum K) (q:List V→List (Quad V)→Prop)
    (source: ∀n:Nat, ∃d : Snapshot V K, Raw d.s d.t d.x d.y d.z R ∧ q d.s d.t ∧
      d.s.length≤k ∧ ∀e∈d.t, shinesOn H n d.x d.z e) :
    ∃s t x X Y Z, Sample A dots t x X Y Z ∧ Live A R H t x X Y Z ∧
      q s t ∧ Aperture101.Ground dots s t := by
  obtain ⟨d,h⟩ := Classical.axiomOfChoice source
  obtain ⟨v,_,fix⟩ := A.some (faces k) (fun n f => face dots (d n).s (d n).t = f)
    (A.all (fun n => ⟨_,(h n).1.face_mem (h n).2.2.1,rfl⟩))
  obtain ⟨m,hm⟩ := Ultra.exists_at fix
  have a (n : Nat) : ∃p : (V → K) × (V → K) × (Quad V → K×K),
      face dots (d n).s (d n).t=v → Raw (d m).s (d m).t p.1 p.2.1 p.2.2 R ∧
        ∀e∈(d m).t, shinesOn H n p.1 p.2.2 e := by
    by_cases hit : face dots (d n).s (d n).t=v
    · obtain ⟨X,Y,Z,b,c⟩ := form (h m).1 (h n).1 (hm.trans hit.symm)
      refine ⟨(X,Y,Z),fun _ => ⟨b,?_⟩⟩
      intro e he
      obtain ⟨g,u,p,q,r,t,z⟩:=c e he
      change shinesOn _ _ X Z _
      unfold shinesOn;rw [p,q,r,t,z];exact (h n).2.2.2 g u
    exact ⟨((d n).x,(d n).y,(d n).z),fun w => (hit w).elim⟩
  obtain ⟨p,b⟩ := Classical.axiomOfChoice a
  obtain ⟨x,r⟩ := display (A:=A) (X:=fun n => (p n).1) (Y:=fun n => (p n).2.1)
    (W:=fun n => (p n).2.2) cp (A.more fix fun n m=>(b n m).1)
  exact ⟨(d m).s,(d m).t,x,_,_,_,r,⟨(d m).s,A.more fix b⟩,(h m).2.1,(h m).1.gr.g.vertices⟩

end
end Aperture101.Glint
