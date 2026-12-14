import ApertureWindowpane101
/- Transfers ratio control to the same true chart that orders all observed cuts. -/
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
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e:Quad V}
theorem eclipse (p:Spray A R H D I t x y w X Y W) (m:e∈t):
    Follows A (fun n=>ratio dots (X n) e) (ratio dots x e):=by
  have u:=p.sample.slope e m e.a (.inl rfl)
  have v:=p.sample.slope e m e.b (.inr (.inl rfl))
  have z:=p.sample.slope e m e.c (.inr (.inr (.inl rfl)))
  have a:x e.a+1≤x e.b:=(p.sample.gap _ m _ m).1
  simpa only [ratio,dots,Field.div_eq_mul_inv] using
    (z.sub u).prod ((v.sub u).inv (by grind))

theorem ephemeris (p:Spray A R H D I t x y w X Y W) (m:e∈t) :
    Box (2*R) (ratio dots x e):=by
  have k (i:V) (h:Hit dots e i):Box R (x i):=by
    apply sealed (p.sample.slope _ m _ h)
    apply A.more p.native_chart
    rintro n ⟨s,g,_⟩
    have := g.gr.g.vertices _ m
    apply g.bx
    change e.a=i ∨ e.b=i ∨ e.c=i ∨ e.d=i at h
    grind
  have r:=k e.a (.inl rfl)
  have s:=k e.c (.inr (.inr (.inl rfl)))
  have a:x e.a+1≤x e.b:=(p.sample.gap _ m _ m).1
  have b:ratio dots x e*(x e.b-x e.a)=x e.c-x e.a:=Field.div_mul_cancel (show x e.b-x e.a≠0 by grind)
  have z:0≤R:=by unfold Box at r;grind
  have h:=OrderedRing.mul_le_mul_of_nonneg_left (show 1≤x e.b-x e.a by grind) z
  unfold Box at *
  constructor <;> apply Variation.drop_right (show 0<x e.b-x e.a by grind) <;> grind

theorem Spray.peep (p:Spray A R H D I t x y w X Y W) (h:0<ε):
    ∃s a b Z,Raw s t a b Z R ∧ s.length^2≤D*t.length ∧ serial t w Z ∧
      ∀e∈t,Box ε (ratio dots a e-ratio dots x e):=by
  obtain ⟨_,_,ng⟩:=p.normal
  obtain ⟨n,⟨s,r,d,_⟩,k,j⟩:=Ultra.exists_at (A.both p.native_chart (A.both (straight ng)
    (A.every t _ (fun e i=>eclipse p i ε h))))
  exact ⟨_,_,_,_,r,d,k,j⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem avoid_cloud {l:List K} (a:l.length≤k) (p:0<t.length)
    (g:∀r:K,(k+1)*count t (fun e=>Box ε (ratio dots x e-r))≤t.length):
    ¬∀e∈t,∃r∈l,Box ε (ratio dots x e-r):=by
  let f:=fun (l:List K) e=>∃r∈l,Box ε (ratio dots x e-r)
  have j(l:List K):(k+1)*count t (f l)≤l.length*t.length:=by
    induction l with
    | nil=>rw [count,List.filter_eq_nil_iff.mpr (by simp [f])];simp
    | cons i l ih=>
      have k:=Radar.count_union (p:=f (i::l)) (q:=fun e=>Box ε (ratio dots x e-i)) (w:=f l)
        t (fun _ _=>by simp [f])
      rw [List.length_cons,Nat.add_mul l.length,Nat.one_mul,Nat.add_comm (l.length*t.length)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ k) (by
        rw [Nat.mul_add]; exact Nat.add_le_add (g i) ih)
  intro r
  have z:=j l
  have all:∀e∈t,f l e := r
  have all':count t (f l)=t.length:=by
    apply congrArg List.length
    apply List.filter_eq_self.mpr
    intro e h
    exact @decide_eq_true (f l e) (Classical.propDecidable _) (all e h)
  rw [all'] at z
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right (show l.length<k+1 by omega) p) z

end
end Aperture101.Glint
