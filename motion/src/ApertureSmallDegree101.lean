import ApertureRulers101
/- A subexponential field-degree estimate for finite separated arrays. -/
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]

namespace Mix
variable {l : List K} {s : List J} {S : K → Prop}
theorem squeezed (g : J → I → Bi S) (B : Base S) {r : List K} {k : Nat} (a : ∀ x∈l, Tin S r k x)
    (nd : s.Nodup) (c : J→K)
    (diag : Cofactor.Resolves s (fun j i => (Bi.diagonal S).m (g j i)))
    (pack : ∀ j∈s, ∀ i, Pack S l (g j i))
    (ker : ∀ i, tot s (fun j => ((Bi.r S).m (c j)-(Bi.l S).m (c j))*g j i) = 0) :
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (c j)) ∧
    ∃ b : List K, b.length=(s.length*(l.length*k)+1)^r.length ∧ ∀ z, U z → Span S b z := by
  obtain ⟨t,_,no⟩ := Cofactor.minor _ nd diag
  have d : Bi.diag (det g s t) ≠ 0 := by rw [←image_det] at no;exact no
  obtain ⟨b,hb,laws⟩ := (pack_det g pack t).compressed B a d
  refine ⟨Equal (det g s t),Equal.field _ B,fun _ z => Equal.base _ z,?_,b,
    hb,laws⟩
  intro j m
  have h := annihilate g _ ker m t
  unfold Equal
  grind

end Mix

open CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
variable {s k v F : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {S : K → Prop} {l : List K} {e f : Quad V} {i : V} {d : Nat}
open Cofactor
theorem narrow (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sub : F ⊆ s) (pi : Pins s (pencil t) (normal x Z) F)
    (B : Base S) (a : ∀ i∈s, Made S (controls k x y) x y 900 i) (fix : ∀ i∈F, S (x i) ∧ S (y i)) :
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (x j) ∧ U (y j)) ∧
    ∃ b : List K, b.length=(2*s.length*((s.length+1)*900)+1)^(2*k.length) ∧ ∀ z, U z → Span S b z := by
  have d : Resolves (columns s) (fun j i => (Bi.diagonal S).m (coeff S t F x Z j i)) := by
    rw [selected]
    exact matrix g.nv sub pi
  have htin : ∀ z∈1::s.map x, Tin S (controls k x y) 900 z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨1,by grind,.use (crate_one _ _),by rw [Semiring.one_mul];exact .use (crate_one _ _)⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (a i hi).1
  obtain ⟨U,u,v,w,b,h,k⟩ := Mix.squeezed _ B htin (column_nd g.nv) (arg x y) d
    (fun j _ => written g j) (kr g sh fix)
  refine ⟨U,u,v,fun i m => ⟨w (i,false) ((column_mem _).mpr m),w (i,true) ((column_mem _).mpr m)⟩,
    b,?_,k⟩
  simpa only [column_len,List.length_cons,List.length_map,control_size] using h


def ChildField (s : List V) (t : List (Quad V)) (x y : V → K) (Z : Quad V → K×K)
    (F k : List V) :=
  ∀ S : K → Prop, Base S → (∀ i∈F, S (x i) ∧ S (y i)) →
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (x j) ∧ U (y j)) ∧
      (∀ e∈t, U (Z e).1 ∧ U (Z e).2) ∧
      ∃ b : List K, b.length=(2*s.length*((s.length+1)*900)+1)^(2*k.length) ∧ ∀ z, U z → Span S b z

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem compressed (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sub : F ⊆ s) (pi : Pins s (pencil t) (normal x Z) F) (sep : Gap Net.dots t x)
    (a : ∀ S : K→Prop, ∀ i∈s, Made S (controls k x y) x y 900 i) :
    ChildField s t x y Z F k := by
  intro S B fix
  obtain ⟨U,u,b,p,k⟩ := narrow g sh sub pi B (a S) fix
  refine ⟨U,u,b,p,?_,k⟩
  intro e he
  have a : attends e e.a := by simp [attends]
  have c : attends e e.b := by simp [attends]
  obtain ⟨x₁,y₁⟩ := p _ (incident_mem g he a)
  obtain ⟨x₂,y₂⟩ := p _ (incident_mem g he c)
  have m := (order sep he).1
  have nz : x e.b - x e.a ≠ 0 := by grind
  have k₁ := sh e he e.a a
  have k₂ := sh e he e.b c
  have slope : U (Z e).1 := by
    have sym := u.mul (u.sub y₂ y₁) (u.inv (u.sub x₂ x₁) nz)
    rwa [show (y e.b-y e.a)*(x e.b-x e.a)⁻¹=(Z e).1 by grind] at sym
  have res := u.sub y₁ (u.mul slope x₁)
  rw [show y e.a-(Z e).1*x e.a=(Z e).2 by grind] at res
  exact ⟨slope,res⟩



def degreeCap (B n : Nat) := (2*n*((n+1)*900)+1)^(2*Harvest.bill (8*B) n)

def Short (B n : Nat) (s F : List V) (t : List (Quad V)) (x y : V→K)
    (Z : Quad V→K×K) :=
  ∀ S : K → Prop, Base S → (∀ i∈F, S (x i) ∧ S (y i)) →
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (x j) ∧ U (y j)) ∧
      (∀ e∈t, U (Z e).1 ∧ U (Z e).2) ∧
      ∃ b : List K, b.length ≤ degreeCap B n ∧ ∀ z, U z → Span S b z

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shorter {B n : Nat} (sn : s.length ≤ n) (kn : k.length ≤ Harvest.bill (8*B) n)
    (a : ChildField s t x y Z F k) : Short B n s F t x y Z := by
  intro S b u
  obtain ⟨U,p,q,r,o,f,h,z⟩ := a S b u
  refine ⟨U,p,q,r,o,f,?_,z⟩
  unfold degreeCap
  rw [h]
  refine Nat.le_trans (Nat.pow_le_pow_left ?_ _) (Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_left _ kn))
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ sn)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right sn _))) _

/-- Still only 4096B pinned labels. Every other coordinate belongs to a
single extension with a spanning list of length at most
(1800 n(n+1)+1)^(2 bill(8B,n)), where bill(8B,n)=O_B(√n).
The control set is NOT added to the ground field. -/
theorem small_degree {E : Type} (cp : Supremum K) (h : Net.Inputs V E K) :
    ∃ B A : Nat, 0<B ∧ 0<A ∧ ∀ m:Nat, ∃ n:Nat, ∃ r : List V, ∃ u : List (Quad V),
    ∃ F:List V, ∃ x y:V→K, ∃ Z : Quad V→K×K,
      m ≤ n ∧ r.length ≤ n ∧ n^2 ≤ 2*B*u.length ∧
      FrameGraph r u (point x y) ∧ ThinLines r (point x y) ∧
      Net.Shines u x y Z ∧ Gap Net.dots u x ∧ (∀ i∈r, Box (A:K) (x i)) ∧
      (∀ i ∈ r, 2*(n/(4*B)) ≤ (pencil u i).length) ∧
      F ⊆ r ∧ F.length ≤ 4096*B ∧ Pins r (pencil u) (normal x Z) F ∧ Short B n r F u x y Z := by
  obtain ⟨B,A,b,a,step⟩ := from_inputs cp h
  refine ⟨B,A,b,a,?_⟩
  intro m
  obtain ⟨n,r,u,T,x₀,y₀,Z₀,ms,nr,big,g,thin,sh,sep,box,dep,sub,lim,pin,_⟩ :=
    step (m+4*B+(16*B)*(16*B))
  have q : 2*(8*B) ≤ n.sqrt := by
    apply Nat.le_of_not_gt
    intro bad
    have w := Nat.lt_succ_sqrt n
    have j : n.sqrt.succ ≤ 16*B := by omega
    have v := Nat.mul_le_mul j j
    omega
  have np : 0<n := by omega
  have rp : 0<r.length := by
    have nz : u≠[] := by
      intro eq
      rw [eq,List.length_nil,Nat.mul_zero,Nat.pow_two] at big
      exact Nat.not_lt_of_le big (Nat.mul_pos np np)
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ nz
    exact List.length_pos_of_mem (incident_mem g he (show attends e e.a by simp [attends]))
  obtain ⟨dp,dn,_⟩ := Variation.ratio (B:=B) (q:=u.length*2) (g:=u.length*2)
    b (by omega : 4*B ≤ n) (by rw [Nat.mul_comm u.length,←Nat.mul_assoc,Nat.mul_comm B 2];exact big)
    (by omega)
  obtain ⟨k,_,kc,ro⟩ := ruler_chart g sh sep nr rp dp dn q (by omega) dep
  have close := compressed g sh sub pin sep ro
  exact ⟨n,r,u,T,x₀,y₀,Z₀,by omega,nr,big,g,thin,sh,sep,box,dep,sub,lim,pin,
    shorter nr kc close⟩

end
end Aperture101.Trace
