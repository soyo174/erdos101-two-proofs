import ReedTask101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem footprint (h:Raw s T x y w R) :
    ∃l:List V,l.Sublist s ∧ Raw l T x y w R ∧
      l.length≤count s (left T)+count s (right T):=by
  let l:=select s (fun i=>left T i ∨ right T i)
  have k:l.Sublist s:=List.filter_sublist
  have u (e:Quad V) (p:e∈T):e.a∈l ∧ e.b∈l ∧ e.c∈l ∧ e.d∈l:=by
    obtain ⟨a,b,c,d⟩:=h.gr.g.vertices _ p
    exact ⟨selected.mpr ⟨a,.inl ⟨_,p,.inl rfl⟩⟩,selected.mpr ⟨b,.inl ⟨_,p,.inr rfl⟩⟩,
    selected.mpr ⟨c,.inr ⟨_,p,.inl rfl⟩⟩,selected.mpr ⟨d,.inr ⟨_,p,.inr rfl⟩⟩⟩
  refine ⟨_,k,smaller h k (List.Sublist.refl _) u,?_⟩
  change count s (fun i=>left T i ∨ right T i)≤_
  simp only [Hol.count_total,←Hol.total_plus]
  exact Hol.total_mono s (fun i _=>by unfold Hol.yes;grind)

theorem half (h:Raw s T x y w R) (a b:Role) (ne:a≠b) (p:V→Prop)
    (w₀:∀e∈T,p (name a e) ∧ p (name b e)):T.length≤(count s p)^2:=by
  let l:=select s p
  rw [Nat.pow_two,show count s p=l.length from rfl,←box_length]
  apply charge (f:=fun e=>(name a e,name b e)) h.gr.nd
  · exact fun e m=>mem_box.mpr ⟨selected.mpr ⟨Meadow.seen h m a,(w₀ _ m).1⟩,
      selected.mpr ⟨Meadow.seen h m b,(w₀ _ m).2⟩⟩
  intro e m f n eq
  have d:name a e=name a f:=congrArg Prod.fst eq
  have j:name b e=name b f:=congrArg Prod.snd eq
  apply Variation.two_labels h.gr h.sh h.gp m n (Meridian.chosen a e) _ (Meridian.chosen b e) _
  · exact Meridian.role_distinct (h.gr.g.properE _ m) ne
  · rw [d];exact Meridian.chosen _ _
  · rw [j];exact Meridian.chosen _ _

theorem space (h:Raw s T x y w R):
    T.length≤(count s (left T))^2 ∧ T.length≤(count s (right T))^2:=by
  exact ⟨half h .A .B (by simp) _ (fun _ m=>⟨⟨_,m,.inl rfl⟩,⟨_,m,.inr rfl⟩⟩),
    half h .C .D (by simp) _ (fun _ m=>⟨⟨_,m,.inl rfl⟩,⟨_,m,.inr rfl⟩⟩)⟩


theorem rich {a b t i:Nat} (l:t≤a^2) (r:t≤b^2) (h:a*b≤i*t) (lt:0<t):
    (a+b)^2≤(2*i)^2*t:=by
  have h₀ : a^2≤i^2*t:=by
    apply Nat.le_of_mul_le_mul_right _ lt
    apply Nat.le_trans (Nat.mul_le_mul_left _ r)
    rw [←Nat.mul_pow,Nat.mul_assoc]
    rw [←Nat.pow_two,←Nat.mul_pow]
    exact Nat.pow_le_pow_left h _
  have h₁ : b^2≤i^2*t:=by
    apply Nat.le_of_mul_le_mul_right _ lt
    apply Nat.le_trans (Nat.mul_le_mul_left _ l)
    rw [←Nat.mul_pow,Nat.mul_comm b a,Nat.mul_assoc]
    rw [←Nat.pow_two,←Nat.mul_pow]
    exact Nat.pow_le_pow_left h _
  rw [Nat.mul_pow,Nat.mul_assoc]
  rcases Nat.le_total a b with k|k
  · have :=Nat.pow_le_pow_left (show a+b≤2*b by omega) 2
    rw [Nat.mul_pow] at this
    exact Nat.le_trans this (Nat.mul_le_mul_left _ h₁)
  have :=Nat.pow_le_pow_left (show a+b≤2*a by omega) 2
  rw [Nat.mul_pow] at this
  exact Nat.le_trans this (Nat.mul_le_mul_left _ h₀)

end
end Array101.Reed
#print axioms Array101.Reed.rich