import MeadowTile101
namespace Array101.Meadow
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


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

theorem gap (cp:Supremum K) (x:List K) (h:α<β) :
    ∃u:K,α<u ∧ u<β ∧ u∉x:=by
  induction x generalizing β with
  | nil=>
    obtain ⟨n,t⟩:=Ultra.exists_at (compare_steps (tiny_follows cp)
      (Follows.fixed free (β-α)) (by grind))
    have :=tiny_pos K n
    exact ⟨α+tiny K n,by grind,by grind,by simp⟩
  | cons u x ih=>
    obtain ⟨v,w,q,p⟩:=ih h
    by_cases e:v=u
    · obtain ⟨t,m,s,k⟩:=ih w
      exact ⟨t,m,by grind,by simp only [List.mem_cons];grind⟩
    exact ⟨v,w,q,by simp [e,p]⟩

theorem divide_axis (cp:Supremum K) (x:List K) (p:0<δ) (q:δ+δ<ε)
    (n:Nat) (a:K) :
    ∃l:List K,l.length=n ∧ (∀u∈l,u∉x) ∧
      ∀y z:K,Interval a (a+n*δ) y→Interval a (a+n*δ) z→
        (∀u∈l,0<(y-u)*(z-u))→ Box ε (z-y):=by
  induction n generalizing a with
  | zero=>
    refine ⟨[],rfl,by simp,?_⟩
    intro y z t k _
    simp only [Semiring.natCast_zero,Semiring.zero_mul] at t k
    unfold Interval at *;unfold Box;grind
  | succ n ih=>
    obtain ⟨l,r,v,w⟩:=ih (a+δ)
    obtain ⟨u,t,b,o⟩:=gap cp x (show a+δ<a+δ+δ by grind)
    refine ⟨u::l,by simp [r],List.forall_mem_cons.mpr ⟨o,v⟩,?_⟩
    intro y z f d s
    have e:=meet (s _ List.mem_cons_self)
    rw [Semiring.natCast_succ,show a+(n+1)*δ=a+δ+n*δ by grind] at f d
    rcases e with j|j
    · exact w y z (by unfold Interval at *;grind) (by unfold Interval at *;grind)
        (fun i h=>s i (List.mem_cons_of_mem _ h))
    unfold Box;unfold Interval at *;grind

theorem bars (cp:Supremum K) (R:K) (p:0<ε) :
    ∃n:Nat,∀x:List K,∃l:List K,l.length=n ∧ (∀u∈l,u∉x) ∧
      ∀y z:K,Box R y→Box R z→(∀u∈l,0<(y-u)*(z-u))→Box ε (z-y):=by
  obtain ⟨k,w⟩:=Ultra.exists_at (compare_steps (approaching (tiny_follows cp) (tiny_follows cp))
    (Follows.fixed free ε) (by grind))
  let δ:=tiny K k
  have z:0<δ:=tiny_pos K k
  obtain ⟨n,r⟩:=arch cp ((R+R)*δ⁻¹)
  have t:=OrderedRing.mul_lt_mul_of_pos_right r z
  have f:=Field.mul_inv_cancel (show δ≠0 by grind)
  have g:(R+R)*δ⁻¹*δ=R+R:=by grind
  refine ⟨n,?_⟩
  intro x
  obtain ⟨l,d,v,b⟩:=divide_axis cp x z w n (-R)
  have e (y:K) (h:Box R y):Interval (-R) (-R+n*δ) y:=by unfold Box at h;unfold Interval;grind
  exact ⟨_,d,v,fun y u k q=>b _ _ (e _ k) (e _ q)⟩

end
end Array101.Meadow
#print axioms Array101.Meadow.bars