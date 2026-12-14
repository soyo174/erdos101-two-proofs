import ApertureFoyerChart101
/- Robust finite independence, without determinant restrictions or a uniform condition number over the growing samples. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}
variable {P:(V→K)→Prop} {G:List V} {f:V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Spike (P:(V→K)→Prop) (F:List V) (δ:K):Prop:=
  ∀p∈F,∃f,P f ∧ Box δ (f p-1) ∧ ∀q∈F,q≠p→Box δ (f q)

theorem divide (x:Box δ (a-1)) (v:Box δ b) (small:δ+δ≤1):Box 1 (b*a⁻¹):=by
  have h:0<a:=by unfold Box at x;grind
  have g:b*a⁻¹*a=b:=by rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind:a≠0),Semiring.mul_one]
  have n:rad b≤a:=by rw [Net.rad_box];unfold Box at *;grind
  have r:=congrArg rad g
  rw [Burst.mag_mul,show rad a=a by unfold rad;split <;> grind] at r
  rw [←Net.rad_box]
  apply Classical.byContradiction
  intro no
  have:=OrderedRing.mul_lt_mul_of_pos_right (show 1<rad (b*a⁻¹) by grind) h
  grind

theorem discard (u:Box δ a) (v:Box δ b) (h:Box 1 c) (e:δ+δ≤R):Box R (a-c*b):=by
  have l:=OrderedRing.mul_le_mul_of_nonneg_right ((Net.rad_box ..).mpr h) (Burst.mag_nonneg b)
  have z:Box δ (c*b):=by
    rw [←Net.rad_box,Burst.mag_mul]
    rw [←Net.rad_box] at v
    grind
  unfold Box at *
  grind

theorem spike_tail (a:Space P) (nd:(p::F).Nodup) (g:Spike P (p::F) δ)
    (n:P f) (w:Box δ (f p-1)) (r:∀i∈F,Box δ (f i))
    (v:δ+δ≤1) (u:δ+δ≤R):
    Spike (fun z=>P z ∧ z p=0) F R:=by
  intro q i
  obtain ⟨z,az,bz,hz⟩:=g q (List.mem_cons_of_mem _ i)
  have m:p≠q:=by intro e;exact (List.nodup_cons.mp nd).1 (e.symm ▸ i)
  let c:=z p*(f p)⁻¹
  have c₀:Box 1 c:=divide w (hz _ List.mem_cons_self m) v
  have nf:f p≠0:=by unfold Box at w;grind
  refine ⟨_,⟨a.erase az n c,?_⟩,?_,?_⟩
  · dsimp [c];grind
  · have j:=discard bz (r _ i) c₀ u
    rwa [show z q-1-c*f q=z q-c*f q-1 by grind only] at j
  intro j k y
  exact discard (hz _ (List.mem_cons_of_mem _ k) y) (r _ k) c₀ u

theorem small_fee (h:0<R):∃δ:K,0<δ ∧ δ+δ≤1 ∧ δ+δ≤R:=by
  obtain ⟨θ,p,q⟩:=halve K
  by_cases n:R≤1
  · exact ⟨θ*R,OrderedRing.mul_pos p h,by rw [←Semiring.right_distrib,q];grind,
      by rw [←Semiring.right_distrib,q];grind⟩
  exact ⟨_,p,by grind,by grind⟩


theorem stable (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (n:Nat):
    ∃δ:K,0<δ ∧ ∀{V:Type}{P:(V→K)→Prop}{F s G:List V},
    F.length=n→F.Nodup→F⊆s→Space P→Spike P F δ→Key P s G→
    n≤G.length ∧ (G.length≤n→Key P s F):=by
  induction n with
  | zero=>
    refine ⟨1,by grind,?_⟩
    intro V P F s G y _ _ _ _ g
    refine ⟨by omega,?_⟩
    intro e
    have k:G=[]:=List.eq_nil_of_length_eq_zero (by omega)
    have v:F=[]:=List.eq_nil_of_length_eq_zero y
    rwa [k,←v] at g
  | succ n ih=>
    obtain ⟨R,h,o⟩:=ih
    obtain ⟨δ,p,v,u⟩:=small_fee h
    refine ⟨δ,p,?_⟩
    intro V P F s G y b a d l g
    cases F with
    | nil=>simp at y
    | cons q F=>
      have r:q∈s:=a List.mem_cons_self
      have w:=List.nodup_cons.mp b
      obtain ⟨f,j,k,z⟩:=l q List.mem_cons_self
      have e:f q≠0:=by unfold Box at k;grind
      obtain ⟨H,y₀,c⟩:=Array101.Harp.trade d (fun _ m r₀=>g _ m r₀ q r) j e
      have t:=spike_tail d b l j k (fun i m=>z i (List.mem_cons_of_mem _ m)
        (fun no=>w.1 (no ▸ m))) v u
      have fg:Key (fun f=>P f ∧ f q=0) s H:=
        fun f m b₀=>g f m.1 (c f m.1 m.2 b₀)
      obtain ⟨a₀,b₀⟩:=o (by simpa using y) w.2
        (fun _ i=>a (List.mem_cons_of_mem _ i)) (d.fix q) t fg
      refine ⟨by omega,?_⟩
      intro x z m j
      exact b₀ (by omega) z ⟨m,j _ List.mem_cons_self⟩
        (fun _ i=>j _ (List.mem_cons_of_mem _ i))

end Foyer
end
end Aperture101.Motion
