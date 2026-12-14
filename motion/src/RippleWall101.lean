import RippleMist101
namespace Array101.Ripple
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

open Array101.Reed

open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

variable {z₂:V→K} {δ₀ ρ κ₀:K} {L₀:List V}

theorem link_bound (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (i o:Role) (rp:1≤R) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ δ≤ε ∧
    ∀{s:List V} {T:List (Quad V)} {x y z:V→K} {w S:Quad V→K×K},
      N≤s.length→Raw s T x y w R→Soft T x z S δ→(∀p∈s,Box 1 (z p))→
      D*count T (fun e=>low (fun _=>0) z δ (name i e) ∧
        ¬low (fun _=>0) z ε (name o e))<s.length^2:=by
  obtain ⟨B,l⟩:=arch cp (wide R)
  obtain ⟨n,_,u₀,p,u⟩:=solo_rare law cg bar cp R (tax D B) 1 i
  obtain ⟨η,a,v⟩:=scale_down (w:=3+2*R) (by grind) ep
  obtain ⟨δ₁,d,t⟩:=scale_down (w:=8+4*R) (by grind) (OrderedRing.mul_pos a p)
  let δ:=if δ₁≤η ∧ δ₁≤1 then δ₁ else if η≤1 then η else 1
  have d₀:0<δ ∧ δ≤1 ∧ δ≤δ₁ ∧ δ≤η:=by unfold δ;grind
  obtain ⟨N,j,k⟩:=grid (V:=V) cp l (show 0<δ+δ by grind) (4+4*R) n D
  have a₀:=OrderedRing.mul_nonneg (show 0≤η by grind) (show 0≤R by grind)
  refine ⟨_,j,δ,d₀.1,by grind,?_⟩
  intro s T x y z w S size q b cap
  apply Nat.lt_of_not_ge
  intro h
  let E:=select T (fun e=>low (fun _=>0) z δ (name i e) ∧ ¬low (fun _=>0) z ε (name o e))
  have f:E.Sublist T:=List.filter_sublist
  obtain ⟨s',_,T',v',q',g,r,G⟩:=k (q.restrict f) size h
    ((b.restrict f).capped (q.restrict f) cap d₀.2.1 rp) (b.restrict f).align
  have nz:=u g r q' 0
  obtain ⟨e,m⟩:=List.exists_mem_of_length_pos (show 0<T'.length by omega)
  have e' i hi:=(v'.trans f).subset (a:=i) hi
  have h' i hi:=(select_in (v'.subset (a:=i) hi)).2
  have c:=b.breaks q (e' _ m) (h' _ m).1.2 (fun o₀=>(h' _ m).2
    ⟨by unfold Box;grind,o₀⟩) d₀.2.2.2 v
  apply crowded (P:=fun h=>Box u₀ (x (name i h)-x (name i e))) (L:=T')
  · simpa using u g r q' (x (name i e))
  intro h m'
  exact b.batch q (e' _ m) (e' _ m') (h' _ m).1.2 (h' _ m').1.2
    (G _ m' _ m).1 (G _ m' _ m).2 c a
    (by rw [←t];exact OrderedRing.mul_le_mul_of_nonneg_right d₀.2.2.1 (by grind))

theorem border (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (l:List (Role×Role))
    (rp:1≤R) (pp:0<D) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ δ≤ε ∧
    ∀{s:List V} {T:List (Quad V)} {x y z:V→K} {w S:Quad V→K×K},
      N≤s.length→Raw s T x y w R→Soft T x z S δ→(∀p∈s,Box 1 (z p))→
      D*count T (fault (fun _=>0) z δ ε l)<s.length^2:=by
  induction l generalizing D with
  | nil=>
    refine ⟨1,by omega,ε,ep,Std.le_refl _,?_⟩
    intro s T x y z w S n _ _ _
    have z:count T (fault (fun _=>0) z ε ε [])=0:=by
      apply List.length_eq_zero_iff.mpr
      exact List.eq_nil_iff_forall_not_mem.mpr fun _ h=>by
        obtain ⟨_,p,_⟩:=(select_in h).2;simp at p
    rw [z,Nat.mul_zero];exact Nat.pow_pos n
  | cons a l ih=>
    obtain ⟨N,u,δ,v,_,g⟩:=link_bound law cg bar cp R (2*D) a.1 a.2 rp ep
    obtain ⟨M,p,η,z,h,t⟩:=ih (2*D) (by omega)
    refine ⟨M+N,by omega,if δ≤η then δ else η,by split <;> grind,by split <;> grind,?_⟩
    intro s T x y z w S n l' q cm
    refine purse (g (by omega) l' (q.widen (by split <;> grind)) cm) (t (by omega) l' (q.widen (by split <;> grind)) cm) ?_
    rintro e ⟨p,f,b,r⟩
    rcases List.mem_cons.mp f with rfl|m
    · exact .inl ⟨low_widen (by split <;> grind) _ b,r⟩
    exact .inr ⟨_,m,low_widen (by split <;> grind) _ b,r⟩

end
end Array101.Ripple
#print axioms Array101.Ripple.border