import RippleGross101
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

variable {p:V}
open Meridian (role_distinct)
open CapVal101 (attends)

theorem nearBand (l:Flex s T x y U V₀ w S R η) (m:e∈T)
    (a:low U V₀ η (name i e)) (c:rad (S e).1<η) (j o:Role):
    rad (Reed.cross x y (name j e) (U (name j e)) (V₀ (name j e)) (name o e))
      ≤(2*R*(2*R+5))*η:=by
  have r:=l.off m a
  have g:=product (Std.le_of_lt c) (z_link l.raw (lift_y l.raw) m i j).2
  have u:=Reed.plus g r
  have f:=l.pass e m j
  have z:=Reed.plus u ((rad_box _ _).mpr f)
  rw [show (S e).1*(x (name j e)-x (name i e))+((S e).1*x (name i e)+(S e).2)+
      (V₀ (name j e)-(w e).1*U (name j e)-((S e).1*x (name j e)+(S e).2))=
      V₀ (name j e)-(w e).1*U (name j e) by grind,
      show η*(2*R)+4*η+η=η*(2*R)+5*η by grind] at z
  have t:=product (z_link l.raw (lift_y l.raw) m o j).2 z
  rw [show (x (name j e)-x (name o e))*(V₀ (name j e)-(w e).1*U (name j e))=
      Reed.cross x y (name j e) (U (name j e)) (V₀ (name j e)) (name o e) by
      unfold Reed.cross;rw [linked l.raw m,linked l.raw m];grind,
    show 2*R*(η*(2*R)+5*η)=2*R*(2*R+5)*η by grind] at t
  exact t

theorem nearCount (l:Flex s T x y U V₀ w S R η) (i j:Role) (p:V):
    count T (fun e=>side U V₀ S i j η ε e ∧ name j e=p)≤
      count s (fun z=>rad (Reed.cross x y p (U p) (V₀ p) z)≤2*R*(2*R+5)*η):=by
  let F:=select T (fun e=>side U V₀ S i j η ε e ∧ name j e=p)
  obtain ⟨o,_,_,n,_⟩:=Wave.other j
  refine charge (f:=name o) (l:=F) (l.raw.gr.nd.sublist List.filter_sublist) ?_ ?_
  · intro e h
    obtain ⟨m,⟨a,_,g⟩,rfl⟩:=select_in h
    exact selected.mpr ⟨Meadow.seen l.raw m o,nearBand l m a g _ _⟩
  intro e m f k eq
  obtain ⟨z,_,eq₁⟩:=select_in m
  obtain ⟨t,_,eq₂⟩:=select_in k
  have t₀:attends e (name o f):=eq ▸ Meridian.chosen o e
  exact Variation.two_labels l.raw.gr l.raw.sh l.raw.gp z t t₀ (Meridian.chosen o f)
    (show attends e (name j f) from by rw [eq₂,←eq₁];exact Meridian.chosen j e)
    (Meridian.chosen j f) (role_distinct (l.raw.gr.g.properE _ t) n)


theorem slim (l:Flex s T x y U V₀ w S R η) (i j:Role)
    (g:Normed s T x D A) (a:1≤A) (z:gain R*(A*(2*R*(2*R+5)*η))=ε) (n:0<s.length):
    D*count T (side U V₀ S i j η ε)<s.length^2:=by
  let F:=fun p=>count T (fun e=>side U V₀ S i j η ε e ∧ name j e=p)
  have bound (p:V) (_:p∈s): D*F p<s.length:=by
    apply Nat.lt_of_not_ge
    intro r
    have m:=Nat.le_trans r (Nat.mul_le_mul_left _ (nearCount (η:=η) (ε:=ε) l i j p))
    have a₀:=g.control (crossLift l.raw p (U p) (V₀ p)) _ m (by grind) (C:=2*R*(2*R+5)*η)
      (fun _ _ t=>t)
    have q:=tall l.raw l.ori a₀
    rw [z] at q
    have zero:F p=0:=by
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e h
      obtain ⟨_,⟨_,u,_⟩,k⟩:=select_in h
      apply u
      rw [k]
      exact ⟨(rad_box _ _).mp q.1,(rad_box _ _).mp q.2⟩
    rw [zero,Nat.mul_zero] at r;omega
  have r:=Nat.mul_le_mul_left D (Hol.cover s T (name j) (side U V₀ S i j η ε)
    (fun _ h=>Meadow.seen l.raw h _))
  rw [←total_const] at r
  have z₀:=Hol.total_le s (fun p=>D*F p) (s.length-1)
    (fun p h=>Nat.le_sub_one_of_lt (bound p h))
  exact Nat.lt_of_le_of_lt (Nat.le_trans r z₀)
    (by rw [Nat.pow_two];exact Nat.mul_lt_mul_of_pos_left (by omega) n)

theorem gate (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d D:Nat) (i j:Role) (rp:1≤R) (dp:0<d) (pp:0<D) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Flex s T x y U V₀ w S R δ→Strong s T d→
      D*count T (fun e=>low U V₀ δ (name i e) ∧ ¬low U V₀ ε (name j e))<s.length^2:=by
  obtain ⟨M,mp,A,ap,h⟩:=Wave.force law cg bar cp R d (2*D) (by grind) dp (by omega)
  obtain ⟨η,g,k⟩:=scale_down (OrderedRing.mul_pos (show 0<gain R by unfold gain;grind)
    (OrderedRing.mul_pos (show 0<A by grind)
      (OrderedRing.mul_pos (show 0<2*R by grind) (show 0<2*R+5 by grind)))) ep
  have eq:gain R*(A*(2*R*(2*R+5)*η))=ε:=by rw [←k];grind
  obtain ⟨N,u,δ,q,r⟩:=gross law cg bar cp R (2*D) i rp g
  refine ⟨M+N,by omega,if δ≤η then δ else η,by split <;> grind,?_⟩
  intro s T x y U V₀ w S n l z
  refine purse (r (by omega) (l.widen (by split <;> grind)))
    (slim (l.widen (by split <;> grind)) i j (h (by omega) l.raw z) ap eq (by omega)) ?_
  intro e a
  by_cases b:η≤rad (S e).1
  · exact .inl ⟨low_widen (by split <;> grind) _ a.1,b⟩
  exact .inr ⟨low_widen (by split <;> grind) _ a.1,a.2,Std.not_le.mp b⟩


theorem gates (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d D:Nat) (l:List (Role×Role))
    (rp:1≤R) (dp:0<d) (pp:0<D) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ δ≤ε ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Flex s T x y U V₀ w S R δ→Strong s T d→
      D*count T (fault U V₀ δ ε l)<s.length^2:=by
  induction l generalizing D with
  | nil=>
    refine ⟨1,by omega,ε,ep,Std.le_refl _,?_⟩
    intro s T x y U V₀ w S n _ _
    have z:count T (fault U V₀ ε ε [])=0:=by
      apply List.length_eq_zero_iff.mpr
      exact List.eq_nil_iff_forall_not_mem.mpr fun _ h=>by
        obtain ⟨_,p,_⟩:=(select_in h).2;simp at p
    rw [z,Nat.mul_zero];exact Nat.pow_pos n
  | cons a l ih=>
    obtain ⟨N,u,δ,v,g⟩:=gate law cg bar cp R d (2*D) a.1 a.2 rp dp (by omega) ep
    obtain ⟨M,p,η,z,h,t⟩:=ih (2*D) (by omega)
    refine ⟨M+N,by omega,if δ≤η then δ else η,by split <;> grind,by split <;> grind,?_⟩
    intro s T x y U V₀ w S n l' q
    refine purse (g (by omega) (l'.widen (by split <;> grind)) q) (t (by omega) (l'.widen (by split <;> grind)) q) ?_
    rintro e ⟨p,f,b,r⟩
    rcases List.mem_cons.mp f with rfl|m
    · exact .inl ⟨low_widen (by split <;> grind) _ b,r⟩
    exact .inr ⟨_,m,low_widen (by split <;> grind) _ b,r⟩

end
end Array101.Ripple
#print axioms Array101.Ripple.gates