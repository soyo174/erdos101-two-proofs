import RippleTide101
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

open CapVal101 (attends)
open Meridian (role_distinct)
open Wave (singlemem)

theorem Soft.neighbor (q:Raw s T x y w R) (l:Soft T x z₂ S δ) (he:e∈T)
    (ep:0<ε) (ev:ε*(8*R+4)=1) (ed:δ≤ε) (u₀:1≤rad (z₂ (name i e))):
    ∃k:Role,k≠i ∧ ¬Box ε (z₂ (name k e)):=by
  apply Classical.byContradiction
  intro h
  let v:=fun p=>(S e).1*x p+(S e).2
  have t (k:Role) (n:k≠i):rad (v (name k e))≤2*ε:=by
    have a:Box ε (z₂ (name k e)):=Classical.byContradiction fun g=>h ⟨k,n,g⟩
    have b:=l e he k
    change Box δ (z₂ (name k e)-v (name k e)) at b
    rw [rad_box];unfold Box at *;grind
  obtain ⟨a,b,ab,ai,bi⟩:=Wave.other i
  have r:=Wave.BigNear (q.restrict (List.singleton_sublist.mpr he))
    (show Lift [e] x v (fun _=>(S e).1) (fun _=>(S e).2) from fun _ _ _=>rfl)
    List.mem_cons_self ab (t _ bi) (t _ ai) i
  have b₀:=l e he i
  change Box δ (z₂ (name i e)-v (name i e)) at b₀
  rw [rad_box] at r
  unfold rad at u₀;unfold Box at *
  grind

theorem launch (q:Raw s T x y w R) (l:Soft T x z₂ S δ)
    (ep:0<ε) (ev:ε*(8*R+4)=1) (ed:δ≤ε)
    (g:Strong s T d) (ns:2≤s.length) (p:V) (sp:p∈s) (u₀:1≤rad (z₂ p)):
    s.length≤2*d*count s (fun j=>¬Box ε (z₂ j)):=by
  let E:=Hol.select T (link (·=p))
  have a:=g (·=p)
  have j:=Abel.cntSplit s (·=p)
  rw [singlemem q.gr.nv sp,Nat.one_mul] at a
  rw [singlemem q.gr.nv sp] at j
  have b:s.length≤2*d*E.length:=by
    rw [Nat.mul_assoc];unfold E;change _≤2*(d*count _ _);omega
  let H:=Hol.select s (fun j=>¬Box ε (z₂ j))
  have pair (e:Quad V) : ∃r:V,e∈E→r∈H ∧ attends e r ∧ r≠p:=by
    by_cases u:e∈E
    · obtain ⟨he,i,_,eq,_⟩:=select_in u
      have nb (k:Role) (n:k≠i):name k e≠p:=eq ▸ role_distinct (q.gr.g.properE _ he) n
      obtain ⟨k,n,ak⟩:=Soft.neighbor q l he ep ev ed (i:=i) (by rw [eq];exact u₀)
      exact ⟨_,fun _=>⟨selected.mpr ⟨Meadow.seen q he k,ak⟩,Meridian.chosen k e,nb k n⟩⟩
    exact ⟨p,fun h=>False.elim (u h)⟩
  have info (e:Quad V) (he:e∈E): attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in he;rw [←eq];exact Meridian.chosen i e
  let f:=fun e=>(pair e).choose
  have y (e:Quad V) (he:e∈E):= (pair e).choose_spec he
  have n:E.length≤H.length:=by
    refine Abel.charge (m:=H) (f:=f) (q.gr.nd.sublist List.filter_sublist)
      (fun _ h=>(y _ h).1) ?_
    intro e he i hi eq
    have z₁:attends e (f i):=eq ▸ (show attends e (f e) from (y _ he).2.1)
    exact Variation.two_labels q.gr q.sh q.gp (select_in he).1 (select_in hi).1 z₁
      (y _ hi).2.1 (info _ he) (info _ hi) (y _ hi).2.2
  exact Nat.le_trans b (Nat.mul_le_mul_left _ n)

theorem force (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat)
    (rp:1≤R) (dp:0<d) (bp:0<B):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {T:List (Quad V)} {x y z:V→K} {w S:Quad V→K×K},
      N≤s.length→Raw s T x y w R→Strong s T d→Soft T x z S δ→
      (∀p∈s,Box 1 (z p))→(∃p∈s,1≤rad (z p))→
      B*count s (fun p=>Box δ (z p))<s.length:=by
  obtain ⟨ε,ep,ev⟩:=scale_down (w:=8*R+4) (by grind) (show (0:K)<1 by grind)
  obtain ⟨N,np,δ,t,u⟩:=shared law cg bar cp R d B (2*d) rp dp bp ep
  obtain ⟨η,et,eh,ed⟩:∃η:K,0<η ∧ η≤δ ∧ η≤ε:=by
    by_cases a:δ≤ε
    · exact ⟨δ,t,Std.le_refl _,a⟩
    exact ⟨ε,ep,by grind,Std.le_refl _⟩
  refine ⟨N+2,by omega,η,et,?_⟩
  intro s T x y z w S n q g l cm m
  obtain ⟨p,sp,zp⟩:=m
  have a:=launch q l ep ev ed g (by omega) p sp zp
  have b:=u (by omega) q (l.widen eh) cm g (Nat.le_trans a (Nat.mul_le_mul_left _
    (count_mono _ (fun _ _ t w=>t w.2))))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono _ (fun i _ h=>
    ⟨by unfold Box;grind,h.widen eh⟩))) b
end
end Array101.Ripple
#print axioms Array101.Ripple.force