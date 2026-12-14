import RippleBasin101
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

structure Flex (s:List V) (T:List (Quad V)) (x y U V₀:V→K) (w S:Quad V→K×K) (R δ:K):Prop where
  raw:Raw s T x y w R
  ori:Height s T x y w
  pass:Near T x U V₀ w S δ
  cap:bounded T w R
  vel:bounded T S R
  upper:∀p∈s,Box R (U p)

theorem Flex.widen (l:Flex s T x y U V₀ w S R δ) (h:δ≤ε):Flex s T x y U V₀ w S R ε:=
  ⟨l.raw,l.ori,l.pass.widen h,l.cap,l.vel,l.upper⟩

theorem Flex.off (l:Flex s T x y U V₀ w S R ε) (m:e∈T) (b:low U V₀ ε (name i e)):
    rad ((S e).1*x (name i e)+(S e).2)≤4*ε:=by
  have e:=l.pass _ m i
  have h:=diff ((rad_box _ _).mpr b.2) (product (slope l.raw l.ori m) ((rad_box _ _).mpr b.1))
  rw [rad_box] at h ⊢
  unfold Box at *;grind

theorem Flex.sweep (l:Flex s T x y U V₀ w S R δ) (t:e∈T) (h:g'∈T)
    (p:low U V₀ δ (name i e)) (q:low U V₀ δ (name i g'))
    (m:Box δ ((S g').1-(S e).1)) (n:Box δ ((S g').2-(S e).2))
    (c:η≤rad (S e).1) (a:0<η) (d:δ*(9+R)=η*ε) :
    Box ε (x (name i g')-x (name i e)):=by
  have r:=plus (product ((rad_box _ _).mpr m)
    ((rad_box _ _).mpr (l.raw.bx _ (Meadow.seen l.raw h i)))) ((rad_box _ _).mpr n)
  have z:=diff (diff (l.off h q) (l.off t p)) r
  rw [show (S g').1*x (name i g')+(S g').2-((S e).1*x (name i e)+(S e).2)-
      (((S g').1-(S e).1)*x (name i g')+((S g').2-(S e).2))=
      (S e).1*(x (name i g')-x (name i e)) by grind,mag_mul,
      show 4*δ+4*δ+(δ*R+δ)=η*ε by rw [←d];grind] at z
  have w₀:=OrderedRing.mul_le_mul_of_nonneg_right c (mag_nonneg (x (name i g')-x (name i e)))
  rw [←rad_box]
  exact Std.not_lt.mp (fun g=>Std.not_lt.mpr (Std.le_trans w₀ z)
    (OrderedRing.mul_lt_mul_of_pos_left g a))

theorem gross (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (i:Role) (rp:1≤R) (ep:0<η):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Flex s T x y U V₀ w S R δ→
      D*count T (fun e=>low U V₀ δ (name i e) ∧ η≤rad (S e).1)<s.length^2:=by
  obtain ⟨B,l⟩:=Ripple.basin (V:=V) cp R D
  obtain ⟨n,_,ε,p,u⟩:=solo_rare law cg bar cp R B 1 i
  obtain ⟨δ,d,t⟩:=scale_down (w:=9+R) (by grind) (OrderedRing.mul_pos ep p)
  obtain ⟨N,j,δ₀,h₀,k⟩:=l n _ d
  refine ⟨_,j,if δ≤δ₀ then δ else δ₀,by split <;> grind,?_⟩
  intro s T x y U V₀ w S b a
  apply Nat.lt_of_not_ge
  intro h
  let v₀:=if δ≤δ₀ then δ else δ₀
  have d₁:v₀≤δ:=by unfold v₀;split <;> grind
  have d₂:v₀≤δ₀:=by unfold v₀;split <;> grind
  let E:=select T (fun e=>low U V₀ v₀ (name i e) ∧ η≤rad (S e).1)
  have v:E.Sublist T:=List.filter_sublist
  obtain ⟨s',_,T',v',q,g,r,_,f⟩:=k (S:=S) (a.raw.restrict v) b h
    (fun _ h=>a.cap _ (v.subset h)) (fun _ h=>a.vel _ (v.subset h)) a.upper
    (fun _ h=>a.pass.widen d₂ _ (v.subset h))
  have nz:=u g r q 0
  obtain ⟨e,m⟩:=List.exists_mem_of_length_pos (show 0<T'.length by omega)
  have e' i hi:=(v'.trans v).subset (a:=i) hi
  have f' i hi:=(select_in (v'.subset (a:=i) hi)).2
  apply crowded (P:=fun h=>Box ε (x (name i h)-x (name i e))) (L:=T')
  · simpa using u g r q (x (name i e))
  intro h m'
  exact (a.widen d₁).sweep (e' _ m) (e' _ m') (low_widen d₁ _ (f' _ m).1) (low_widen d₁ _ (f' _ m').1)
    (f _ m' _ m).1 (f _ m' _ m).2 (f' _ m).2 ep t

end
end Array101.Ripple
#print axioms Array101.Ripple.gross