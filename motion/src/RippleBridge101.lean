import RippleChord101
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

open Variation (tot tc tn nn mono same single parseval bessel rms)
variable {p:V} {F:List V} {v₁' v₂:V→K} {Ψ:(V→K)→Prop} {C:K}
  {W₀:List (V→K)} {z₃:V→K}

variable {v₁:V→K}

variable {s':List V} {F₀ F₁:List V} {t':List (Quad V)}
  {θ ξ ν ψ:K} {C₁:K} {φ₁:V→V→K} {φ₂:V→Quad V→K×K}

theorem Pins.lower (h:Pins s T x F δ) (u:η≤δ) : Pins s T x F η:=by
  intro z S l a b
  obtain ⟨i,j,r⟩:=h z S (l.widen u) a b
  exact ⟨i,j,fun m=>r (m.widen u)⟩

theorem Pins.push (k:Pins s T x s' θ) (v:Pins s' t' x F δ) (l:t'⊆T)
    (th:0<θ) (a:0<δ) (b:δ≤1):Pins s T x F (θ*δ):=by
  intro z S m q n
  obtain ⟨i,t,j⟩:=k z S (m.widen (by
    have:=OrderedRing.mul_le_mul_of_nonneg_left b (Std.le_of_lt th);grind)) q n
  apply Classical.byContradiction
  intro r
  obtain ⟨c,p,f⟩:=scale_down a (show (0:K)<1 by grind)
  have u:Soft t' x z S (θ*δ):=fun _ h=>m _ (l h)
  have o:=v.control (Std.le_of_lt a) f p u (Std.le_of_lt (OrderedRing.mul_pos th a))
    (fun j hj=>Classical.byContradiction fun t=>r ⟨j,hj,t⟩) i t
  rw [show c*(θ*δ)=θ by grind] at o
  exact j o

theorem wide_keys (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K)
    (bar:Hol.Physical.Barrier V K) (cp:Supremum K) (R:K) (d B:Nat)
    (rp:1≤R) (dp:0<d) (bp:0<B):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ δ<1 ∧
    ∀{s s':List V} {T:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      N≤s.length→Raw s T x y w R→Strong s T d→s'⊆s→s'.Nodup→s.length≤B*s'.length→
      Pins s T x s' δ:=by
  obtain ⟨N,np,δ,v,h⟩:=force law cg bar cp R d B rp dp bp
  obtain ⟨u,g,q⟩:=scale_down (w:=δ+1) (by grind) v
  have a:=OrderedRing.mul_pos g v
  have j:u<1:=by
    apply Std.not_le.mp;intro k
    have:=OrderedRing.mul_le_mul_of_nonneg_right k (Std.le_of_lt v);grind
  refine ⟨N,np,u,g,j,?_⟩
  intro s s' T x y w n r z i m l
  apply Pins.lower _ (show u≤δ by grind)
  intro y S k a b
  have v:=h n r z k a b
  apply Classical.byContradiction
  intro no
  have e:s'.length≤count s (fun i=>Box δ (y i)):=by
    apply List.Nodup.length_le_of_subset m
    exact fun _ f=>selected.mpr ⟨i f,Classical.byContradiction fun e=>no ⟨_,f,e⟩⟩
  exact Nat.not_lt_of_ge (Nat.le_trans l (Nat.mul_le_mul_left _ e)) v

theorem caps (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K)
    (bar:Hol.Physical.Barrier V K) (cp:Supremum K) (R:K) (d:Nat) (rp:1≤R) (dp:0<d):
    ∃m:Nat,∀H:Nat,0<H→∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ δ<1 ∧
    ∀{s:List V} {T:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      N≤s.length→Raw s T x y w R→Strong s T H→s.length^2≤d*T.length→
      ∃F:List V,F⊆s ∧ F.length<m ∧ Pins s T x F δ:=by
  obtain ⟨m,ε,p,h⟩:=stabilize (V:=V) cp R d rp
  obtain ⟨c,l,b⟩:=scale_down (w:=ε+1) (by grind) p
  have u:=OrderedRing.mul_pos l p
  have j:c≤1:=by
    apply Std.not_lt.mp;intro k
    have:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt k) (Std.le_of_lt p);grind
  refine ⟨m,?_⟩
  intro H hp
  obtain ⟨N,np,δ,v,y₀,z⟩:=wide_keys law cg bar cp R H (2*d) rp hp (by omega)
  refine ⟨N+4*d,by omega,δ*c,OrderedRing.mul_pos v l,?_,?_⟩
  · have:=OrderedRing.mul_le_mul_of_nonneg_left j (Std.le_of_lt v);grind
  intro s T x y w n r g a
  obtain ⟨s',k,t',w₁,q,e,_,f⟩:=Wave.strong r (by omega) a
  obtain ⟨F,i,l₀,t⟩:=h (by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*d by omega);omega) q f
  exact ⟨F,List.Subset.trans i k.subset,l₀,(z (by omega) r g k.subset q.gr.nv e).push
    (t.lower (by grind)) w₁.subset v l j⟩

end
end Array101.Ripple
#print axioms Array101.Ripple.caps