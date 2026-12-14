import ApertureArchery101
import RippleBasin101
/- Near-compatible motions and uniformly small polynomial values: detect the angular coefficient. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)
open Array101.Reed
open Sundial

def Almost (V:Type) (R:K) (D k m:Nat):Prop:=
  ∀ε:K,0<ε→∃N:Nat,0<N ∧ ∃η ρ:K,0<η ∧ 0<ρ ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
    Raw s T x y w R→N≤s.length→bounded T w R→bounded T S R→
    (∀p∈s,Box R (U p))→Array101.Ripple.Near T x U V₀ w S η→∀f:ChartCoef K,
    (∀i∈ilist m 7,Box 1 (f i))→(∀e∈T,Box ρ (script m f (tuple k x w S e)))→
    D*count T (above m ε f w S)<s.length^2

theorem close_polynomial (law:Array101.Abel.NoCode V K) (cg:Array101.Hol.Physical.Cages V K) (bar:Array101.Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (D k m:Nat) (rp:1≤R):Almost V R D k m:=by
  intro ε ep
  obtain ⟨C,z⟩:=Array101.Ripple.basin (V:=V) cp R D
  obtain ⟨N,np,δ,dp,g⟩:=spring law cg bar cp R C 1 k m
  obtain ⟨h,hp,w₀⟩:=scale_down (w:=(2:K)) (by grind) ep
  obtain ⟨ρ,p,r⟩:=Coupled.relay cp (stable m) R R (OrderedRing.mul_pos dp hp)
  obtain ⟨M,o,η,op,y₀⟩:=z N _ p
  refine ⟨_,o,_,_,op,p,?_⟩
  intro s T x y U V₀ w S raw size b a u v f c e
  apply Nat.lt_of_not_ge
  intro more
  let G:=select T (above m ε f w S)
  have z₀:G.Sublist T:=List.filter_sublist
  obtain ⟨s',_,L,l₀,q,n,t,i,j⟩:=y₀ (S:=S) (raw.restrict z₀) size more
    (fun e m=>b _ (z₀.subset m)) (fun e m=>a _ (z₀.subset m)) u
    (fun e m=>v _ (z₀.subset m))
  have v₀:0<L.length:=by
    by_cases p:L.length=0
    · have :=Nat.pow_pos (n:=2) (Nat.lt_of_lt_of_le np n)
      rw [p,Nat.mul_zero] at t;omega
    omega
  obtain ⟨b',m'⟩:=List.exists_mem_of_length_pos v₀
  obtain ⟨e',o',bad⟩:=blank (select_in (l₀.subset m')).2 (g q n t m (Nat.le_refl _)) dp hp
    (show h<ε by grind)
  have lr:=l₀.trans z₀
  apply bad
  apply r _ _ _ (feed rp b a i j lr f c p m' o')
  · exact fun z=>q.bx _ (Array101.Meadow.seen q o' (Meridian.spinRole k z))
  rw [printed]
  change Box ρ (script m f (tuple k x w S e'))
  exact e _ (lr.subset o')

end Ridge
end
end Aperture101.Motion
