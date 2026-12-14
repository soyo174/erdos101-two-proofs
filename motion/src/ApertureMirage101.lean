import ApertureSumset101
/- Uniformity over compactly varying parameters whose limiting polynomials are nonzero. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

open Array101.Wave (Strong Lift Normed force full slice strong)
open Net (rad)
variable {c₁ d₁:Quad V→K} {z₁:V→K} {L:K}


open Array101.Wave (Safe slide pick_small)
open Day (local_pair cost OrderedFieldView)
open Net (Shines)
variable {ι:Type} {ℓ:List ι} {U':List V} {σ τ:Quad V→ι→K} {Y':V→ι→K}

variable {F':ViewTest ι K} {p q:ι→K} {fn:(ι→K)→K} {grd:(ι→K)→(ι→K)→K}
    {Q:Nat} {o:Role} {β:ι→K} {a₁ b₁:Nat→ι→K} {u₁:Nat→K}

open Array101.Harp (Frame Linear toll toll_pos)
open Array101.Abel (charge selected)
open Net (rad_box)
open Burst (mag_mul mag_nonneg)
variable {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K} {j':Role}
  {q₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K} {G₀:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ:Type} {f₂:(ι→K)→(κ→K)→K} {P₂:Nat→ι→K} {Q₂:Nat→κ→K}
  {a₂:ι→K} {b₂:κ→K} {p₀:Fin (m+1)→K} {f₁:(ι→K)→(Fin (m+1)→K)→K}
  {Φ:(ι→K)→Prop} {o₀:Role} {x₀ y₀:K}

def SequenceNear (P:Nat→ι→K) (a:ι→K):=∀i,Follows free (fun n=>P n i) (a i)

def Coupled (f:(ι→K)→(κ→K)→K):=
  ∀{P:Nat→ι→K}{Q:Nat→κ→K}{a:ι→K}{b:κ→K},SequenceNear P a→SequenceNear Q b→
    Follows free (fun n=>f (P n) (Q n)) (f a b)

theorem follows_pack (cp:Supremum K) (g:∀n i,Box L (P₂ n i)):
    ∃a,SequenceNear P₂ a:=by
  let h i:=Germ.bounded (x:=fun n=>P₂ n i) cp (free.all (fun n=>g n i))
  exact ⟨fun i=>(h i).choose,fun i=>(h i).choose_spec⟩

theorem SequenceNear.still (v:ι→K):SequenceNear (fun _=>v) v:=fun i=>Follows.fixed free (v i)

theorem Coupled.freeze (cp:Supremum K) (g:Coupled f₂) (a:SequenceNear P₂ a₂)
    (lp:0≤L) (p:0<ε):
    free.p (fun n=>∀v:κ→K,(∀i,Box L (v i))→
      Box (tiny K n) (f₂ (P₂ n) v)→Box ε (f₂ a₂ v)):=by
  let U (n:Nat) (v:κ→K):=(∀i,Box L (v i)) ∧
    Box (tiny K n) (f₂ (P₂ n) v) ∧ ¬Box ε (f₂ a₂ v)
  have avail (n:Nat):∃v:κ→K,(∀i,Box L (v i)) ∧ ((∃w,U n w)→U n v):=by
    by_cases h:∃v,U n v
    · obtain ⟨v,h⟩:=h
      exact ⟨_,h.1,fun _=>h⟩
    exact ⟨fun _=>0,fun _=>by unfold Box;grind,fun w=>(h w).elim⟩
  let v n:=(avail n).choose
  obtain ⟨b,f⟩:=follows_pack (P₂:=v) cp (fun n=>(avail n).choose_spec.1)
  have h:=g a f
  have k:=g (.still a₂) f
  obtain ⟨d,dp,u⟩:=scale_down (w:=(3:K)) (by grind) p
  apply free.more (free.both (h d dp) (free.both (k d dp) (tiny_follows cp d dp)))
  intro n m w e b
  apply Classical.byContradiction
  intro t
  have z:U n (v n):=(avail n).choose_spec.2 ⟨w,e,b,t⟩
  unfold U Box at *
  grind

theorem uniform_faint (cp:Supremum K) (rp:0≤R) (g:Coupled f₁) (dp:0<D)
    (h:∀P:Nat→ι→K,(∀n,Φ (P n))→∃a:ι→K,SequenceNear P a ∧ Faint V R J (f₁ a)):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      ∀u:ι→K,Φ u→D*count s (fun p=>Box ε (f₁ u (Y p)))<s.length:=by
  apply Classical.byContradiction
  intro no
  let bad (n:Nat) (u:ι→K):=
    Φ u ∧ ∃(s:List V) (t:List (Quad V)) (x y:V→K) (W:Quad V→K×K) (Y:V→Fin (m+1)→K),
      n+1≤s.length ∧ Raw s t x y W R ∧ Strong s t J ∧ Frame s t x Y J R ∧
        s.length≤D*count s (fun p=>Box (tiny K n) (f₁ u (Y p)))
  have each (n:Nat):∃u,bad n u:=by
    apply Classical.byContradiction
    intro empty
    apply no
    refine ⟨n+1,by omega,_,tiny_pos K n,?_⟩
    intro s t x y W Y a b c d u p
    exact Nat.lt_of_not_ge fun j=>empty ⟨_,p,s,t,x,y,W,Y,a,b,c,d,j⟩
  let P n:=(each n).choose
  obtain ⟨a,g',l⟩:=h P (fun n=>(each n).choose_spec.1)
  obtain ⟨N,_,ε,p,e⟩:=l D dp
  obtain ⟨n,w,k⟩:=Ultra.exists_at (free.both (free.tails (P:=fun n=>N≤n) ⟨N,fun _ t=>t⟩)
    (g.freeze cp g' (show 0≤R+1 by grind) p))
  obtain ⟨s,t,x,y,W,Y,b,r,f,o,v⟩:=(each n).choose_spec.2
  refine Nat.not_lt_of_ge (Nat.le_trans v (Nat.mul_le_mul_left _ ?_))
    (e (by omega) r f o)
  apply count_mono
  exact fun p h=>k (Y p) (fun i=>room r o rp i p h)

end
end Aperture101.Motion
