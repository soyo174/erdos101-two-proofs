import PaletteParade101
import ApertureFoyerSplice101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
open Array101.OrderCut (Raw)
variable {E:List V} {L T U B:List (Quad V)} {H₀ G r k' M : Nat}
    {δ:K} {h : Quad V→K} {c : Quad V→Point} {piles:Point→List (Piece V)}

open Array101.Palette (Book)
open Array101.Palette.Scale (zeta)
open Array101.Wave (Strong)
open Array101.Chime (Echoes)
open Aperture101.Motion.Ridge.Hull (Full)
open Aperture101.Motion.Beacon (quota Batch Dense OpeningOne)
variable {D d : Nat} {S:List V} {F:List (Piece V)}

open CapAD101 (mass_nil mass_cons)
variable {u v W Λ B₀ ρ:Nat} {C:Piece V} {event:Piece V→Prop} {grid:List Point}

variable {I:Type} {l:List I}
    {labels:I→List V} {marks:I→List (Quad V)} {cuts:I→Point→List (Piece V)}
    {take:I→Piece V→Prop} {price:I→Nat}

variable {z₀:I} {target gap fee throttle cost:Nat}

open Array101.Wave (link singlemem)
open Array101.Abel (cntSplit)
open Array101.Hol (count select select_in)
open Aperture101.Meridian (name Role)


variable {π:Motion.Beacon.Sample V K} {F₀:Ridgeway V K} {line:Nat→Ridgeway V K}
open Motion.Foyer (Accurate Spike)
open Motion.Beacon (rename)
open Motion.Ridge.Hull (Chart Size move)
open Array101.Harp (Scalar Key)
open Array101.Chime (hub)

/-- The finite frozen template. Its realization need not be thin, need
not have distinct labels as points, and need not be an actual board. -/
structure Mold (K:Type) where
  s : List Nat
  t : List (Quad Nat)
  X : Nat→K
  Y : Nat→K
  W : Quad Nat→K×K

def Mold.solid (q:Mold K) : Prop :=
  Chart q.s q.t q.X q.Y q.W ∧ Full q.t q.X q.Y q.W

/-- Two alternative rank tests. The second only requests approximation
of a finite Kronecker frame at the pivot entries of the frozen graph. -/
def Reaches (q:Mold K) (f:Ridgeway V K) (a:Piece V) (δ ε:K) : Prop :=
  ∃φ:Nat→V, Accurate q.s φ ∧ a=(q.s.map φ,q.t.map (rename φ)) ∧ a.2⊆f.P ∧
    ∃R d₀:K,∃Y:V→K,∃W:Quad V→K×K,
      Gauge a.1 a.2 f.x f.y f.Z R d₀ Y W ∧
      Size q.s (move q.X q.Y (f.x ∘ φ) (Y ∘ φ)) δ ∧
      ((Key (Scalar f.P f.x) f.S a.1 ∧
        Array101.Chime.depth q.s q.t q.X ≤ Array101.Chime.depth f.S f.P f.x) ∨
       (a.1⊆f.S ∧ Spike (Scalar f.P f.x) ((hub q.s q.t q.X).map φ) ε ∧
        Array101.Chime.depth f.S f.P f.x ≤ Array101.Chime.depth q.s q.t q.X))

variable {q₀:Mold K}

theorem Mold.near (cp:Supremum K) (v:q₀.solid) :
    ∃δ ε:K,0<δ ∧ 0<ε ∧ ∀f:Ridgeway V K,∀a,Reaches q₀ f a δ ε → Accepted f a := by
  obtain ⟨d₁,p₁,u⟩:=Motion.Foyer.visit cp v.1 v.2
  obtain ⟨d₂,ε,p₂,p₃,v⟩:=Motion.Foyer.land cp v.1 v.2
  have small : ∃d:K,0<d ∧ d≤d₁ ∧ d≤d₂ := by
    by_cases a:d₁≤d₂
    · exact ⟨d₁,p₁,by grind,a⟩
    exact ⟨d₂,p₂,by grind,by grind⟩
  obtain ⟨δ,p,l,r⟩:=small
  refine ⟨δ,ε,p,p₃,?_⟩
  rintro f _ ⟨φ,i,rfl,rows,_,_,Y,_,g,b,h⟩
  have lift : ∀e:K,δ≤e → Size q₀.s (move q₀.X q₀.Y (f.x ∘ φ) (Y ∘ φ)) e := by
    intro e u j m
    have z:=b _ m
    unfold Box at *
    grind
  rcases h with ⟨key,bound⟩|⟨sub,sp,bound⟩
  · obtain ⟨full,o⟩:=u i g (lift _ l)
    exact ⟨full,o rows key bound⟩
  obtain ⟨full,o,_⟩:=v i g (lift _ r) sub rows sp bound
  exact ⟨full,o⟩

/-- An arbitrary choice of one accepted-for-comparison child on each
mother in a tail admits a single cluster template at this fixed side.
Only one visit per accuracy is needed. The cluster point, label map,
and the accuracy index can depend on the selection. -/
def Sheltered (line:Nat→Ridgeway V K) : Prop :=
  ∀b:Nat,∀a:Nat→Piece V,(∀j,(line (b+j)).hot (a j)) →
    ∃q:Mold K,q.solid ∧ ∀δ ε:K,0<δ→0<ε→∃j,Reaches q (line (b+j)) (a j) δ ε

theorem Sheltered.hits (cp:Supremum K) (h:Sheltered line) : Hits line := by
  intro b a u
  obtain ⟨q,i,v⟩:=h b a u
  obtain ⟨δ,ε,p,l,c⟩:=Mold.near (V:=V) cp i
  obtain ⟨j,z⟩:=v _ _ p l
  exact ⟨j,c _ _ z⟩

def Sanctuary (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A H D d:Nat,0<A ∧ 0<D ∧ 0<d ∧
    ∀N₀:Nat,∃r:Nat,N₀≤r ∧ 0<r ∧ ∃line:Nat→Ridgeway V K,
      (∀N,Parked π A H D d r N (line N)) ∧ Sheltered line

theorem Sanctuary.parade (cp:Supremum K) (h:Sanctuary π) : Parade π := by
  obtain ⟨A,H,D,d,a,b,c,v⟩:=h
  refine ⟨A,H,D,d,a,b,c,?_⟩
  intro N₀
  obtain ⟨r,j,w,line,q,u⟩:=v N₀
  exact ⟨r,j,w,line,q,u.hits cp⟩

def Grove (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀R:K,∀D:Nat,0≤R→0<D→∀π:Motion.Beacon.Sample V K,Dense R D π→Sanctuary π

theorem opening_of_grove (cp:Supremum K) (v:Grove V K) : OpeningOne V K :=
  opening_of_parade (fun R D a b π p=>(v R D a b π p).parade cp)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Mold.near
#print axioms Aperture101.Burst.Meter.Sheltered.hits
#print axioms Aperture101.Burst.Meter.opening_of_grove
