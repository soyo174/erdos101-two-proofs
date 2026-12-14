import MeadowCells101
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


inductive Fence (xs:List (E→K)) : Nat→List (E→K)→Prop
| zero: Fence xs 0 []
| join {f:E→K} {l:List (E→K)} {n m:Nat}:Crop xs n f→Fence xs m l→Fence xs (n+m) (f::l)
| more {n m:Nat} {l:List (E→K)}:Fence xs n l→n≤m→Fence xs m l

def Opened (l:List (E→K)) (p:E):Prop:=∀f∈l,f p≠0
variable {l h₀:List (E→K)} {y:E}

theorem Fence.mount (a:Fence xs n l) (c:Fence xs m h₀):Fence xs (n+m) (l++h₀):=by
  induction a with
  | zero=>simpa using c
  | join h _ ih=>rw [Nat.add_assoc];exact .join h ih
  | more _ p ih=>exact ih.more (Nat.add_le_add_right p _)

theorem Fence.combine (a:Fence xs n l):
    ∃H,Crop xs n H ∧ ∀p,H p≠0 ↔ Opened l p:=by
  induction a with
  | zero=>exact ⟨_,.lit 1,fun p=>by unfold Opened;grind⟩
  | @join f l _ _ p _ ih=>
    obtain ⟨H,h,k⟩:=ih
    refine ⟨_,p.prod h,?_⟩
    intro z
    have :=k z
    unfold Opened at *
    rw [List.forall_mem_cons];grind
  | more _ p ih=>
    obtain ⟨H,h,k⟩:=ih;exact ⟨_,h.more p,k⟩

theorem Fence.each (a:Fence xs n l) : ∀f∈l,∃m,Crop xs m f ∧ m≤n:=by
  induction a with
  | zero=>simp
  | join p _ ih=>
    intro f k
    rcases List.mem_cons.mp k with rfl|q
    · exact ⟨_,p,by omega⟩
    obtain ⟨_,v,w⟩:=ih _ q
    exact ⟨_,v,by omega⟩
  | more _ p ih=>
    intro f k
    obtain ⟨_,v,w⟩:=ih _ k
    exact ⟨_,v,by omega⟩

theorem Fence.uniform {f:I→E→K} {s:List I}
    (p:∀i∈s,Crop xs n (f i)):Fence xs (s.length*n) (s.map f):=by
  induction s with
  | nil=>simp;exact .zero
  | cons i l ih=>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact .join (p i (by simp)) (ih (fun j q=>p j (by simp [q])))


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {C:Plate I J K b d} {p:Tile I J K} {Z:Tile I J K→K} {X:Nat→Tile I J K}


def Same (l:List (E→K)) (p q:E):Prop:=∀f∈l,0<f p*f q

def sector (l:List (E→K)) (p:E):=l.map (fun f q=>f q*f p)

theorem square_pos (p:a≠0):0<a*a:=by
  by_cases q:0<a
  · exact OrderedRing.mul_pos q q
  have w:=OrderedRing.mul_pos (show 0< -a by grind) (show 0< -a by grind)
  grind

theorem meet (h:0<a*c):Bend.Sign a c:=by
  have nz:a*c≠0:=by grind
  unfold Bend.Sign
  by_cases q:0<a
  · by_cases r:0<c
    · grind
    by_cases e:c=0
    · grind
    have :=OrderedRing.mul_pos q (show 0< -c by grind)
    grind
  by_cases f:a=0
  · grind
  by_cases r:0<c
  · have :=OrderedRing.mul_pos (show 0< -a by grind) r;grind
  by_cases e:c=0 <;> grind

theorem Same.step {l:List (E→K)} {p q z:E} (h:Same l p z) (u:Same l q z):Same l p q:=by
  intro f m
  have hp:=meet (h _ m)
  have hq:=meet (u _ m)
  unfold Bend.Sign at *
  by_cases pn:0<f z
  · exact OrderedRing.mul_pos (by grind) (by grind)
  have :=OrderedRing.mul_pos (show 0< -f p by grind) (show 0< -f q by grind)
  grind

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Same.switch {l:List (E→K)} {p q:E} (h:Same l p q):Same l q p:=by
  intro f e
  rw [CommSemiring.mul_comm];exact h f e

theorem Opened.same (h:Opened l y):Same l y y:=fun f m=>square_pos (h f m)

end
end Array101.Meadow
#print axioms Array101.Meadow.Same.step