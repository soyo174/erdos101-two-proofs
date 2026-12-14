import ApertureBeaconKernel101
/- One finite arithmetic closure for each elimination round; alphabet uniform over all fields of labels. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}


theorem closed (h:Unramified K):Base (Algebraic K):=by
  have g:Algebraic K=Know (Ground K):=by
    funext u
    exact propext ⟨Know.of_dep h (Gen.base _ _),Know.dep h (Gen.base _ _)⟩
  rw [g]
  exact Know.base _

def blend (l:List K):List K:=l ++ l.flatMap (fun x=>l.flatMap fun y=>[x-y,x*y,x⁻¹])

theorem first (l:List K):l⊆blend l:=fun _ h=>List.mem_append_left _ h

theorem place {x y:K} (h:x∈l) (k:y∈l) (a:z=x-y∨z=x*y∨z=x⁻¹):z∈blend l:=by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨x,h,List.mem_flatMap.mpr ⟨y,k,?_⟩⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact a

theorem clean (h:Base S) (k:∀x∈l,S x):∀x∈blend l,S x:=by
  intro x m
  rcases List.mem_append.mp m with q|q
  · exact k _ q
  obtain ⟨a,u,z⟩:=List.mem_flatMap.mp q
  obtain ⟨b,v,w⟩:=List.mem_flatMap.mp z
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl
  · exact h.sub (k _ u) (k _ v)
  · exact h.mul (k _ u) (k _ v)
  · by_cases j:a=0
    · rw [j,Field.inv_zero];exact h.zero
    exact h.inv (k _ u) j

def band (l:List K):Nat→List K
  | 0=>l
  | n+1=>blend (band l n)

theorem band_wide (l:List K) (n:Nat): l⊆band l n:=by
  induction n with
  | zero=>intro x h;exact h
  | succ n ih=>intro x h;exact first _ (ih h)

theorem band_under (h:x∈band l n):x∈band l (n+1):=first _ h

theorem band_mixed (h:x∈band l n) (g:y∈band l n):x*y∈band l (n+1):=
  place h g (.inr (.inl rfl))

theorem band_diff (h:x∈band l n) (g:y∈band l n):x-y∈band l (n+1):=
  place h g (.inl rfl)

theorem band_inv (h:x∈band l n):x⁻¹∈band l (n+1):=place h h (.inr (.inr rfl))

theorem band_clean (s:Base S) (k:∀x∈l,S x) (n:Nat):∀x∈band l n,S x:=by
  induction n with
  | zero=>exact k
  | succ n ih=>exact clean s ih

def bill (l:List K):Nat→List K
  | 0=>l
  | n+1=>bill (band l 7) n

theorem bill_cover (l:List K) (n:Nat):l⊆bill l n:=by
  induction n generalizing l with
  | zero=>intro x h;exact h
  | succ n ih=>intro x h;exact ih _ (band_wide l 7 h)

theorem bill_clean (s:Base S) (k:∀x∈l,S x) (n:Nat):∀x∈bill l n,S x:=by
  induction n generalizing l with
  | zero=>exact k
  | succ n ih=>exact ih (band_clean s k 7)

def cut (p q r:V) (a b:K) (f:V→K):K:=f p-a*f q-b*f r

theorem cut_mem (h:∀p∈s,f p∈l) (i:p∈s) (j:q∈s) (o:r₀∈s) (a:a₀∈l) (b:b₀∈l):
    cut p q r₀ a₀ b₀ f∈band l 3:=by
  have u:∀p∈s,f p∈band l 0:=h
  have y:a₀∈band l 0:=a
  have z:b₀∈band l 0:=b
  exact band_diff (band_diff (band_under (u p i)) (band_mixed y (u q j)))
    (band_under (band_mixed z (u r₀ o)))

theorem erase_mem (h:x∈l) (k:y∈l) (p:z∈band l 3) (q:w∈band l 3):
    x-z*w⁻¹*y∈band l 7:=
  band_diff (band_wide l 6 h) (band_mixed (band_mixed (band_under p) (band_inv q))
    (band_wide l 5 k))

end Beacon
end
end Aperture101.Motion
