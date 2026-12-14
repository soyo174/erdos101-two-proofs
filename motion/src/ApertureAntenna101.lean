import ApertureBroadcast101
/- Feedback of quantiles into their own countable algebraic dictionary. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

open Trace Drift
variable {S:K→Prop} {x y c d:K} {l:List K} {m:Nat} {X Y:Nat→K}

variable {q:Role} {cp:Supremum K} {seed:Nat→List (Meter V K)}
    {f g h:Meter V K} {M:List (Meter V K)}

variable {t b c₁ c₂ c₃ κ α β γ:K} {v:Role→K}
variable {L:Nat→List K}

variable {l':Role} {z':Nat→Quad V}

def reruns (R:Nat→Sheet V K B D) (U:List (Meter V K)) (m:Nat) :=
  U.flatMap fun g=> (List.range (m+1)).flatMap fun k=>(List.range k).map (casts R g k)

def pad (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) (m:Nat) (U:List (Meter V K)) :=
  (fun n=> (R n).x)::(L m).map (fun c _ _=>c)++(seed m++reruns R U m)

def channel (cp:Supremum K) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) : Nat→List (Meter V K)
  | 0=>[fun _ _=>0,fun _ _=>1]
  | m+1=>let U:=channel cp R L seed m
         U++pad R L seed m U++(U.map bump)++products U++solutions cp U m

def feedback (cp:Supremum K) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) (m:Nat) :=
  seed m++reruns R (channel cp R L seed m) m

def full (cp:Supremum K) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) := extend R L (feedback cp R L seed)

theorem channels (cp:Supremum K) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) (m:Nat) :
    library cp (full cp R L seed) m = channel cp R L seed m := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [library,channel,ih]
    rfl

theorem spanned (cp:Supremum K) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) : CompleteDeck cp R (full cp R L seed) := by
  intro m g t k i l
  have w:=library_grows cp (full cp R L seed) m (m+k) (by omega) t
  rw [channels] at w
  refine ⟨m+k,List.mem_append_right _ (List.mem_append_right _ ?_)⟩
  exact List.mem_flatMap.mpr ⟨g,w,List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr (by omega),List.mem_map_of_mem (List.mem_range.mpr l)⟩⟩

theorem full_under (cp:Supremum K) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) (m:Nat) : seed m ⊆ full cp R L seed m :=
  fun _ r=>List.mem_append_right _ (List.mem_append_left _ r)

theorem full_ground (cp:Supremum K) (R:Nat→Sheet V K B D) (g:Listed S L)
    (seed:Nat→List (Meter V K)) (A:Ultra) : Below S (permanent cp (full cp R L seed) A) :=
  fun _ s z q=>known_ground cp g R (feedback cp R L seed) A z q s

def readOrZero (A:Ultra) (z:Nat→Quad V) (f:Meter V K) : K :=
  if h:∃x:K,Follows A (testedAt f z .A) x then Classical.choose h else 0

theorem list_permanent (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra)
    (z:Nat→Quad V) :
    Listed (permanent cp seed A) (fun m=>(library cp seed m).map (readOrZero A z)) := by
  intro x h
  obtain ⟨m,f,p,w⟩:=h z .A
  refine ⟨m,List.mem_map.mpr ⟨f,p,?_⟩⟩
  have b:∃x:K,Follows A (testedAt f z .A) x:=⟨x,w⟩
  rw [readOrZero,dif_pos b]
  exact same_limit (Classical.choose_spec b) w rfl
end
end Aperture101.Meridian
