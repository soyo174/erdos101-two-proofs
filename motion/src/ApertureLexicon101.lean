import ApertureMinima101
/- The countable per-label meter dictionary, closed under field operations and all isolated real roots. -/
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

def two (φ:K→K→K) (f g:Meter V K) : Meter V K := fun n i=>φ (f n i) (g n i)

def bump (f:Meter V K) : Meter V K := fun n i=>(f n i)⁻¹

def sampleList (L:List (Meter V K)) (n:Nat) (i:V) := L.map (fun f=>f n i)

def rootMeter (cp:Supremum K) (f g:Meter V K) (L:List (Meter V K)) : Meter V K :=
  fun n i=>seek cp n (sampleList L n i) (f n i) (g n i)

def products (L:List (Meter V K)) :=
  L.flatMap fun f=>L.flatMap fun g=>[two (·-·) f g,two (·*·) f g]

def solutions (cp:Supremum K) (L:List (Meter V K)) (m:Nat) :=
  L.flatMap fun f=>L.flatMap fun g=>(tuples L m).map (rootMeter cp f g)

def library (cp:Supremum K) (seed:Nat→List (Meter V K)) : Nat→List (Meter V K)
  | 0=>[fun _ _=>0,fun _ _=>1]
  | m+1=>let L:=library cp seed m
         L++(seed m)++(L.map bump)++products L++solutions cp L m

theorem library_grows (cp:Supremum K) (seed:Nat→List (Meter V K)) :
    Growing (library cp seed) := by
  intro i j d
  induction d with
  | refl=>exact List.Subset.refl _
  | step _ ih=>
    intro f h
    rw [library]
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (ih h))))

theorem library_seed (cp:Supremum K) (m:Nat) (h:f∈seed m) :
    f∈library cp seed (m+1) := by
  rw [library]
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inr h)))

theorem library_pairs (u:f∈library cp seed m) (v:g∈library cp seed m) :
    two (·-·) f g∈library cp seed (m+1) ∧
    two (·*·) f g∈library cp seed (m+1) := by
  rw [library]
  simp only [List.mem_append]
  constructor
  · exact .inl (.inr (List.mem_flatMap.mpr ⟨_,u,List.mem_flatMap.mpr ⟨_,v,by simp⟩⟩))
  exact .inl (.inr (List.mem_flatMap.mpr ⟨_,u,List.mem_flatMap.mpr ⟨_,v,by simp⟩⟩))

theorem library_inv (u:f∈library cp seed m) :
    bump f∈library cp seed (m+1) := by
  rw [library]
  simp only [List.mem_append]
  exact .inl (.inl (.inr (List.mem_map_of_mem u)))

theorem library_root (u:f∈library cp seed m) (v:g∈library cp seed m)
    (p:M⊆library cp seed m) (k:M.length≤m) :
    rootMeter cp f g M∈library cp seed (m+1) := by
  rw [library]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,u,List.mem_flatMap.mpr
    ⟨_,v,List.mem_map_of_mem (all_tuples p k)⟩⟩)

def knows (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (z:Nat→Quad V)
    (q:Role) := seen A (library cp seed) z q

theorem known_base (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra)
    (z:Nat→Quad V) (q:Role) : Base (knows cp seed A z q) := by
  refine ⟨⟨0,(fun _ _=>0),by simp [library],Follows.fixed A 0⟩,
    ⟨0,(fun _ _=>1),by simp [library],Follows.fixed A 1⟩,?_,?_,?_⟩
  · rintro x y ⟨i,f,a,c⟩ ⟨j,g,b,d⟩
    have v := library_grows cp seed
    exact ⟨i+j+1,_,(library_pairs (v i (i+j) (by omega) a) (v j _ (by omega) b)).1,c.sub d⟩
  · rintro x y ⟨i,f,a,c⟩ ⟨j,g,b,d⟩
    have v := library_grows cp seed
    exact ⟨i+j+1,_,(library_pairs (v i (i+j) (by omega) a) (v j _ (by omega) b)).2,c.prod d⟩
  rintro x ⟨i,f,g,h⟩ ne
  exact ⟨i+1,_,library_inv g,h.inv ne⟩


theorem pack_meters (a:∀i∈l, knows cp seed A z q i) :
    ∃(m:Nat) (M:List (Meter V K)), M⊆library cp seed m ∧
      Coefficients A (fun n=>sampleList M n (name q (z n))) l := by
  induction l with
  | nil => exact ⟨0,[],List.nil_subset _,Coefficients.empty A⟩
  | cons x l ih =>
    obtain ⟨j,f,v,t⟩ := a _ (List.mem_cons_self ..)
    obtain ⟨i,M,b,u⟩ := ih (fun _ h=>a _ (List.mem_cons_of_mem _ h))
    refine ⟨i+j,f::M,?_,u.cons t⟩
    intro g h
    rcases List.mem_cons.mp h with rfl|d
    · exact library_grows cp seed j _ (by omega) v
    exact library_grows cp seed i _ (by omega) (b d)

theorem known_algebraic (d:Dep (knows cp seed A z q) x) : knows cp seed A z q x := by
  obtain ⟨l,u,v,b,⟨i,f,o,g⟩,⟨j,t,p,h⟩,a,c,e,s⟩ :=
    isolated cp (known_base cp seed A z q) d
  obtain ⟨n,M,w,k⟩ := pack_meters b
  let m := i+j+n+M.length
  have b:=library_grows cp seed
  exact ⟨m+1,rootMeter cp f t M,library_root (b i _ (by unfold m;omega) o)
    (b j _ (by unfold m;omega) p) (List.Subset.trans w (b n _ (by unfold m;omega)))
    (by unfold m;omega),search_limit cp k g h a c e s⟩

theorem known_below (d:Below S (knows cp seed A z q)) (x:K) (h:Dep S x) :
    knows cp seed A z q x := by
  obtain ⟨m,w⟩ := h
  exact known_algebraic ⟨m,d.jump w⟩

theorem known_seed (v:f∈seed m) (u:Follows A (testedAt f z q) x) :
    knows cp seed A z q x := ⟨m+1,f,library_seed cp m v,u⟩

end
end Aperture101.Meridian
