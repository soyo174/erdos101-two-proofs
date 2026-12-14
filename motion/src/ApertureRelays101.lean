import ApertureLinearBill101
/- A countable simultaneous feedback of all empirical screens. Constructed before choosing a physical root. -/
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

open Array101.Abel.Palette


def scanning (U:List (Meter V K)) (j:Nat) : List (Scan V) :=
  (tuples (listedPairs U) j).flatMap fun b=>U.flatMap fun g=>
    (List.range (j+1)).map (linearScan b g)

variable {T₀:List (Billet V K)} {H:Scan V} {base:V} {k₀ h₀:Nat} {α₁:RayID V}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem in_scan (b:T₀⊆listedPairs M) (u:T₀.length≤k) (w:g∈M) (p:m≤k) :
    linearScan T₀ g m∈scanning M k :=
  List.mem_flatMap.mpr ⟨_,all_tuples b u,List.mem_flatMap.mpr
    ⟨_,w,List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le p))⟩⟩

def wired (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (U:List (Meter V K)) (j:Nat) :=
  (scanning U j).flatMap fun H=> (List.range (j+1)).flatMap fun k=>
    (watch base A H (panel R) k).flatMap fun u=>U.map (echoMeter u)

def higher (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) : Nat→List (Meter V K)
  | 0=>[fun _ _=>0,fun _ _=>1]
  | m+1=>let U:=higher cp base A R L seed m
         U++pad R L (fun j=>seed j++wired base A R U j) m U++
           (U.map bump)++products U++solutions cp U m

def neutral (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) (m:Nat) :=
  seed m++wired base A R (higher cp base A R L seed m) m

def network (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) :=
  full cp R L (neutral cp base A R L seed)

theorem elevated (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) (m:Nat) :
    library cp (network cp base A R L seed) m = higher cp base A R L seed m := by
  rw [network,channels]
  induction m with
  | zero=>rfl
  | succ m ih=>rw [channel,higher,ih];rfl

theorem raised (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) (m:Nat) :
    seed m⊆network cp base A R L seed m :=
  fun _ x=>full_under cp R L (neutral cp base A R L seed) m (List.mem_append_left _ x)

def Linked (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D)
    (seed:Nat→List (Meter V K)) :=
  ∀i:Nat,∀b:List (Billet V K),b⊆listedPairs (library cp seed i)→
    ∀g∈library cp seed i,∀m k,∀u∈watch base A (linearScan b g m) (panel R) k,
      ∀p∈b,∃r,echoMeter u p.1∈seed r

theorem has_links (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (L:Nat→List K)
    (seed:Nat→List (Meter V K)) :
    Linked cp base A R (network cp base A R L seed) := by
  intro i b u g t m k v w p hp
  let j:=i+b.length+m+k
  have f: library cp (network cp base A R L seed) i⊆higher cp base A R L seed j := by
    rw [←elevated]
    exact library_grows cp _ i j (by unfold j;omega)
  have e:=in_scan (fun _ h=>pairs_grow f (u h)) (show b.length≤j by unfold j;omega)
    (f t) (show m≤j by unfold j;omega)
  refine ⟨j, full_under cp R L (neutral cp base A R L seed) j (List.mem_append_right _ ?_)⟩
  exact List.mem_flatMap.mpr ⟨_,e,List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr (by unfold j;omega),List.mem_flatMap.mpr
      ⟨_,w,List.mem_map_of_mem (f (pair_iff.mp (u hp)).1)⟩⟩⟩

def blackout (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D)
    (seed:Nat→List (Meter V K)) (j:Nat) (z:Nat→Quad V) :=
  ∃q∈compassList,∃N∈List.range (j+1),∃M∈List.range (j+1),
  ∃H∈scanning (library cp seed j) j,blur base A R q (N+1) M H z

theorem blackout_fence (cp:Supremum K) (base:V) (A:Ultra) (R:Nat→Sheet V K B D)
    (seed:Nat→List (Meter V K)) (j:Nat) (hd:0<D) :
    Fence A R (blackout cp base A R seed j) := by
  unfold blackout
  exact Fence.finite compassList fun q _=>Fence.finite _ fun N _=>
    Fence.finite _ fun M _=>Fence.finite _ fun H _=>
      blur_fence base A R q (Nat.succ_pos N) M H hd

theorem defended (clear:∀j,¬blackout cp base A R seed j z)
    (t:T₀⊆listedPairs (library cp seed k)) (w:g∈library cp seed k) :
    ∀N M,0<N→¬blur base A R q N M (linearScan T₀ g m) z := by
  intro N M hN h
  cases N with
  | zero=>omega
  | succ N=>
    let j:=k+T₀.length+m+N+M
    have f:=library_grows cp seed k j (by unfold j;omega)
    exact clear j ⟨_,in_compassList q,N,List.mem_range.mpr (by unfold j;omega),
      M,List.mem_range.mpr (by unfold j;omega),_,
      in_scan (fun _ h=>pairs_grow f (t h)) (by unfold j;omega) (f w) (by unfold j;omega),h⟩

end
end Aperture101.Meridian
