import ApertureZenith101
/- Greedy thinning on two coordinates, using a separate ultrafilter diagonal at each selected row. -/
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


abbrev Scan (V:Type):=Nat→Nat→V→V→Prop
abbrev RayID (V:Type):=Nat→V

def parallelHit (A:Ultra) (H:Scan V) (i j:RayID V) :=
  ∀m,A.p (fun n=>∃k,m≤k ∧ H n k (i n) (j n))

def selection (A:Ultra) (H:Scan V) (s:Nat→List V) (m:Nat→Nat)
    (T:List (RayID V)) (L:Nat→V→List V) :=
  A.p (fun n=>∀i:V,(L n i).length≤m n) ∧
  ∀i j, A.p (fun n=>j n∈s n)→parallelHit A H i j→
    A.p (fun n=>j n∈L n (i n)) ∨ ∃u∈T,parallelHit A H u j

theorem screen (base:V) (A:Ultra) (H:Scan V) (s:Nat→List V) (m:Nat→Nat) (p:Nat)
    (small:A.p (fun n=>(s n).length≤p*(m n+1))) :
    ∃ T L,T.length≤p ∧ selection A H s m T L := by
  induction p generalizing s with
  | zero=>
    refine ⟨[],fun _ _=>[],by simp,A.all (fun _ _=>Nat.zero_le _),?_⟩
    intro i j b _
    obtain ⟨n,a,d⟩:=Ultra.exists_at (A.both small b)
    have:=List.length_pos_of_mem d
    rw [Nat.zero_mul] at a
    omega
  | succ p ih=>
    let U (n r:Nat) (i:V):=part (s n) (fun j=>∃k,r≤k ∧ H n k i j)
    by_cases done:∃r,A.p (fun n=>∀i,(U n r i).length≤m n)
    · obtain ⟨r,u⟩:=done
      refine ⟨[],fun n=>U n r,by simp,u,?_⟩
      intro i j b d
      exact .inl (A.more (A.both b (d r)) (fun _ t=>mem.mpr t))
    let C (n r:Nat) (x:V×Nat) := r≤x.2 ∧ m n<(U n x.2 x.1).length
    have thick:∀r,A.p (fun n=>∃x,C n r x) := by
      intro r
      apply (A.side _).resolve_right
      intro f
      refine done ⟨r,A.more f ?_⟩
      intro n h i
      apply Nat.le_of_not_gt
      exact fun j=>h ⟨(i,r),Nat.le_refl _,j⟩
    obtain ⟨x,b⟩:=diagonal (base,0) C thick
    let B (n:Nat) (j:V):=∃k,(x n).2≤k ∧ H n k (x n).1 j
    let s' (n:Nat):=part (s n) (fun j=>¬B n j)
    have a:A.p (fun n=>(s' n).length≤p*(m n+1)):= by
      apply A.more (A.both small (b 0))
      rintro n ⟨h,r,_,_,v⟩
      change m n<(part (s n) (B n)).length at v
      have e:=Net.balance (s n) (B n)
      rw [Nat.succ_mul] at h
      unfold s'
      omega
    obtain ⟨T,L,hT,bnd,h⟩:=ih s' a
    refine ⟨(fun n=>(x n).1)::T,L,by simp;omega,bnd,?_⟩
    intro i j c hit
    rcases A.side (fun n=>B n (j n)) with yes|no
    · right
      refine ⟨_,List.mem_cons_self ..,?_⟩
      intro r
      apply A.more (A.both yes (b r))
      rintro n ⟨⟨k,t,l⟩,o,g,z,_⟩
      exact ⟨k,Nat.le_trans (Nat.le_trans g z) t,l⟩
    rcases h i j (A.more (A.both c no) (fun _ t=>mem.mpr t)) hit with r|⟨v,u,y⟩
    · exact .inl r
    exact .inr ⟨_,List.mem_cons_of_mem _ u,y⟩

variable {H:Scan V} {s₀:Nat→List V}

def RowGuard (A:Ultra) (H:Scan V) (s:Nat→List V) (k:Nat)
    (T:List (RayID V)) (L:Nat→V→List V) :=
  A.p (fun n=>∀i:V,k*(L n i).length≤(s n).length) ∧
  ∀i j, A.p (fun n=>j n∈s n)→parallelHit A H i j→
    A.p (fun n=>j n∈L n (i n)) ∨ ∃u∈T,parallelHit A H u j

theorem has_guard (base:V) (A:Ultra) (H:Scan V) (s:Nat→List V) (k:Nat) :
    ∃T L, RowGuard A H s k T L := by
  by_cases h:0<k
  · obtain ⟨T,L,_,b,c⟩:=screen base A H s (fun n=>(s n).length/k) k
      (A.all (fun n=>Nat.le_of_lt (Nat.lt_mul_div_succ _ h)))
    refine ⟨_,_,A.more b ?_,c⟩
    intro n r i
    refine Nat.le_trans (Nat.mul_le_mul_left _ (r i)) ?_
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have d:k=0:=by omega
  refine ⟨[],fun n _=>s n,A.all (by simp [d]),fun _ _ h _=>.inl h⟩

def watch (base:V) (A:Ultra) (H:Scan V) (s:Nat→List V) (k:Nat) :=
  Classical.choose (has_guard base A H s k)

def sightings (base:V) (A:Ultra) (H:Scan V) (s:Nat→List V) (v:RayID V) :=
  ∃k,∃u∈watch base A H s k,parallelHit A H u v

theorem unseen (base:V) (A:Ultra) (H:Scan V) (s:Nat→List V) (k:Nat) :
    ∃L:Nat→V→List V,A.p (fun n=>∀i:V,k*(L n i).length≤(s n).length) ∧
      ∀i j,A.p (fun n=>j n∈s n)→parallelHit A H i j→¬sightings base A H s j→
        A.p (fun n=>j n∈L n (i n)) := by
  obtain ⟨L,h⟩:=Classical.choose_spec (has_guard base A H s k)
  exact ⟨L,h.1,fun i j e t n=>(h.2 i j e t).resolve_right (fun y=>n ⟨k,y⟩)⟩

end
end Aperture101.Meridian
