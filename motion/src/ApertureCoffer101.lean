import ApertureQuiver101
import ApertureOracles101
/- Cofinal lists of individual roots over all coordinates in each fixed role. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Meridian
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {cp:Supremum K} {A:Ultra} {L:Nat→List (K×K)}
    {g:Nat→K} {h:List (Meter (List (K×K)) K)} {G:List (Cloud A K)}

theorem characteristic (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Unramified K := by
  intro j h
  have g:((1:Nat):K)≤(j:K):=Variation.cast_le h
  rw [Semiring.natCast_succ,Semiring.natCast_zero] at g
  have p: (0:K)<1 := OrderedRing.zero_lt_one
  grind

def indices (K:Type) [Field K] (i:Nat) : List (Meter (List (K×K)) K) :=
  [fun _ l=>(readAt (0,0) l i).1,fun _ l=>(readAt (0,0) l i).2]

def cache (cp:Supremum K) (q:Nat) := tuples (library cp (indices K) q) q

def coffer (cp:Supremum K) (q:Nat) (L:List (K×K)) :=
  (cache cp q).flatMap fun U=> choose (root_list (sampleList U q L))

def total {I:Type} (a:List (List I)) := (a.flatMap (fun l=>l)).length

theorem coffer_size (cp:Supremum K) (q:Nat) (L:List (K×K)) :
    (coffer cp q L).length≤total (cache cp q) := by
  unfold coffer total
  induction cache cp q with
  | nil=>exact .refl
  | cons t v ih=>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    have h:=(choose_spec (root_list (sampleList t q L))).1
    exact Nat.add_le_add (by simpa only [sampleList,List.length_map] using h) ih

def records (A:Ultra) (cp:Supremum K) (L:Nat→List (K×K)) (d:Cloud A K) :=
  ∃m,∃f∈library cp (indices K) m,mk A (fun n=>f n (L n))=d

theorem records_base (A:Ultra) (cp:Supremum K) (L:Nat→List (K×K)) :
    Base (records A cp L) := by
  have g:=library_grows cp (indices K)
  refine ⟨⟨0,fun _ _=>0,by simp [library],rfl⟩,
    ⟨0,fun _ _=>1,by simp [library],rfl⟩,?_,?_,?_⟩
  · rintro _ _ ⟨i,f,a,rfl⟩ ⟨j,r,b,rfl⟩
    exact ⟨i+j+1,_,(library_pairs (g i (i+j) (by omega) a) (g j _ (by omega) b)).1,rfl⟩
  · rintro _ _ ⟨i,f,a,rfl⟩ ⟨j,r,b,rfl⟩
    exact ⟨i+j+1,_,(library_pairs (g i (i+j) (by omega) a) (g j _ (by omega) b)).2,rfl⟩
  rintro _ ⟨i,f,a,rfl⟩ _
  exact ⟨i+1,_,library_inv a,rfl⟩

theorem index_low {I:Type} {l:List I} {a:I} (h:a∈l) : no l a < l.length :=
  List.idxOf_lt_length_of_mem h

theorem records_hold (cp:Supremum K) {a b:Nat→K}
    (h:A.p (fun n=>(a n,b n)∈L n ∧ (L n).length≤m)) :
    records A cp L (mk A a) ∧ records A cp L (mk A b) := by
  obtain ⟨i,_,s⟩:=A.some (List.range m) (fun n j=>readAt (0,0) (L n) j=(a n,b n))
    (A.more h (by
      rintro n ⟨p,q⟩
      exact ⟨no (L n) (a n,b n),List.mem_range.mpr (Nat.lt_of_lt_of_le
        (index_low p) q),back _ _ _ p⟩))
  exact ⟨⟨i+1,_,library_seed cp i (List.mem_cons_self ..), (agree_iff _ _ _).mpr
      (A.more s (fun _ h=>congrArg Prod.fst h))⟩,
    ⟨i+1,_,library_seed cp i (List.mem_cons_of_mem _ (List.mem_cons_self ..)), (agree_iff _ _ _).mpr
      (A.more s (fun _ h=>congrArg Prod.snd h))⟩⟩

theorem records_pack (h:∀c∈G,records A cp L c) :
    ∃m,∃F:List (Meter (List (K×K)) K),F⊆library cp (indices K) m ∧
      G=F.map (fun f=>mk A (fun n=>f n (L n))) := by
  induction G with
  | nil=>exact ⟨0,[],List.nil_subset _,rfl⟩
  | cons c G ih=>
    obtain ⟨j,f,a,rfl⟩:=h c (by simp)
    obtain ⟨i,B,v,rfl⟩:=ih (fun _ u=>h _ (List.mem_cons_of_mem _ u))
    refine ⟨j+i,f::B,?_,rfl⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|u
    · exact library_grows _ _ j _ (by omega) a
    exact library_grows _ _ i _ (by omega) (v u)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem monic_cloud (A:Ultra) (g:Nat→K) (L:Nat→List (K×K)) (h:List (Meter (List (K×K)) K)) :
    monic (h.map (fun f=>mk A (fun n=>f n (L n)))) (mk A g)=
      mk A (fun n=>monic (sampleList h n (L n)) (g n)):=by
  induction h with
  | nil=>rfl
  | cons c h ih=>rw [List.map_cons,monic,ih];rfl

theorem no_equation
    (h:A.p (fun n=>g n∉coffer cp n (L n))) :
    ¬Dep (records A cp L) (mk A g) := by
  rintro ⟨m,z⟩
  obtain ⟨M,hM,a⟩:=represent (records_base A cp L) z
  obtain ⟨i,F,u,rfl⟩:=records_pack hM
  rw [monic_cloud,show mk A g^m-mk A g^m=0 by grind] at a
  obtain ⟨j,avoid,r,t⟩:=Ultra.exists_at (A.both h (A.both
    ((agree_iff A (fun n=>monic (sampleList F n (L n)) (g n)) (fun _=>0)).mp a)
    (A.tails (P:=fun n=>i+F.length≤n) ⟨i+F.length,fun _ b=>b⟩)))
  exact avoid (List.mem_flatMap.mpr ⟨F,all_tuples
      (List.Subset.trans u (library_grows _ _ _ _ (by omega))) (by omega),
    (choose_spec (root_list _)).2 _ r⟩)

end
end Aperture101.Motion
