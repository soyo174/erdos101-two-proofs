import SailTower101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

def trace (t:List E) (a:E→V) (x y:V→K) (w:E→K×K) :=
  ∀e∈t,Rail.passes (w e) (sky x y (a e))

def split (t:List E) (a b:E→V) (x:V→K) :=
  ∀e∈t,x (a e)≠x (b e)

structure Plot (t:List E) (a b c j:E→V) (x y:V→K) (w:E→K×K) : Prop where
  one : trace t a x y w
  two : trace t b x y w
  three : trace t c x y w
  four : trace t j x y w
  ab : split t a b x
  ac : split t a c x
  bc : split t b c x
  cj : split t c j x

theorem Plot.cut (z:Plot t a b c j x y w) (i:l.Sublist t) : Plot l a b c j x y w :=
  ⟨fun _ h=>z.one _ (i.subset h),fun _ h=>z.two _ (i.subset h),
   fun _ h=>z.three _ (i.subset h),fun _ h=>z.four _ (i.subset h),
   fun _ h=>z.ab _ (i.subset h),fun _ h=>z.ac _ (i.subset h),
   fun _ h=>z.bc _ (i.subset h),fun _ h=>z.cj _ (i.subset h)⟩

theorem equal_point (A:trace t a x y w) (B:trace t b x y w) (apart:split t a b x)
    (i:e∈t) (g:f∈t)
    (h:sky x y (a e)=sky x y (a f)) (k:sky x y (b e)=sky x y (b f)) : w e=w f := by
  have p := A _ i
  have q := A _ g
  have r := B _ i
  have s := B _ g
  rw [←h] at q
  rw [←k] at s
  unfold Rail.passes Rail.ht sky at p q r s
  have z : ((w e).1-(w f).1)*(x (a e)-x (b e))=0 := by grind
  have n := apart _ i
  have d : (w e).1=(w f).1 := by grind
  rw [d] at p
  exact Prod.ext d (by grind)

theorem visible (A:trace t a x y w) (i:e∈t) (g:f∈t)
    (h:w e=w f) (k:x (a e)=x (a f)) : sky x y (a e)=sky x y (a f) := by
  have p := A _ i
  have q := A _ g
  unfold Rail.passes Rail.ht sky at *
  rw [k,h] at p
  exact Prod.ext k (by grind)

theorem Plot.full (z:Plot t a b c j x y w) (i:Latin t a b c x) :
    Latin t a b c (sky x y) := by
  constructor
  · intro e h f g p q
    exact visible z.three h g (equal_point z.one z.two z.ab h g p q)
      (i.ab _ h _ g (congrArg Prod.fst p) (congrArg Prod.fst q))
  · intro e h f g p q
    exact visible z.two h g (equal_point z.one z.three z.ac h g p q)
      (i.ac _ h _ g (congrArg Prod.fst p) (congrArg Prod.fst q))
  intro e h f g p q
  exact visible z.one h g (equal_point z.two z.three z.bc h g p q)
    (i.bc _ h _ g (congrArg Prod.fst p) (congrArg Prod.fst q))

def lines (t:List E) (a b:E→V) (x y:V→K) :=
  Abel.tidy (cols t a (sky x y) ++ cols t b (sky x y))

omit [Field K] in
theorem Tower.bound (z:Tower s t a b c x y d m h) :
    (lines t a b x y).length * h ≤ 2*d*s.length := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Abel.shorter _)) ?_
  rw [List.length_append,Nat.add_mul,Nat.mul_assoc]
  have := z.heights.one.thin
  have := z.heights.two.thin
  omega

omit [Field K] in
theorem size_by_colour {F:List H} {v:V→H}
    (known:Band.known s t a) (level:Level s t a v d h)
    (cover:∀e∈t,v (a e)∈F) : (bank t a).length≤F.length*h := by
  refine Nat.le_trans (OrderCut.complete (bank t a) (z:=v) (s:=F) ?_) ?_
  · intro i hi
    obtain ⟨e,he,rfl⟩ := bank_in.mp hi
    exact cover _ he
  apply total_le
  intro u _
  by_cases z : block (bank t a) v u=[]
  · rw [z];simp
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ z
  obtain ⟨q,ui⟩ := select_in hi
  obtain ⟨e,he,rfl⟩ := bank_in.mp q
  refine Nat.le_trans ?_ (level.high e he)
  unfold fiber
  rw [ui]
  refine ((OrderCut.nodup t a).sublist sub).length_le_of_subset ?_
  intro x hx
  obtain ⟨k,z⟩ := select_in hx
  obtain ⟨e,m,rfl⟩ := bank_in.mp k
  exact picked.mpr ⟨known _ m,z⟩

omit [Field K] in
theorem Tower.floor (z:Tower s t a b c x y d m h) :
    s.length ≤ (lines t a b x y).length * (d*h) := by
  have f : (bank t a).length ≤ (lines t a b x y).length * h :=
    size_by_colour z.frame.ka z.heights.one (fun _ z =>
      Abel.mem_tidy.mpr (List.mem_append_left _ (owns z (fun e => sky x y (a e)))))
  apply Nat.le_of_mul_le_mul_right _ z.np
  rw [←Nat.pow_two]
  have r := Nat.le_trans z.den (Nat.mul_le_mul_left _
    (Nat.le_trans (capacity z.frame.nd z.frame.ab) (Nat.mul_le_mul f (bank_small z.frame.kb))))
  exact Nat.le_trans r (Nat.le_of_eq (by grind))

end
end Array101.Sail
#print axioms Array101.Sail.Plot.full
#print axioms Array101.Sail.Tower.floor