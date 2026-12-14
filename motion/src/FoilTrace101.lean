import FoilPanel101
namespace Array101.Foil
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

variable {p q:V→Pair K} {i j:V} {o:E→K} {S:E→Pair K} {Q:Pair K}

def moves (p q:V→Pair K) (o:E→K) (S:E→Pair K) (e:E) (i:V) :=
  (q i).1=(S e).1+o e*(p i).1 ∧ (q i).2=(S e).2+o e*(p i).2

structure Course (t:List E) (a b c:E→V) (p q:V→Pair K) (o:E→K) (S:E→Pair K) : Prop where
  first : ∀e∈t,moves p q o S e (a e)
  next : ∀e∈t,moves p q o S e (b e)
  last : ∀e∈t,moves p q o S e (c e)
  ab : ∀e∈t,(p (a e)).1≠(p (b e)).1
  ac : ∀e∈t,(p (a e)).1≠(p (c e)).1
  bc : ∀e∈t,(p (b e)).1≠(p (c e)).1

theorem Course.cut (g:Course t a b c p q o S) (z:l.Sublist t) : Course l a b c p q o S:=
  ⟨fun _ h=>g.first _ (z.subset h),fun _ h=>g.next _ (z.subset h),
   fun _ h=>g.last _ (z.subset h),fun _ h=>g.ab _ (z.subset h),
   fun _ h=>g.ac _ (z.subset h),fun _ h=>g.bc _ (z.subset h)⟩

def sec (o:E→K) (S:E→Pair K) (e f:E) (Q:Pair K) :=
  (S f).1-(S e).1=(o e-o f)*Q.1 ∧ (S f).2-(S e).2=(o e-o f)*Q.2

theorem sec_find (neq:o e≠o f) (S:E→Pair K) : ∃Q:Pair K,sec o S e f Q:=by
  have inv:=Field.mul_inv_cancel (by grind : o e-o f≠0)
  refine ⟨(((S f).1-(S e).1)*(o e-o f)⁻¹,((S f).2-(S e).2)*(o e-o f)⁻¹),?_⟩
  unfold sec
  grind

theorem moves.dash (m:moves p q o S e i) (n:moves p q o S e j) :
    alignAt p q i j:= by
  unfold moves at m n
  unfold alignAt cross dif
  grind

theorem sec.at_cross (h:sec o S e f Q) (neq:o e≠o f)
    (m:moves p q o S e i) (n:moves p q o S f j)
    (v:alignAt p q i j):cross (dif (p i) Q) (dif (p j) Q)=0:=by
  suffices aa:(o e-o f)*cross (dif (p i) Q) (dif (p j) Q)=0 by grind
  unfold moves at m n
  unfold sec at h
  unfold alignAt cross dif at v
  unfold cross dif
  grind

def ray (o:E→K) (S:E→Pair K) (e:E) (x:K) (f:E):=
  (S f).1-(S e).1=(o e-o f)*x

theorem Course.tracks (g:Course t a b c p q o S)
    (d:wall t a b (alignAt p q)) (u:wall t a c (alignAt p q))
    (z:wall t b c (alignAt p q))
    (he:e∈t) (bad:area (p (a e)) (p (b e)) (p (c e))≠0)
    (hf:f∈t) :
    o e=o f ∨ ray o S e (p (a e)).1 f ∨ ray o S e (p (b e)).1 f ∨ ray o S e (p (c e)).1 f:=by
  by_cases ne:o e=o f
  · exact Or.inl ne
  obtain ⟨Q,r⟩:=sec_find ne S
  have a1:=g.first _ he
  have a2:=g.next _ he
  have a3:=g.last _ he
  have b1:=g.first _ hf
  have b2:=g.next _ hf
  have b3:=g.last _ hf
  have runs:=wedge bad (g.ab _ hf) (g.ac _ hf) (g.bc _ hf)
    (r.at_cross ne a1 b2 (d _ he _ hf)) (r.at_cross ne a1 b3 (u _ he _ hf))
    (r.at_cross ne a2 b1 (d _ hf _ he).flip) (r.at_cross ne a2 b3 (z _ he _ hf))
    (r.at_cross ne a3 b1 (u _ hf _ he).flip) (r.at_cross ne a3 b2 (z _ hf _ he).flip)
  unfold ray
  have:=r.1
  grind

end
end Array101.Foil
#print axioms Array101.Foil.Course.tracks