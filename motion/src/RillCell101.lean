import RillTile101
namespace Array101.Rill
open Array101.Rail Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {S P F L:List (K×K)} {p q z:K×K} {b n d H M k m w r R A B:Nat}
  {W Q:K×K→Nat}
variable {E: Type} {t l:List E} {a b c w:E→K×K} {T:List K} {u v:K} {i j e:E}

def angleGap (t:List E) (a b:E→K×K):=∀e∈t,(a e).1≠(b e).1

structure Screen (t:List E) (S:List (K×K)) (T:List K) (a b c w:E→K×K) : Prop where
  ns:S.Nodup
  nt:T.Nodup
  pic:live t T w
  ua:used t S w a
  ub:used t S w b
  uc:used t S w c
  ab:angleGap t a b
  ac:angleGap t a c
  bc:angleGap t b c

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pairwise (f:live t T w) (A:used t S w a) (B:used t S w b)
    (ab:angleGap t a b):Clear t a b:=by
  intro e h i r u v
  have p:=(A _ h).2
  have q:=(B _ h).2
  have l:=(A _ r).2
  have m:=(B _ r).2
  rw [←u] at l
  rw [←v] at m
  have n:=ab _ h
  unfold passes ht at p q l m
  have d:((w e).1-(w i).1)*((a e).1-(b e).1)=0:=by grind
  have y:(w e).1=(w i).1:=by grind
  rw [y] at p
  exact f.2.1 _ h _ r (Prod.ext y (by grind))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Screen.frame (g:Screen t S T a b c w) : Sail.Ready S t a b c:=
  ⟨g.pic.1,fun _ h=>(g.ua _ h).1,fun _ h=>(g.ub _ h).1,fun _ h=>(g.uc _ h).1,
    pairwise g.pic g.ua g.ub g.ab,pairwise g.pic g.ua g.uc g.ac,pairwise g.pic g.ub g.uc g.bc⟩

theorem crop (g:Screen t S T a b c w)
    (den:(S.length+T.length)^2≤d*t.length) (kp:0<k) (size:k*k≤t.length) :
    ∃z:K×K,∃l:List E,l.Sublist t ∧ k*k≤8*d*l.length ∧
    Screen l (narrow S k d z) (slot T k z.1) a b c w:=by
  obtain ⟨q,i,v,u⟩:=trim kp g.nt g.pic g.ua g.ub g.uc den
  obtain ⟨l,o,p,z,r⟩:=select_cell kp (square size kp g.pic g.ua) v w
  have eq:=o.trans i
  have use {a:E→K×K} (A:used t S w a) (r':∀e∈q,danger S T k w a e≤6*d*k) :
      used l (narrow S k d z) w a:=by
    intro e h
    obtain ⟨n,k'⟩:=A e (eq.subset h)
    exact ⟨selected.mpr ⟨n, close_ranks (u:=z.1) rfl (r' _ (o.subset h)) k' (r _ h) kp⟩,k'⟩
  refine ⟨z,l,eq,p,⟨g.ns.sublist List.filter_sublist,g.nt.sublist sub,
    ⟨g.pic.1.sublist eq,fun _ h _ k=>g.pic.2.1 _ (eq.subset h) _ (eq.subset k),?_⟩,
    use g.ua (fun _ h=>(u _ h).1),use g.ub (fun _ h=>(u _ h).2.1),use g.uc (fun _ h=>(u _ h).2.2),
    fun _ h=>g.ab _ (eq.subset h),fun _ h=>g.ac _ (eq.subset h),fun _ h=>g.bc _ (eq.subset h)⟩⟩
  exact fun _ h=>selected.mpr ⟨g.pic.2.2 _ (eq.subset h),congrArg Prod.fst (r _ h)⟩

def tollCrop (d:Nat):=(guard d)^2*(8*d)

def readyAt (d:Nat):=8*d*Foil.need (Foil.toll (tollCrop d))+1

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Screen.bound (g:Screen t S T a b c w) : t.length≤S.length^2:=by
  rw [Nat.pow_two,←box_length]
  exact Abel.charge (f:=fun e=>(a e,b e)) g.pic.1
    (fun _ h=>mem_box.mpr ⟨g.frame.ka _ h,g.frame.kb _ h⟩)
    (fun _ h _ k u=>g.frame.ab _ h _ k (congrArg Prod.fst u) (congrArg Prod.snd u))

theorem Screen.controls (g:Screen t S T a b c w) (den:S.length^2≤n*t.length)
    (big:Foil.need (Foil.toll n)<t.length) :
    ∃e∈t,Foil.fixed t a b c (fun f=>(w f).1) Prod.fst e:=by
  have h:Foil.motion t a b c (fun e=>(w e).1) Prod.fst Prod.snd (fun e=>(w e).2):=by
    intro e i
    have y:=(g.ua _ i).2
    have z:=(g.ub _ i).2
    have q:=(g.uc _ i).2
    unfold passes ht at *
    grind
  have z:=Nat.lt_of_lt_of_le big g.bound
  have sp:0<S.length:=by rw [Nat.pow_two] at z;exact Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) z)
  have r (q:K×K):(block t (fun e=>((w e).1,(w e).2)) q).length≤1:=by
    refine Nat.le_trans ?_ (show ([q]:List (K×K)).length≤1 by simp)
    refine Abel.charge (f:=w) (g.pic.1.sublist sub) ?_ ?_
    · intro i j
      exact List.mem_singleton.mpr (select_in j).2
    exact fun _ i _ j=>g.pic.2.1 _ (select_in i).1 _ (select_in j).1
  have q:=Foil.rare g.frame h g.ab g.ac g.bc sp (d:=n) (fun q=>Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_left _ (r q)) (Nat.le_of_eq (Nat.mul_one _))) z)
  apply byContradiction
  intro no
  refine Nat.not_lt_of_ge (Nat.le_trans den (Nat.mul_le_mul_left _ ?_)) q
  exact g.pic.1.length_le_of_subset (fun e h=>selected.mpr ⟨h,fun y=>no ⟨e,h,y⟩⟩)

end
end Array101.Rill
#print axioms Array101.Rill.crop
#print axioms Array101.Rill.Screen.controls
