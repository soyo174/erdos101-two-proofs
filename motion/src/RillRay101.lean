import RillBound101
namespace Array101.Rill
open Array101.Rail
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
variable {z:K×K}

def ray (X:K) (p:K×K):K×K:=((p.1-X)⁻¹,(p.1-X)⁻¹*p.2)
def unray (X:K) (p:K×K):K×K:=(p.1⁻¹+X,p.1⁻¹*p.2)
def pod (a:E→V) (x y:V→K) (X:K):E→K×K:=fun e=>ray X (sky x y (a e))
def clock (j:E→V) (y:V→K) (w:E→K×K):E→K×K:=fun e=>(y (j e),(w e).1)
def stars (t:List E) (a b c:E→V) (x y:V→K) (X:K):=bank (people t a b c x y) (ray X)

theorem undo (q:X≠Y) (z:K):unray Y (ray Y (X,z))=(X,z):=by
  have k:=Field.inv_mul_cancel (by grind:X-Y≠0)
  unfold unray ray
  have e:((X-Y)⁻¹)⁻¹=X-Y:=by
    have:=Field.inv_mul_cancel (by grind:(X-Y)⁻¹≠0)
    grind
  exact Prod.ext (by grind) (by grind)

theorem Screen.image (j0:trace t j x y w)
    (g:Plot t a b c j x y w) (aj:Sail.split t a j x) (bj:Sail.split t b j x)
    (fix:∀e∈t,x (j e)=X) (dt:t.Nodup) (i:l.Sublist t) (pf:free l w):
    Screen l (stars t a b c x y X) (calendar t j y)
      (pod a x y X) (pod b x y X) (pod c x y X) (clock j y w) := by
  have route {q:E→V} (f:trace t q x y w) (h:Sail.split t q j x)
      (u:∀e∈t,sky x y (q e)∈people t a b c x y):
      used l (stars t a b c x y X) (clock j y w) (pod q x y X):=by
    intro e he
    have v:=Foil.bridge f j0 fix h (i.subset he)
    refine ⟨bank_in.mpr ⟨_,u _ (i.subset he),rfl⟩,?_⟩
    change Foil.alt x y X (q e)-y (j e)*Foil.angle x X (q e)=(w e).1
    grind
  have sep {p q:E→V} (h:Sail.split t p j x) (f:Sail.split t q j x) (pq:Sail.split t p q x):
      angleGap l (pod p x y X) (pod q x y X):=by
    intro e he
    have b:=i.subset he
    exact Foil.invert (by rw [←fix _ b]; exact h _ b)
      (by rw [←fix _ b]; exact f _ b) (pq _ b)
  refine ⟨OrderCut.nodup ..,OrderCut.nodup ..,⟨dt.sublist i,?_,
    fun _ h=>bank_in.mpr ⟨_,i.subset h,rfl⟩⟩,
    route g.one aj ?_,route g.two bj ?_,route g.three g.cj ?_,
    sep aj bj g.ab,sep aj g.cj g.ac,sep bj g.cj g.bc⟩
  · intro e h u k eq
    have p:=j0 _ (i.subset h)
    have q:=j0 _ (i.subset k)
    have A:=fix _ (i.subset h)
    have B:=fix _ (i.subset k)
    have s:(w e).1=(w u).1:=congrArg Prod.snd eq
    have v:y (j e)=y (j u):=congrArg Prod.fst eq
    unfold passes ht sky at p q
    exact pf _ h _ k (Prod.ext s (by grind))
  · intro e he
    exact Abel.mem_tidy.mpr (List.mem_append_left _ (List.mem_append_left _
      (bank_in.mpr ⟨_,he,rfl⟩)))
  · intro e he
    exact Abel.mem_tidy.mpr (List.mem_append_left _ (List.mem_append_right _
      (bank_in.mpr ⟨_,he,rfl⟩)))
  intro e he
  exact Abel.mem_tidy.mpr (List.mem_append_right _ (bank_in.mpr ⟨_,he,rfl⟩))

theorem stars_size (t:List E) (a b c:E→V) (x y:V→K) (X:K):
    (stars t a b c x y X).length≤(people t a b c x y).length :=
  Nat.le_trans (Abel.shorter _) (Nat.le_of_eq (List.length_map _))

theorem daylight (known:known s t a) (level:Level s t a (sky x y) d m)
    (i:l.Sublist t) (aj:Sail.split t a j x) (fix:∀e∈t,x (j e)=X) {L:List (K×K)} {z:E→K×K}
    (g:used l L z (pod a x y X)): (bank l a).length≤L.length*m:=by
  have h (e) (p:e∈l):sky x y (a e)∈L.map (unray X):=by
    have u:=i.subset p
    exact List.mem_map.mpr ⟨_,(g _ p).1,undo (by rw [←fix _ u];exact aj _ u) _⟩
  have q:=size_by_colour (fun _ p=>known _ (i.subset p)) (level.cut i) h
  rwa [List.length_map] at q
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

def page (t:List E) (j:E→V) (y:V→K) (k:Nat) (u:K):=
  select t (fun e=> y (j e)∈slot (calendar t j y) k u)

def file (t:List E) (j:E→V) (y:V→K) (k:Nat) (q:V) :=
  bank (page t j y k (y q)) j

theorem file_size (h:known s t j) (L:Level s t j (sky x y) d m)
    (fix:∀e∈t,x (j e)=X) (kp:0<k) (q:V):
    (file t j y k q).length ≤ k*m := by
  let T:=calendar t j y
  let B:=slot T k (y q)
  let u:=page t j y k (y q)
  have z:u.Sublist t:=List.filter_sublist
  have e (i) (p:i∈u):sky x y (j i)∈B.map (fun t=>(X,t)):=by
    exact List.mem_map.mpr ⟨_,(select_in p).2,Prod.ext (fix _ (z.subset p)).symm rfl⟩
  have q':=size_by_colour (fun _ p=>h _ (z.subset p)) (L.cut z) e
  rw [List.length_map] at q'
  exact Nat.le_trans q' (Nat.mul_le_mul_right _ (zone_size kp (OrderCut.nodup ..) _))

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem twins {T:List K} {u':K} (h:X∈slot T k Y) (q:u'∈slot T k Y) : u'∈slot T k X :=
  selected.mpr ⟨(select_in q).1, (select_in q).2.trans (select_in h).2.symm⟩

end
end Array101.Rill
#print axioms Array101.Rill.Screen.image
#print axioms Array101.Rill.daylight
#print axioms Array101.Rill.file_size
