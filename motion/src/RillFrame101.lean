import RillWeight101
import FoilGlow101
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

variable {z:K×K}

def wide (t:List E) (a b:E→V) (x:V→K) :=
  ∀e∈t,∀f∈t,x (a e)≠x (b f)

theorem wide.turn (g:wide t a b x) : wide t b a x :=
  fun _ h _ i=>(g _ i _ h).symm

def staff (s:List V) (t:List E) (a:E→V) (x y:V→K) (w:E→K×K) (z:K×K) :=
  select s (fun i=>∃e∈t,w e=z ∧ sky x y i=sky x y (a e))

def cap (s:List V) (t:List E) (a:E→V) (x y:V→K) (w:E→K×K) (z:K×K) :=
  (staff s t a x y w z).length

def cost (s:List V) (x y:V→K) (z:K×K) := (block s (sky x y) z).length

theorem staff_in (ha:known s t a) (h:e∈t) (q:w e=z) :
    a e ∈ staff s t a x y w z :=
  selected.mpr ⟨ha _ h,e,h,q,rfl⟩

theorem cost_le (ds:s.Nodup) (h:e∈t) (q:w e=z) :
    cost s x y (sky x y (a e)) ≤ cap s t a x y w z := by
  refine Abel.charge (f:=id) (ds.sublist sub) ?_ (fun _ _ _ _ h=>h)
  intro i j
  exact selected.mpr ⟨(select_in j).1,e,h,q,(select_in j).2⟩

theorem cover (dt:t.Nodup) (ha:known s t a) (hb:known s t b) (ab:Clear t a b) :
    (block t w z).length ≤ cap s t a x y w z * cap s t b x y w z := by
  unfold cap
  rw [←box_length]
  refine Abel.charge (f:=fun e=>(a e,b e)) (dt.sublist sub) ?_ ?_
  · intro i j
    obtain ⟨g,h⟩:=select_in j
    exact mem_box.mpr ⟨staff_in ha g h,staff_in hb g h⟩
  intro i hi j hj q
  exact ab _ (select_in hi).1 _ (select_in hj).1 (congrArg Prod.fst q) (congrArg Prod.snd q)

variable [Field K]

def meet (x y:V→K) (p:V×V) : K×K :=
  let s:=(y p.1-y p.2)*(x p.1-x p.2)⁻¹
  (s,y p.1-s*x p.1)

theorem cross (g:wide t a b x) (A:trace t a x y w) (B:trace t b x y w)
    {i j:V} (hi:i∈staff s t a x y w z) (hj:j∈staff s t b x y w z) : meet x y (i,j)=z := by
  obtain ⟨_,e,h,r,l⟩:=select_in hi
  obtain ⟨_,f,k,u,v⟩:=select_in hj
  have p:=A _ h
  have q:=B _ k
  rw [r,←l] at p
  rw [u,←v] at q
  have w:=g _ h _ k
  unfold passes ht sky at *
  have m:x i-x j≠0:=by grind
  have n:(y i-y j)*(x i-x j)⁻¹=z.1:=by
    rw [show y i-y j=z.1*(x i-x j) by grind]
    grind
  exact Prod.ext n (by change y i-(y i-y j)*(x i-x j)⁻¹*x i=z.2; rw [n]; exact p)

theorem bill (ds:s.Nodup) (g:wide t a b x) (A:trace t a x y w) (B:trace t b x y w)
    {P:List (K×K)} (np:P.Nodup) :
    total P (fun p=>cap s t a x y w p * cap s t b x y w p) ≤ s.length^2 := by
  have h:=prepaid np (box s s) (meet x y)
  rw [box_length,←Nat.pow_two] at h
  refine Nat.le_trans (total_mono _ ?_) h
  intro p _
  unfold cap
  rw [←box_length]
  have n (k:E→V) : (staff s t k x y w p).Nodup:=ds.sublist List.filter_sublist
  refine Abel.charge (f:=id) (cleanBox (n _) (n _)) ?_ (fun _ _ _ _ i=>i)
  rintro ⟨i,j⟩ u
  obtain ⟨v,r⟩:=mem_box.mp u
  exact selected.mpr ⟨mem_box.mpr ⟨(select_in v).1,(select_in r).1⟩,cross g A B v r⟩

end
end Array101.Rill
#print axioms Array101.Rill.bill
#print axioms Array101.Rill.cover
