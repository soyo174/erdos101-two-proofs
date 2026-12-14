import MossStage101
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}


def Fits (d:Nat) (c:V→Nat) (w:V×V→Nat) :=
  (∀p,w p≤4*d) ∧ ∀p q,mark c p=mark c q → w p=w q

def Finer (c c':V→Nat) := ∀x y,c' x=c' y→ c x=c y

theorem Fits.pass (v:Fits d c w) (q:Finer c c'):Fits d c' w:=by
  refine ⟨v.1,fun a b e=>v.2 a b ?_⟩
  exact Prod.ext (q _ _ (congrArg Prod.fst e)) (q _ _ (congrArg Prod.snd e))

theorem Fits.choose (v:Fits d c w) (j:Nat×Nat):
    ∃i:Nat,i≤4*d ∧ ∀p,mark c p=j→w p=i:=by
  by_cases b:∃p,mark c p=j
  · obtain ⟨p,rfl⟩:=b
    exact ⟨w p,v.1 _,fun u h=>v.2 _ _ h⟩
  exact ⟨0,Nat.zero_le _,fun p h=>False.elim (b ⟨p,h⟩)⟩

def weave (c:V→Nat):List (V→Prop)→V→Nat
  | [],x=>c x
  | p::l,x=>2*weave c l x+yes (p x)

theorem weave_bound (bd:∀x,c x<k) (l:List (V→Prop)) (x:V):
    weave c l x < k*2^l.length:=by
  induction l with
  | nil=>simpa [weave] using bd x
  | cons p l ih=>
    rw [weave,List.length_cons,Nat.pow_succ,←Nat.mul_assoc]
    unfold yes;split <;>omega

theorem weave_same {l:List (V→Prop)} {x y:V} (w:weave c l x=weave c l y):
    c x=c y ∧ ∀p∈l,p x↔p y:=by
  induction l with
  | nil=>exact ⟨w,by simp⟩
  | cons p l ih=>
    rw [weave,weave] at w
    unfold yes at w
    have a:weave c l x=weave c l y ∧ (p x↔p y):=by split at w <;>split at w <;>constructor <;>grind
    exact ⟨(ih a.1).1,fun q h=>by rcases List.mem_cons.mp h with rfl|r;exact a.2;exact (ih a.1).2 q r⟩

def stitch (k:Nat) (P Q:Nat×Nat→V→Prop) := (cards k).map P ++ (cards k).map Q
def next (k:Nat) := k * 2^(k^2+k^2)
def shift (c:V→Nat) (i j:Nat×Nat→Nat) (P Q:Nat×Nat→V→Prop) (p:V×V) :=
  staged (i (mark c p)) (j (mark c p)) (P (mark c p)) (Q (mark c p)) p

theorem woven (bd:∀x,c x<k) {i j:Nat×Nat→Nat} (u:∀p,i p≤4*d)
    (v:∀p,j p≤4*d) (P Q:Nat×Nat→V→Prop):
    ∃c':V→Nat,(∀x,c' x<next k) ∧ Finer c c' ∧ Fits d c' (shift c i j P Q):=by
  let c' := weave c (stitch k P Q)
  refine ⟨c',fun x=>?_,fun x y h=>(weave_same h).1,fun p=>?_,?_⟩
  · simpa only [c',stitch,next,List.length_append,List.length_map,cards_size] using
      weave_bound bd (stitch k P Q) x
  · unfold shift staged;split;exact v _;exact u _
  intro p q h
  have l:=weave_same (show c' p.1=c' q.1 from congrArg Prod.fst h)
  have r:=weave_same (show c' p.2=c' q.2 from congrArg Prod.snd h)
  have a:mark c q=mark c p:=Prod.ext l.1.symm r.1.symm
  have m:mark c p∈cards k:=mem_box.mpr ⟨List.mem_range.mpr (bd _),List.mem_range.mpr (bd _)⟩
  have b:=l.2 (P (mark c p)) (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  have e:=r.2 (Q (mark c p)) (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  simp only [shift,a,staged,hit,b,e]

theorem marked {p:V×V} {u:Nat×Nat} (h:p∈room s c u):mark c p=u:=
  Prod.ext (select_in (mem_box.mp h).1).2 (select_in (mem_box.mp h).2).2

theorem fault_on {p:V×V} {u:Nat×Nat} (h:p∈room s c u)
    (f:breach s d k c G p):G p ∧ ¬Calm d k s.length G (block s c u.1) (block s c u.2):=by
  rw [←marked h];exact f

end
end Array101.Moss
#print axioms Array101.Moss.woven
