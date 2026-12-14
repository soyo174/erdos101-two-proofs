import SailAlign101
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

def sky (x y:V→K) (i:V) := (x i,y i)
def shade (t:List E) (a:E→V) (x:V→K) (X:K) := block t (fun e=>x (a e)) X
def shelf (t:List E) (a:E→V) (x y:V→K) (X:K) := cols (shade t a x X) a y

theorem under {z:V} (s:List V) (x y:V→K) (X:K) (hz:x z=X) :
    fiber (block s x X) y z=fiber s (sky x y) z := by
  subst X
  unfold fiber block Hol.select
  congr 1
  rw [List.filter_filter]
  congr 1
  funext j
  simp only [sky,Prod.mk.injEq]
  grind

theorem shelf_in : Y∈shelf t a x y X ↔ ∃e∈t,x (a e)=X ∧ y (a e)=Y := by
  constructor
  · intro h
    obtain ⟨e,he,p⟩ := bank_in.mp h
    obtain ⟨i,k⟩ := select_in he
    exact ⟨e,i,k,p⟩
  rintro ⟨e,he,i,k⟩
  exact bank_in.mpr ⟨_,picked.mpr ⟨he,i⟩,k⟩

theorem shelved (he:e∈t) (h:x (a e)=X) : y (a e)∈shelf t a x y X :=
  shelf_in.mpr ⟨e,he,h,rfl⟩

theorem shelf_bound (θ:Level s t a x d m) (π:Level s t a (sky x y) d h)
    (hp:0<h) (X:K) : (shelf t a x y X).length ≤ d*m/h := by
  by_cases em : shade t a x X=[]
  · simp [shelf,em,cols,bank,Abel.tidy]
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ em
  obtain ⟨r,k⟩ := select_in he
  have p := θ.high _ r
  unfold fiber at p
  change x (a e)=X at k
  rw [k] at p
  apply (Nat.le_div_iff_mul_le hp).mpr
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ p)
  refine bins (s:=block s x X) (a:=a) (u:=y) ?_
  intro f hf
  obtain ⟨a',eq⟩ := select_in hf
  rw [under _ _ _ X eq]
  exact π.low f a'

structure Tower (s:List V) (t:List E) (a b c:E→V) (x y:V→K) (d m h:Nat) : Prop where
  frame : Ready s t a b c
  colour : Latin t a b c x
  source : Latin t a b c (sky x y)
  θ : Aligned s t a b c x d m
  heights : Aligned s t a b c (sky x y) d h
  np : 0<s.length
  dp : 0<d
  mp : 0<m
  hp : 0<h
  den : s.length^2≤d*t.length

theorem toll_two (z:Ready s t a b c) (i:Latin t a b c x)
    (j:Latin t a b c (sky x y)) (np:0<s.length) (dp:0<d) (den:s.length^2≤d*t.length) :
    ∃l:List E,l.Sublist t ∧ ∃m h:Nat,Tower s l a b c x y (tax (tax d)) m h := by
  obtain ⟨L,g,m,q,h,w⟩ := align z i den np dp
  obtain ⟨U,p,r,v,b,y⟩ := align (z.cut g) (j.cut g) h np (fee dp)
  have kh : tax d ≤ tax (tax d) := by
    have sq:= Nat.le_mul_of_pos_right (8*tax d) (show 0<8*tax d by have:=fee dp;omega)
    rw [←Nat.pow_two] at sq
    exact Nat.le_trans (Nat.le_trans (by omega : tax d≤8*tax d) sq) (Nat.le_add_left ..)
  have change {a:E→V} (f:Level s L a x (tax d) m) :
      Level s U a x (tax (tax d)) m := ⟨(f.cut p).high,fun _ e =>
      Nat.le_trans ((f.cut p).low _ e) (Nat.mul_le_mul_right _ kh)⟩
  exact ⟨U,p.trans g,m,r,z.cut (p.trans g),i.cut (p.trans g),j.cut (p.trans g),
    ⟨change w.one,change w.two,change w.three⟩,y,np,fee (fee dp),q,v,b⟩

theorem Tower.tp (z:Tower s t a b c x y d m h) : 0<t.length :=
  Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos z.np) z.den)

theorem Tower.pitch (z:Tower s t a b c x y d m h) : 0<d*m/h := by
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos z.tp
  exact Nat.lt_of_lt_of_le (List.length_pos_of_mem (shelved he (a:=a) rfl))
    (shelf_bound z.θ.one z.heights.one z.hp _)

end
end Array101.Sail
#print axioms Array101.Sail.toll_two
#print axioms Array101.Sail.shelf_bound