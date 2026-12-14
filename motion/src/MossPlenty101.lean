import MossTriangle101
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}

open Array101.Band (known)
variable {a b' j':E→V}

def graph (t:List E) (a b:E→V) (u:V×V):=∃e∈t,a e=u.1 ∧ b e=u.2
def poor (s:List V) (t:List E) (a b:E→V) (d k:Nat) (c:V→Nat) (e:E) :=
  ¬Calm d k s.length (graph t a b) (block s c (c (a e))) (block s c (c (b e)))

theorem edge (nd:t.Nodup) (u:known s t a) (v:known s t b') (z:Clear t a b')
    (q:Fine s d k c (graph t a b')):
    d*count t (poor s t a b' d k c)<4*s.length^2:=by
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d ?_) q
  change (select t _).length≤(select (box s s) _).length
  refine charge (f:=fun e=>(a e,b' e)) (nd.sublist List.filter_sublist) ?_ ?_
  · intro e h
    obtain ⟨m,n⟩:=select_in h
    exact selected.mpr ⟨mem_box.mpr ⟨u _ m,v _ m⟩,⟨e,m,rfl,rfl⟩,n⟩
  · intro e h f m eq
    exact z _ (select_in h).1 _ (select_in m).1 (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem triple {f g h:E→Prop} (p:d*count t f<4*n^2) (q:d*count t g<4*n^2)
    (r:d*count t h<4*n^2) (den:12*n^2≤d*t.length):
    ∃e∈t,¬f e ∧ ¬g e ∧ ¬h e:=by
  apply Classical.byContradiction; intro no
  have cap:t.length≤count t f+count t g+count t h:=by
    rw [count_total,count_total,count_total,←total_plus,←total_plus]
    have t':=total_flat t 1
    rw [Nat.mul_one] at t'
    rw [←t']
    refine total_mono _ (fun e he=>?_)
    have ne:¬(¬f e ∧ ¬g e ∧ ¬h e):=fun w=>no ⟨e,he,w⟩
    unfold yes;split <;>split <;>split <;>grind
  have k:=Nat.mul_le_mul_left d cap
  rw [Nat.mul_add,Nat.mul_add] at k
  omega

theorem Calm.wide (p:Calm d k n G X Y) (u:X.length≤n) (v:Y.length≤n) (np:0<n):
    n≤d*k^2*X.length ∧ n≤d*k^2*Y.length:=by
  have a:=p.1
  rw [box_length,Nat.pow_two n] at a
  have b:=Nat.mul_le_mul_left (d*k^2) (Nat.mul_le_mul_left X.length v)
  have r:=Nat.mul_le_mul_left (d*k^2) (Nat.mul_le_mul_right Y.length u)
  rw [←Nat.mul_assoc (d*k^2) X.length n] at b
  rw [Nat.mul_comm n,←Nat.mul_assoc (d*k^2) Y.length n] at r
  exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans a b) np,Nat.le_of_mul_le_mul_right (Nat.le_trans a r) np⟩

def fee (d:Nat):= (d*(power (3*tank d))^2)^3*(2*(2*d)^3)
def billable (s:List V) (t:List E) (a b j:E→V):=
  tri s (graph t a b) (graph t a j) (graph t b j)

theorem plenty (g:Sail.Ready s t a b' j') (ss:s.Nodup) (sp:0<s.length)
    (dp:0<d) (den:s.length^2≤d*t.length):
    s.length^3 ≤fee (12*d)*billable s t a b' j':=by
  let h:=12*d
  obtain ⟨k,_,kb,c,_,p,q,r⟩:=regular s (graph t a b') (graph t a j') (graph t b' j')
    (show 0<h by unfold h;omega) sp
  have f:12*s.length^2≤h*t.length:=Nat.le_trans (Nat.mul_le_mul_left 12 den) (Nat.le_of_eq (Nat.mul_assoc ..).symm)
  obtain ⟨e,_,i,j,k'⟩:=triple (edge g.nd g.ka g.kb g.ab p)
    (edge g.nd g.ka g.kc g.ac q) (edge g.nd g.kb g.kc g.bc r) f
  unfold poor at i j k'
  have i':=Classical.byContradiction i
  have j'':=Classical.byContradiction j
  have k'':=Classical.byContradiction k'
  obtain ⟨u,v⟩:=i'.wide sub.length_le sub.length_le sp
  have y:=(j''.wide sub.length_le sub.length_le sp).2
  have a₀:=many sub sub.subset sub.subset (ss.sublist sub) (ss.sublist sub)
    (by unfold h;omega) (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le sp u)) i'.2 j''.2 k''.2
  have p₁:=Nat.mul_le_mul (Nat.mul_le_mul u v) y
  have b₀:=Nat.pow_le_pow_left (Nat.mul_le_mul_left h (Nat.pow_le_pow_left kb 2)) 3
  have z:=Nat.mul_le_mul b₀ a₀
  rw [show s.length^3=s.length*s.length*s.length by grind]
  refine Nat.le_trans p₁ (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans z (Nat.le_of_eq ?_)))
  · grind
  · unfold fee billable
    exact (Nat.mul_assoc ..).symm

end
end Array101.Moss
#print axioms Array101.Moss.plenty
