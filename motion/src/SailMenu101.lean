import SailGain101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
open Array101.Affinity
open Array101.Abel (tags tagsClean tagsRich tagged cleanMap)

variable [Field K] {q:K} {U W C:List K}
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

def menuFee (d:Nat):=d*denseCap d

theorem menu_bound (nd:C.Nodup) (un:U.Nodup) (u:U.length≤n) (w:W.length≤n) (dp:0<d)
    (wide:6*d≤n) (g:∀q∈C,Gain U W n d q) :
    C.length≤menuFee d := by
  let F := fun q => if h:q∈C then choose (g q h) else []
  have live (q) (h:q∈C) : (F q).Nodup ∧ n≤d*(F q).length ∧
      ∀f∈F q,f.m=q ∧ n≤d*hits U W f := by
    rw [show F q=choose (g q h) by simp [F,h]]
    exact choose_spec (g _ h)
  let T := tags C F
  have lo:C.length*n≤d*T.length := tagsRich (fun _ h=>(live _ h).2.1)
  have nt:T.Nodup := tagsClean nd (fun _ h=>(live _ h).1)
  have pay (p:K×Map K) (h:p∈T) : p.2.m=p.1 ∧ n≤d*hits U W p.2 :=
    (live _ (tagged.mp h).1).2.2 _ (tagged.mp h).2
  have nf : (T.map Prod.snd).Nodup := by
    apply cleanMap nt
    intro i hi j hj e
    exact Prod.ext (by rw [←(pay _ hi).1,e,(pay _ hj).1]) e
  have bound := Affinity.linear u w un nf dp wide (by
    intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact (pay p hp).2)
  rw [List.length_map] at bound
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n)
  unfold menuFee
  rw [Nat.mul_assoc]
  exact Nat.le_trans lo (Nat.mul_le_mul_left _ bound)

theorem fixed_entry {f:E→H} {F:H→List K} {slope:E→K}
    (tp:0<t.length) (dp:0<d) (wide:6*d≤n) (w:W.length≤n)
    (lit:∀i:H,(F i).Nodup ∧ (F i).length≤n)
    (ok:∀e∈t,Gain (F (f e)) W n d (slope e)) :
    ∃l:List E,l.Sublist t ∧ t.length≤menuFee d*l.length ∧ ∃g:H→K,∀e∈l,slope e=g (f e) := by
  let menu := fun z => bank (block t f z) slope
  refine choose_one 0 f menu slope tp (fun e h=>owns (show e∈block t f (f e) from picked.mpr ⟨h,rfl⟩) slope) ?_
  intro e he
  refine menu_bound (OrderCut.nodup _ _) (lit (f e)).1 (lit _).2 w dp wide ?_
  intro q hq
  obtain ⟨r,hr,rfl⟩ := bank_in.mp hq
  obtain ⟨i,j⟩ := select_in hr
  rw [←j]
  exact ok _ i

def Report (x:V→K) (a b c:E→V) (e:E) (α β γ:K) :=
  γ≠0 ∧ α+β=γ ∧ x (a e)*α+x (b e)*β=x (c e)*γ

def led (t:List E) (a b c:E→V) (x:V→K) :=
  ∃f g j:V→K,∀e∈t,Report x a b c e (f (a e)) (g (b e)) (j (c e))

def paid (t:List E) (x y:V→K) (a b c:E→V) (W:List K) (n d:Nat) (e:E) (α β γ:K) :=
  Report x a b c e α β γ ∧
    Gain (shelf t a x y (x (a e))) W n d α ∧
    Gain (shelf t b x y (x (b e))) W n d β ∧
    Gain (shelf t c x y (x (c e))) W n d γ
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}

theorem use_pay (z:Tower s t a b c x y d m h)
    (tp:0<l.length) (dp:0<k) (wide:6*k≤d*m/h) (w:W.length≤d*m/h)
    (take:∀e∈l,∃α β γ, paid t x y a b c W (d*m/h) k e α β γ) :
    ∃r:List E,r.Sublist l ∧ l.length≤(menuFee k)^3*r.length ∧ led r a b c x := by
  have choice (e:E) : ∃p:K×K×K, e∈l → paid t x y a b c W (d*m/h) k e p.1 p.2.1 p.2.2 := by
    by_cases he:e∈l
    · obtain ⟨i,j,v,u⟩ := take _ he;exact ⟨(i,j,v),fun _=>u⟩
    exact ⟨(0,0,0),fun h=>(he h).elim⟩
  obtain ⟨p,o⟩ := Classical.axiomOfChoice choice
  obtain ⟨L,r,sz,f,α⟩ := fixed_entry (f:=fun e=>x (a e)) (F:=shelf t a x y)
    (slope:=fun e=>(p e).1) tp dp wide w
    (fun i=>⟨OrderCut.nodup _ _,shelf_bound z.θ.one z.heights.one z.hp _⟩)
    (fun e he=>(o e he).2.1)
  obtain ⟨T,hT,st,g,β⟩ := fixed_entry (f:=fun e=>x (b e)) (F:=shelf t b x y)
    (slope:=fun e=>(p e).2.1) (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le tp sz)) dp wide w
    (fun i=>⟨OrderCut.nodup _ _,shelf_bound z.θ.two z.heights.two z.hp _⟩)
    (fun e he=>(o e (r.subset he)).2.2.1)
  have h:=Nat.le_trans sz (Nat.mul_le_mul_left _ st)
  obtain ⟨Z,q,sv,j,γ⟩ := fixed_entry (f:=fun e=>x (c e)) (F:=shelf t c x y)
    (slope:=fun e=>(p e).2.2) (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le
      (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le tp sz)) st)) dp wide w
    (fun i=>⟨OrderCut.nodup _ _,shelf_bound z.θ.three z.heights.three z.hp _⟩)
    (fun e he=>(o e ((hT.trans r).subset he)).2.2.2)
  refine ⟨Z,q.trans (hT.trans r),?_,f∘x,g∘x,j∘x,?_⟩
  · exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sv))
      (Nat.le_of_eq (by grind)))
  intro e he
  simp only [Function.comp_apply]
  rw [←α e ((q.trans hT).subset he),←β e (q.subset he),←γ e he]
  exact (o e ((q.trans (hT.trans r)).subset he)).1

end
end Array101.Sail
#print axioms Array101.Sail.menu_bound
#print axioms Array101.Sail.use_pay