import SailLens101
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}


theorem agree {f g:E→Nat} (h:∀e∈t,f e=g e):total t f=total t g:=
  Nat.le_antisymm (total_mono _ fun e m=>Nat.le_of_eq (h e m))
    (total_mono _ fun e m=>Nat.le_of_eq (h e m).symm)

theorem in_box (X:List V) (t:List E) (f:V×E→Nat):
    total (box X t) f=total X (fun x=>total t (fun y=>f (x,y))):=by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [show box (a::X) t=t.map (fun y=>(a,y)) ++ box X t from rfl]
    simp [total,List.map_map,Function.comp_def] at *
    exact ih

theorem row_count (X:List V) (t:List E) (f:V×E→Prop):
    count (box X t) f=total X (fun x=>count t (fun y=>f (x,y))):=by
  simp only [count_total,in_box]

def hit (p q:V→Prop) (v:V×V) := p v.1 ∧ q v.2

theorem crop (X Y:List V) (p q:V→Prop):
    select (box X Y) (hit p q)=box (select X p) (select Y q):=by
  induction X with
  | nil => simp [select,box]
  | cons a X ih =>
    have m:select (Y.map (fun y=>(a,y))) (hit p q)=
        if p a then (select Y q).map (fun y=>(a,y)) else []:=by
      by_cases u:p a
      · simp [select,List.filter_map,Function.comp_def,hit,u]
      simp [select,List.filter_map,Function.comp_def,hit,u]
    rw [show box (a::X) Y=Y.map (fun y=>(a,y)) ++ box X Y from rfl]
    unfold select at *
    rw [List.filter_append,m,ih,List.filter_cons]
    by_cases u:p a <;>simp [u,box]

theorem weighted (l:List H) (z:E→H) (nd:l.Nodup)
    (cv:∀e∈t,z e∈l) (f:E→Nat):
    total l (fun j=>total (block t z j) f)=total t f:=by
  induction t with
  | nil => simp [block,select,total];try exact total_flat _ _
  | cons a t ih =>
    have u:total l (fun j=>if z a=j then f a else 0)=f a:=by
      have v:=cv a (by simp)
      clear ih cv
      induction l with
      | nil=>simp at v
      | cons b l il=>
        change (if z a=b then f a else 0)+total l _=_
        rcases List.mem_cons.mp v with p|p
        · rw [if_pos p]
          have k:total l (fun j=>if z a=j then f a else 0)=0:=by
            have m:=total_le l (fun j=>if z a=j then f a else 0) 0
              (fun j h=>by rw [if_neg (by rw [p];rintro rfl;exact (List.nodup_cons.mp nd).1 h)];omega)
            omega
          rw [k,Nat.add_zero]
        · rw [if_neg (by rintro rfl;exact (List.nodup_cons.mp nd).1 p),
              Nat.zero_add,il (List.nodup_cons.mp nd).2 p]
    rw [show total (a::t) f=f a+total t f from rfl,←u,←ih (fun e h=>cv e (by simp [h])),←total_plus]
    apply agree
    intro j _
    by_cases h:z a=j <;>simp [block,select,total,h]

def mark (c:V→Nat) (p:V×V):Nat×Nat :=(c p.1,c p.2)
def cards (k:Nat) := box (List.range k) (List.range k)
def room (s:List V) (c:V→Nat) (i:Nat×Nat) :=
  box (block s c i.1) (block s c i.2)

theorem rooms (s:List V) (bd:∀x,c x<k) (f:V×V→Nat):
    total (cards k) (fun i=>total (room s c i) f)=total (box s s) f:=by
  refine Eq.trans ?_ (weighted (cards k) (mark c)
    (cleanBox List.nodup_range List.nodup_range)
    (fun p _=>mem_box.mpr ⟨List.mem_range.mpr (bd _),List.mem_range.mpr (bd _)⟩) f)
  refine agree fun i _=>congrArg (fun t=>total t f) ?_
  unfold room block
  rw [← crop]
  simp only [mark,Prod.ext_iff]
  rfl

theorem cards_size (k:Nat):(cards k).length=k^2:=by simp [cards,Nat.pow_two]

theorem rooms_size (s:List V) (bd:∀x,c x<k):
    total (cards k) (fun i=>(room s c i).length)=s.length^2:=by
  have h:=rooms s bd (fun _=>1)
  simpa only [total_flat,Nat.mul_one,box_length,Nat.pow_two] using h

end
end Array101.Moss
#print axioms Array101.Moss.rooms
