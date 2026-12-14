import MossPlenty101
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}


theorem inject {R:E→H→Prop} {l:List H} (nd:t.Nodup)
    (u:∀x∈t,∃y∈l,R x y)
    (z:∀x∈t,∀x'∈t,∀y,R x y→R x' y→x=x'): t.length ≤ l.length:=by
  by_cases h:t=[]
  · simp [h]
  obtain ⟨a,ha⟩:=List.exists_mem_of_ne_nil _ h
  let f (x:E):=if m:x∈t then Classical.choose (u x m) else Classical.choose (u _ ha)
  have q (x:E) (m:x∈t): f x∈l ∧ R x (f x):=by
    unfold f;rw [dif_pos m];exact Classical.choose_spec (u _ m)
  refine charge (f:=f) nd (fun x m=>(q _ m).1) ?_
  intro x m x' m' e
  exact z _ m _ m' (f x') (e ▸ (q _ m).2) (q _ m').2

open Array101.Band (known)
variable {a b' c'':E→V} {j':E→V}

def Knot (t:List E) (a b c j:E→V) (o:V) (e:E):=
  ∃f∈t,∃g∈t,a e=a f ∧ b e=b g ∧ c f=c g ∧ j f=o ∧ j e≠o

def line (t:List E) (a b c j:E→V) (p:V×V×V) (q:V×E):=
  a q.2=p.1 ∧ b q.2=p.2.1 ∧ ∃f∈t, a f=p.1 ∧ c f=p.2.2 ∧ j f=q.1

theorem account (ss:s.Nodup) (jm:known s t j') (aj:Clear t a j'):
    billable s t a b' c''≤t.length+total s (fun o=>count t (Knot t a b' c'' j' o)):=by
  let l:=t.map (fun e=>(j' e,e)) ++ select (box s t) (fun p=>Knot t a b' c'' j' p.1 p.2)
  have q:l.length=t.length+total s (fun o=>count t (Knot t a b' c'' j' o)):=by
    unfold l
    rw [List.length_append,List.length_map,show (select _ _).length = count (box s t)
      (fun p=>Knot t a b' c'' j' p.1 p.2) from rfl,row_count]
  let z (p:V×V×V):=both (graph t a b') (graph t a c'') (graph t b' c'') p.1 p.2
  have f:billable s t a b' c''=(select (box s (box s s)) z).length:=by
    exact (row_count s (box s s) z).symm
  rw [f,←q]
  refine inject (R:=line t a b' c'' j') ((cleanBox ss (cleanBox ss ss)).sublist List.filter_sublist) ?_ ?_
  · intro p hp
    obtain ⟨⟨e,em,ae,be⟩,⟨f,fm,af,cf⟩,g,gm,bg,cg⟩:=
      (show graph t a b' (p.1,p.2.1) ∧ graph t a c'' (p.1,p.2.2) ∧ graph t b' c'' p.2 from
        (select_in hp).2)
    refine ⟨(j' f,e),?_,ae,be,f,fm,af,cf,rfl⟩
    by_cases h:j' e=j' f
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨e,em,Prod.ext h rfl⟩)
    exact List.mem_append_right _ (selected.mpr ⟨mem_box.mpr ⟨jm _ fm,em⟩,
      f,fm,g,gm,ae.trans af.symm,be.trans bg.symm,cf.trans cg.symm,rfl,h⟩)
  intro p _ p' _ z h g
  obtain ⟨i,j,u,o,ua,uc,uj⟩:=h
  obtain ⟨i',j',v,r,va,vc,vj⟩:=g
  have b:=i.symm.trans i'
  have a':=aj _ o _ r (ua.trans (b.trans va.symm)) (uj.trans vj.symm)
  exact Prod.ext b (Prod.ext (j.symm.trans j') (uc.symm.trans ((congrArg c'' a').trans vc)))

theorem numerous {f:V→Nat} (sz:2*r<s.length) (b:t.length≤s.length^2)
    (v:s.length^3≤r*(t.length+total s f)):
    ∃o∈s,s.length^2≤2*r*f o:=by
  apply Classical.byContradiction; intro h
  have c:=total_le s (fun o=>2*r*f o) (s.length^2)
    (fun o m=>Nat.le_of_not_le (fun a=>h ⟨o,m,a⟩))
  rw [total_const] at c
  have u:=Nat.mul_lt_mul_of_pos_right sz (Nat.pow_pos (show 0<s.length by omega):0<s.length^2)
  have a:=Nat.mul_le_mul_left (2*r) b
  grind

theorem anchor (r:Sail.Ready s t a b' c'') (jm:known s t j') (aj:Clear t a j')
    (ss:s.Nodup) (sz:2*fee (12*d)<s.length) (dp:0<d) (den:s.length^2≤d*t.length):
    ∃o∈s,∃l:List E,l.Sublist t ∧ s.length^2≤2*fee (12*d)*l.length ∧
      ∀e∈l,Knot t a b' c'' j' o e:=by
  have b:t.length≤s.length^2:=by
    rw [Nat.pow_two,←box_length]
    refine charge (f:=fun e=>(a e,b' e)) r.nd
      (fun e h=>mem_box.mpr ⟨r.ka _ h,r.kb _ h⟩)
      (fun e u f v e'=>r.ab e u f v (congrArg Prod.fst e') (congrArg Prod.snd e'))
  have p:=plenty r ss (by omega) dp den
  obtain ⟨o,u,z⟩:=numerous sz b
    (Nat.le_trans p (Nat.mul_le_mul_left _ (account ss jm aj)))
  exact ⟨o,u,select t (Knot t a b' c'' j' o),List.filter_sublist,z,fun _ h=>(select_in h).2⟩

end
end Array101.Moss
#print axioms Array101.Moss.anchor
