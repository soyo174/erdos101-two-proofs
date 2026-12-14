import ApertureBary101
/- Tucker via cochains: the sign of a chosen occurrence of color j or, failing that, the last sign. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


namespace Borsuk
open Array101.Hol (count)
open Array101.Harp (dot)
variable {N:Nat}

variable {f g:List V→Bool} {a:V} {L:List V} {R:V→V} {μ:List V→V}
  {j n:Nat} {h:V→Prop} {color:V→Nat} {sgn:V→Bool} {b₀:Bool}

def polarity (color:V→Nat) (sgn:V→Bool) (j:Nat):List V→Bool
  | []=>false
  | x::l=>if color x=j ∨ l=[] then sgn x else polarity color sgn j l

def Signed (R:V→V) (color:V→Nat) (sgn:V→Bool) (x:V):Prop:=
  color (R x)=color x ∧ sgn (R x)=(!sgn x)

theorem opposite (p:∀x∈L,Signed R color sgn x) (n:L≠[]) (j:Nat):
    polarity color sgn j (L.map R)=(!polarity color sgn j L):=by
  induction L with
  | nil=>exact (n rfl).elim
  | cons x l ih=>
    have h:=p x (.head _)
    rw [List.map_cons,polarity,polarity,h.1,h.2]
    simp only [List.map_eq_nil_iff]
    split
    · rfl
    rename_i w
    exact ih (fun y a=>p y (.tail x a)) (fun a=>w (.inr a))

theorem polarity_of (v:∃x∈L,color x=j) (w:∀x∈L,color x=j→sgn x=b₀):
    polarity color sgn j L=b₀:=by
  induction L with
  | nil=>simp at v
  | cons x l ih=>
    rw [polarity]
    by_cases e:color x=j
    · rw [if_pos (.inl e),w x (.head _) e]
    obtain ⟨z,t,h⟩:=v
    have g:z∈l:=by cases List.mem_cons.mp t with
      | inl a=>subst z;contradiction
      | inr a=>exact a
    rw [if_neg (show ¬(color x=j∨l=[]) by intro m;rcases m with p|p;contradiction;subst l;simp at g)]
    exact ih ⟨z,g,h⟩ (fun _ a=>w _ (.tail _ a))

def winding (color:V→Nat) (sgn:V→Bool):Nat→Form V
  | 0=>cob (fun l=>l.isEmpty)
  | j+1=>cob (fun l=>polarity color sgn j l && winding color sgn j l)

def side (color:V→Nat) (sgn:V→Bool) (j:Nat):Form V:=
  fun l=>polarity color sgn j l && winding color sgn j l

theorem wound_zero (color:V→Nat) (sgn:V→Bool) (j:Nat) (l:List V):
    cob (winding color sgn j) l=false:=by
  cases j <;> apply cocycle

theorem null_winding (color:V→Nat) (sgn:V→Bool) (j:Nat):winding color sgn j []=false:=by
  cases j <;>rfl

theorem tied (p:∀x∈L,Signed R color sgn x) (j:Nat):
    both R (side color sgn j) L=winding color sgn j L:=by
  have h:winding color sgn j (L.map R)=winding color sgn j L:=by
    induction j generalizing L with
    | zero=>simp only [winding,cob_map,List.isEmpty_map]
    | succ j ih=>
      change cob (side color sgn j) _=cob (side color sgn j) _
      rw [cob_map]
      have eq:cob (fun l=>side color sgn j (l.map R)) L=
          cob (fun l=>side color sgn j l ^^ winding color sgn j l) L:=by
        apply cob_eq
        intro t ts _
        have s:=fun x h=>p x (ts.subset h)
        unfold side
        rw [ih s]
        by_cases n:t=[]
        · rw [n,null_winding];simp
        rw [opposite s n]
        generalize polarity color sgn j t=a,winding color sgn j t=b
        cases a <;> cases b <;>rfl
      rw [eq,cob_xor,wound_zero];simp
  unfold both flip side
  rw [h]
  by_cases n:L=[]
  · rw [n,null_winding];simp
  rw [opposite p n]
  generalize polarity color sgn j L=a,winding color sgn j L=b
  cases a <;> cases b <;>rfl


def Quiet (color:V→Nat) (sgn:V→Bool) (L:List V):Prop:=
  ∀x∈L,∀y∈L,color x=color y→sgn x=sgn y

theorem smaller (v:∀x∈L,color x<n) (w:Quiet color sgn L):
    winding color sgn n L=false:=by
  induction n generalizing L with
  | zero=>
    cases L with
    | nil=>rfl
    | cons a l=>exact (Nat.not_lt_zero _ (v a (.head _))).elim
  | succ n ih=>
    obtain ⟨b,h⟩:∃b:Bool,∀x∈L,color x=n→sgn x=b:=by
      by_cases t:∃x∈L,color x=n
      · obtain ⟨y,hy,z⟩:=t
        exact ⟨sgn y,fun x hx e=>w x hx y hy (e.trans z.symm)⟩
      exact ⟨false,fun x hx e=>(t ⟨x,hx,e⟩).elim⟩
    have e:cob (side color sgn n) L=cob (fun t=>b && winding color sgn n t) L:=by
      apply cob_eq
      intro t i _
      unfold side
      by_cases g:∃x∈t,color x=n
      · rw [polarity_of g (fun x hx=>h x (i.subset hx))]
      have q:∀x∈t,color x<n:=by
        intro x hx
        have y:=v x (i.subset hx)
        have z:color x≠n:=fun j=>g ⟨x,hx,j⟩
        omega
      rw [ih q (fun x hx y hy=>w x (i.subset hx) y (i.subset hy))];simp
    change cob (side color sgn n) L=false
    rw [e]
    cases b
    · exact cob_empty L
    simp only [Bool.true_and,wound_zero]


variable {u:Nat→V}

theorem winding_one (i:Involutive R) (o:Odd μ R) (t:∀x,μ [x]=x)
    (p:∀j≤n,∀L,Cap R u j L→∀s,Inside μ k L s→∀v∈s,Signed R color sgn v):
    shell R u n (refineAt μ k (winding color sgn n))=true:=by
  induction n with
  | zero=>rw [shell,refine_top t];rfl
  | succ n ih=>
    change shell R u (n+1) (refineAt μ k (cob (side color sgn n)))=true
    rw [refine_cob,boundary i,refine_both o]
    refine Eq.trans (shell_eq ?_) (ih (fun j h=>p j (by omega)))
    intro L l
    apply refine_eq
    intro s r
    exact tied (p n (by omega) L l s r) n

/-- Tucker's lemma on any finite number of antipodal flag refinements.
No geometry or nondegeneracy of the refinement operation is used. -/
theorem tucker (i:Involutive R) (o:Odd μ R) (t:∀x,μ [x]=x)
    (p:∀j≤n,∀L,Cap R u j L→∀s,Inside μ k L s→∀v∈s,Signed R color sgn v)
    (q:∀L,Cap R u n L→∀s,Inside μ k L s→∀v∈s,color v<n):
    ∃L,Cap R u n L ∧ ∃s,Inside μ k L s ∧ ∃v∈s,∃w∈s,color v=color w ∧ sgn v≠sgn w:=by
  obtain ⟨L,l,r⟩:=shell_hit (winding_one i o t p)
  obtain ⟨s,h,a⟩:=refine_hit r
  refine ⟨L,l,s,h,?_⟩
  apply Classical.byContradiction;intro no
  have w:Quiet color sgn s:=by
    intro v m w z e
    exact Classical.byContradiction (fun b=>no ⟨v,m,w,z,e,b⟩)
  exact Bool.false_ne_true ((smaller (q L l s h) w).symm.trans a)

end Borsuk

end
end Aperture101.Motion
