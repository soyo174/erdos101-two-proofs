import ApertureCones101
/- One barycentric subdivision as a linear pullback on cochains; it commutes with coboundary. -/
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

def tri (μ:List V→V):Nat→Form V→Form V
  | 0,f,_=>f []
  | _+1,f,[]=>f []
  | k+1,f,x::l=>cob (tri μ k (fun t=>f (μ (x::l)::t))) (x::l)

theorem tri_xor (μ:List V→V) (n:Nat) (f g:Form V):
    tri μ n (fun l=>f l ^^ g l)=fun l=>tri μ n f l ^^ tri μ n g l:=by
  induction n generalizing f g with
  | zero=>rfl
  | succ n ih=>
    funext l
    cases l with
    | nil=>rfl
    | cons x l=>
      simp only [tri,ih (fun t=>f (μ (x::l)::t)) (fun t=>g (μ (x::l)::t)),cob_xor]

theorem tri_cob (μ:List V→V) (n:Nat) (f:Form V):tri μ (n+1) (cob f)=cob (tri μ n f):=by
  induction n generalizing f with
  | zero=>
    funext l;cases l with
    | nil=>rfl
    | cons x t=>
      rw [tri];apply cob_eq;intro t _ _;simp only [tri,cob];simp
  | succ n ih=>
    funext l;cases l with
    | nil=>rfl
    | cons x t=>
      rw [tri]
      let g:Form V:=fun l=>f (μ (x::t)::l)
      have e:(fun l=>cob f (μ (x::t)::l))=fun l=>f l ^^ cob g l:=by
        funext l;rw [cob]
      rw [e,tri_xor,ih,cob_xor,cocycle];simp

def split (μ:List V→V) (f:Form V):Form V:=fun l=>tri μ l.length f l

theorem split_cob (μ:List V→V) (f:Form V):split μ (cob f)=cob (split μ f):=by
  funext l;cases l with
  | nil=>rfl
  | cons x l=>
    change tri μ (l.length+1) (cob f) (x::l)=_
    rw [tri_cob]
    apply cob_eq
    intro t _ q
    rw [List.length_cons,Nat.succ.injEq] at q
    unfold split;rw [q]


def Odd (μ:List V→V) (R:V→V):Prop:=∀x:V,∀l,μ (R x::l.map R)=R (μ (x::l))

theorem tri_flip (o:Odd μ R) (n:Nat) (f:Form V) (l:List V):
    tri μ n f (l.map R)=tri μ n (flip R f) l:=by
  induction n generalizing f l with
  | zero=>simp [tri,flip]
  | succ n ih=>
    cases l with
    | nil=>rfl
    | cons x l=>
      rw [List.map_cons,tri,o x l,tri]
      change cob (tri μ n (fun t=>f (R (μ (x::l))::t))) ((x::l).map R)=_
      rw [cob_map]
      apply cob_eq
      intro t _ _
      rw [ih];rfl

theorem split_both (o:Odd μ R) (f:Form V):both R (split μ f)=split μ (both R f):=by
  funext l
  change (tri μ l.length f l ^^ tri μ (l.map R).length f (l.map R))=_
  rw [List.length_map,tri_flip o]
  change _=tri μ l.length (fun t=>f t ^^ flip R f t) l
  rw [tri_xor]

inductive Branch (μ:List V→V):List V→List V→Prop where
  | base: Branch μ [] []
  | step {x:V} {l t s:List V}:t.Sublist (x::l)→t.length=l.length→
      Branch μ t s→Branch μ (x::l) (μ (x::l)::s)

theorem Branch.length {L M:List V} (b:Branch μ L M):M.length=L.length:=by
  induction b with
  | base=>rfl
  | step _ v _ ih=>simp [ih,v]

theorem split_hit (b:split μ f L=true):∃s,Branch μ L s ∧ f s=true:=by
  suffices p:∀l:List V,∀n:Nat,n=l.length→∀g:Form V,tri μ n g l=true→∃s,Branch μ l s ∧ g s=true by
    exact p L _ rfl f b
  intro l n
  induction n generalizing l with
  | zero=>
    intro e g h
    have z:l=[]:=List.length_eq_zero_iff.mp e.symm
    subst l;exact ⟨[],.base,h⟩
  | succ n ih=>
    intro e g h
    cases l with
    | nil=>simp at e
    | cons x l=>
      rw [tri] at h
      obtain ⟨t,i,k,p⟩:=face_of h
      obtain ⟨s,u,w⟩:=ih t (by omega) _ p
      exact ⟨_,.step i (by simp at k;omega) u,w⟩


def refineAt (μ:List V→V):Nat→Form V→Form V
  | 0,f=>f
  | n+1,f=>split μ (refineAt μ n f)

theorem refine_cob (μ:List V→V) (k:Nat) (f:Form V):
    refineAt μ k (cob f)=cob (refineAt μ k f):=by
  induction k with
  | zero=>rfl
  | succ n ih=>rw [refineAt,ih,split_cob,refineAt]

theorem refine_both (o:Odd μ R) (k:Nat) (f:Form V):
    both R (refineAt μ k f)=refineAt μ k (both R f):=by
  induction k with
  | zero=>rfl
  | succ n ih=>rw [refineAt,split_both o,ih,refineAt]

theorem refine_top (p:∀x:V,μ [x]=x) (k:Nat) (f:Form V) (a:V):
    refineAt μ k f [a]=f [a]:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [refineAt,split,tri,cob,p,ih]

inductive Inside (μ:List V→V):Nat→List V→List V→Prop where
  | now (l:List V):Inside μ 0 l l
  | more {l t s:List V} {k:Nat}:Branch μ l t→Inside μ k t s→Inside μ (k+1) l s

theorem refine_hit (p:refineAt μ k f L=true):∃s,Inside μ k L s ∧ f s=true:=by
  induction k generalizing L with
  | zero=>exact ⟨_,.now _,p⟩
  | succ k ih=>
    obtain ⟨t,h,z⟩:=split_hit p
    obtain ⟨s,v,w⟩:=ih z
    exact ⟨_,.more h v,w⟩

theorem refine_eq (p:∀s:List V,Inside μ k L s→f s=g s):refineAt μ k f L=refineAt μ k g L:=by
  induction k generalizing L with
  | zero=>exact p _ (.now _)
  | succ k ih=>
    rw [refineAt,refineAt]
    have a:∀s:List V,Branch μ L s→refineAt μ k f s=refineAt μ k g s:=
      fun s h=>ih (fun t u=>p t (.more h u))
    unfold split
    apply Classical.byContradiction;intro r
    have v:split μ (fun s=>refineAt μ k f s ^^ refineAt μ k g s) L=true:=by
      unfold split;rw [tri_xor]
      cases b:tri μ L.length (refineAt μ k f) L <;>
        cases c:tri μ L.length (refineAt μ k g) L <;>simp_all
    obtain ⟨s,h,w⟩:=split_hit v
    rw [a s h,Bool.xor_self] at w
    exact Bool.false_ne_true w

end Borsuk

end
end Aperture101.Motion
