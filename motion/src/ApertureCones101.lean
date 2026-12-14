import ApertureXor101
/- Cross-polytope hemisphere cochains, with the antipodal boundary identity. -/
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

variable {u:Nat→V}

def flip (r:V→V) (f:Form V):Form V:=fun l=>f (l.map r)

def both (r:V→V) (f:Form V):Form V:=fun l=>f l ^^ flip r f l

def shell (R:V→V) (u:Nat→V):Nat→Form V→Bool
  | 0,f=>f [u 0]
  | j+1,f=>shell R u j (both R (fun l=>f (u (j+1)::l)))

theorem shell_add (R:V→V) (u:Nat→V) (n:Nat) (f g:Form V):
    shell R u n (fun l=>f l ^^ g l)=(shell R u n f ^^ shell R u n g):=by
  induction n generalizing f g with
  | zero=>rfl
  | succ j ih=>
    rw [shell,shell,shell,←ih]
    congr 1
    funext l
    simp only [both,flip]
    generalize f (u (j+1)::l)=a, g (u (j+1)::l)=b,
      f (u (j+1)::l.map R)=c,g (u (j+1)::l.map R)=d
    cases a <;> cases b <;> cases c <;> cases d <;>rfl

theorem shell_zero (R:V→V) (u:Nat→V) (n:Nat):shell R u n (fun _=>false)=false:=by
  induction n with
  | zero=>rfl
  | succ j ih=>exact ih

def Involutive (R:V→V):Prop:=∀x,R (R x)=x

theorem flip_flip (h:Involutive R) (f:Form V) (l:List V):
    flip R (flip R f) l=f l:=by
  have q:R ∘ R=id:=funext h
  simp [flip,List.map_map,q]

theorem both_twice (h:Involutive R) (f:Form V):both R (both R f)=fun _=>false:=by
  funext l
  have q:=flip_flip h f l
  simp only [both,flip] at *
  rw [q,Bool.xor_comm (f (l.map R)) (f l),Bool.xor_self]

theorem both_cob (R:V→V) (f:Form V):both R (cob f)=cob (both R f):=by
  funext l;unfold both flip;rw [cob_xor,cob_map]

theorem boundary (h:Involutive R) (u:Nat→V) (n:Nat) (f:Form V):
    shell R u (n+1) (cob f)=shell R u n (both R f):=by
  induction n generalizing f with
  | zero=>
    simp only [shell,both,flip,cob,List.map_cons,List.map_nil]
    generalize f [u 0]=a, f [R (u 0)]=b, f [u 1]=c
    cases a <;> cases b <;> cases c <;>rfl
  | succ j ih=>
    rw [shell]
    let g:Form V:=fun l=>f (u (j+2)::l)
    have a:both R (fun t=>cob f (u (j+2)::t))=fun t=>both R f t ^^ cob (both R g) t:=by
      rw [←both_cob]
      funext t
      simp only [both,flip,g,cob]
      generalize f t=a,f (t.map R)=b,cob (fun s=>f (u (j+2)::s)) t=c,
        cob (fun s=>f (u (j+2)::s)) (t.map R)=d
      cases a <;> cases b <;> cases c <;> cases d <;>rfl
    rw [a,shell_add,ih,both_twice h,shell_zero]
    simp


inductive Cap (R:V→V) (u:Nat→V):Nat→List V→Prop where
  | tip : Cap R u 0 [u 0]
  | north {n:Nat} {l:List V}: Cap R u n l→ Cap R u (n+1) (u (n+1)::l)
  | south {n:Nat} {l:List V}: Cap R u n l→ Cap R u (n+1) (u (n+1)::l.map R)

theorem Cap.length (p:Cap R u n L):L.length=n+1:=by
  induction p with
  | tip=>rfl
  | north _ ih=>simp [ih]
  | south _ ih=>simp [ih]

theorem shell_hit (p:shell R u n f=true):∃l:List V,Cap R u n l ∧ f l=true:=by
  induction n generalizing f with
  | zero=>exact ⟨_,.tip,p⟩
  | succ j ih=>
    rw [shell] at p
    obtain ⟨l,h,b⟩:=ih p
    cases g:f (u (j+1)::l) with
    | true=>exact ⟨_,.north h,g⟩
    | false=>
      simp only [both,flip,g,Bool.false_xor] at b
      exact ⟨_,.south h,b⟩

theorem shell_eq (h:∀l:List V,Cap R u n l→f l=g l):shell R u n f=shell R u n g:=by
  apply Classical.byContradiction;intro a
  have t:shell R u n (fun l=>f l ^^ g l)=true:=by
    rw [shell_add]; cases b:shell R u n f <;> cases c:shell R u n g <;>simp_all
  obtain ⟨l,k,x⟩:=shell_hit t
  rw [h l k,Bool.xor_self] at x
  exact Bool.false_ne_true x

end Borsuk

end
end Aperture101.Motion
