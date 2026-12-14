import ApertureHamTask101
/- Ordered simplicial cochains over F₂, without a simplicial-complex library. -/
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

abbrev Form (V:Type):=List V→Bool

def cob (f:Form V) : Form V
  | []=>false
  | x::l=>f l ^^ cob (fun t=>f (x::t)) l

theorem cob_xor (f g:Form V) (l:List V):
    cob (fun t=>f t ^^ g t) l=(cob f l ^^ cob g l):=by
  induction l generalizing f g with
  | nil=>rfl
  | cons x l ih=>
    rw [cob,cob,cob,ih (fun t=>f (x::t)) (fun t=>g (x::t))]
    generalize f l=a, g l=b, cob (fun t=>f (x::t)) l=c, cob (fun t=>g (x::t)) l=d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem cocycle (f:Form V) (l:List V):cob (cob f) l=false:=by
  induction l generalizing f with
  | nil=>rfl
  | cons x l ih=>
    rw [cob]
    have a:(fun z=>cob f (x::z))=(fun z=>f z ^^ cob (fun t=>f (x::t)) z):=by
      funext z;rw [cob]
    rw [a,cob_xor,ih]
    simp

theorem cob_map {Y:Type} (r:V→Y) (f:Form Y) (l:List V):
    cob f (l.map r)=cob (fun t=>f (t.map r)) l:=by
  induction l generalizing f with
  | nil=>rfl
  | cons x l ih=>
    rw [List.map_cons,cob,ih,cob]
    rfl

theorem face_of (p:cob f L=true):
    ∃t:List V,t.Sublist L ∧ t.length+1=L.length ∧ f t=true:=by
  induction L generalizing f with
  | nil=>simp [cob] at p
  | cons x l ih=>
    rw [cob] at p
    cases h:f l with
    | true=>exact ⟨l,List.Sublist.cons x (.refl _),rfl,h⟩
    | false=>
      rw [h,Bool.false_xor] at p
      obtain ⟨t,i,n,q⟩:=ih p
      exact ⟨x::t,.cons_cons x i,by simp [n],q⟩

theorem cob_eq (p:∀t:List V,t.Sublist L→t.length+1=L.length→f t=g t):
    cob f L=cob g L:=by
  by_cases v:cob f L=cob g L
  · exact v
  have u:cob (fun z=>f z ^^ g z) L=true:=by
    rw [cob_xor]
    cases a:cob f L <;> cases b:cob g L <;> simp_all
  obtain ⟨t,i,n,q⟩:=face_of u
  rw [p t i n] at q
  simp at q

theorem cob_empty (L:List V):cob (fun _=>false) L=false:=by
  by_cases g:cob (fun _=>false) L=true
  · obtain ⟨_,_,_,p⟩:=face_of g
    exact Bool.false_ne_true p |>.elim
  exact Bool.eq_false_iff.mpr g

end Borsuk

end
end Aperture101.Motion
