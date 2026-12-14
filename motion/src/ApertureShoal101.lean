import ApertureSpire101
/- A projective planar field plus affine/radial contributions of any number of extra labels. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Atrium
open Array101.Swift (Pen Map2 Know Arena directions)
open Array101.Pearl (xfield yfield)
variable {P Q L:Pen K} {a₀ b₀ u₀ v₀ x₀ y₀:K} {M:Motor K} {A:List (K×K×K)} {o:Bool}
abbrev Rail (K:Type):=K×K×K
def rail (p:Rail K) (o:Bool):K:=if o then p.2.1 else p.1
def plumb (p:Rail K) (o:Bool) (x:K):K:=rail p o+p.2.2*x
def draw (A:List (Rail K)) (l:List K) (o:Bool) (x:K):K:=
  match A,l with
  | p::A,z::l=>plumb p o x*z+draw A l o x
  | _,_=>0

def Marked (T:K→Prop) (A:List (Rail K)):Prop:=
  ∀p∈A,T p.1 ∧ T p.2.1 ∧ T p.2.2

def painted (M:Motor K) (A:List (Rail K)) (x y:K) (l:List K) (u v:K):Prop:=
  u=M.X x y+draw A l false x ∧ v=M.Y x y+draw A l true y

variable {p:Rail K}

theorem aux_const (c:Chart S a b P Q) (s:T= Arena S [a,b]) (h:T p.1 ∧ T p.2.1 ∧ T p.2.2)
    (f:Free T [y,x]) (i:P x=0) (j:Q x=0) (k:P y=0) (r:Q y=0)
    (v:(P.minus Q x) (plumb p false x)=0)
    (w:(P.minus Q x) (plumb p true y)=0):
    Know S p.1 ∧ Know S p.2.1 ∧ Know S p.2.2:=by
  subst T
  let T:=Arena S [a,b]
  have B:=Arena.base S [a,b]
  have q:=c.toMap2.first
  have t:=c.toMap2.second
  obtain ⟨m,n,l⟩:=h
  change P (p.1+p.2.2*x)-x*Q (p.1+p.2.2*x)=0 at v
  change P (p.2.1+p.2.2*y)-x*Q (p.2.1+p.2.2*y)=0 at w
  rw [P.add,Q.add,P.mul,Q.mul,i,j] at v
  rw [P.add,Q.add,P.mul,Q.mul,k,r] at w
  cases f with
  | cons d f=>
    cases f with
    | cons g _=>
      have H:=Gen.base T [y]
      have E:Below T (Gen T [y]):=Gen.sub _ _
      have V:Gen T [y] y:=Gen.has _ (by simp)
      obtain ⟨a₀,b₀,c₀⟩:=quad H g (E (q m)) (E (B.sub (q l) (t m)))
         (E (B.sub B.zero (t l))) (by grind only)
      obtain ⟨a₁,b₁,_⟩:=quad H g (H.add (E (q n)) (H.mul (E (q l)) V))
        (E (B.sub B.zero (t n))) H.zero (by grind only)
      have z:=quad B d (q n) (q l) B.zero (by grind only)
      exact ⟨c.constant m a₀ (by grind only),c.constant n z.1 (by grind only),
        c.constant l z.2.1 (by grind only)⟩

theorem marked_into (r:Base T) (j:Marked T A) (b:∀u∈l,T u) (h:T x) (o:Bool):
    T (draw A l o x):=by
  induction A generalizing l with
  | nil=>simpa [draw] using r.zero
  | cons p A ih=>
    cases l with
    | nil=>simpa [draw] using r.zero
    | cons t l=>
      have h₀:=j p (.head _)
      have v:T (rail p o):=by unfold rail;split;exact h₀.2.1;exact h₀.1
      exact r.add (r.mul (r.add v (r.mul h₀.2.2 h)) (b t (.head _)))
        (ih (fun _ m=>j _ (.tail _ m)) (fun _ m=>b _ (.tail _ m)))

theorem stamps_into (r:Base T) (j:Stamps T M) (b:T x) (g:T y):
    T (M.X x y) ∧ T (M.Y x y):=by
  obtain ⟨p,q,a,h,c,d,i,k⟩:=j
  have v:=r.add (r.mul i b) (r.mul k g)
  exact ⟨r.add (r.add (r.add p (r.mul a b)) (r.mul h g)) (r.mul v b),
    r.add (r.add (r.add q (r.mul c b)) (r.mul d g)) (r.mul v g)⟩

theorem pop (h:Free T (x::l)) (b:Base T):Free T l ∧ ¬Dep (Gen T l) x:=by
  have g:=rank_transport (r:=l++[x]) b h (by simp)
    (by intro z t;exact Gen.has _ (by simp at t ⊢;grind))
  obtain ⟨y,q⟩:=split_rank b g
  cases q with | cons k _=>exact ⟨y,k⟩

end Atrium
end
end Aperture101.Motion
