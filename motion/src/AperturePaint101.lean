import ApertureSpill101
/- Functions of uniformly bounded total degree in an arbitrary coordinate set and their directional derivatives. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {ι:Type} {f g:(ι→K)→K} {G H:(ι→K)→(ι→K)→K}
  {p q:ι→K} {A:Ultra} {P Q:Nat→ι→K}
open Sundial (Grad Unary)

inductive Paint {ι K:Type} [Field K] : Nat→((ι→K)→K)→((ι→K)→(ι→K)→K)→Prop where
 | lit {n:Nat} (c:K) : Paint n (fun _=>c) (fun _ _=>0)
 | sub {n:Nat} {f g:(ι→K)→K} {G H:(ι→K)→(ι→K)→K} :
     Paint n f G→Paint n g H→Paint n (fun p=>f p-g p) (fun p q=>G p q-H p q)
 | ramp {n:Nat} (i:ι) {f:(ι→K)→K} {G:(ι→K)→(ι→K)→K} :
     Paint n f G→Paint (n+1) (fun p=>p i*f p) (fun p q=>q i*f p+p i*G p q)

def stroke (a b:ι→K) (x:K):ι→K:=fun i=>a i*x+b i

def Tint (n:Nat) (f:(ι→K)→K) : Prop:=∃G,Paint n f G

theorem Paint.raise (h:Paint n f G) (e:n≤m) : Paint m f G:=by
  induction h generalizing m with
  | lit=>exact .lit _
  | sub _ _ a b=>exact .sub (a e) (b e)
  | ramp i _ a=>
    cases m with
    | zero=>omega
    | succ m=>exact .ramp i (a (by omega))

theorem Paint.multiplier (h:Paint n f G) (c:K):
    Paint n (fun p=>c*f p) (fun p q=>c*G p q):=by
  induction h with
  | lit=>simp only [Semiring.mul_zero];exact .lit _
  | sub _ _ a b=>
    simp only [show ∀u v:K,c*(u-v)=c*u-c*v by intros;grind]
    exact .sub a b
  | @ramp n i f G _ a=>
    rw [show (fun p=>c*(p i*f p))=(fun p=>p i*(c*f p)) by funext;grind,
        show (fun p q=>c*(q i*f p+p i*G p q))=(fun p q=>q i*(c*f p)+p i*(c*G p q)) by funext;grind]
    exact .ramp i a

theorem Paint.sum (h:Paint n f G) (l:Paint n g H):
    Paint n (fun p=>f p+g p) (fun p q=>G p q+H p q):=by
  rw [show (fun p=>f p+g p)=(fun p=>f p-(0-g p)) by funext;grind,
      show (fun p q=>G p q+H p q)=(fun p q=>G p q-(0-H p q)) by funext;grind]
  exact .sub h (.sub (.lit _) l)

theorem Paint.flat (h:Paint n f G) (e:n=0) (p q:ι→K) : G p q=0:=by
  induction h with
  | lit=>rfl
  | sub _ _ a b=>simp only [a e,b e];grind
  | ramp=>omega

theorem Paint.peel (h:Paint n f G) (q:ι→K) :
    Tint (n-1) (fun p=>G p q):=by
  induction h with
  | lit=>exact ⟨_,.lit _⟩
  | sub _ _ a b=>
    obtain ⟨_,u⟩:=a
    obtain ⟨_,v⟩:=b
    exact ⟨_,.sub u v⟩
  | @ramp n i f G t a=>
    have l:=t.multiplier (q i)
    have v:Tint n (fun p=>p i*G p q):=by
      by_cases hn:n=0
      · rw [show (fun p=>p i*G p q)=(fun _=>0) by funext p;rw [t.flat hn];grind]
        exact ⟨_,.lit _⟩
      obtain ⟨_,u⟩:=a
      exact ⟨_,(Paint.ramp i u).raise (by omega)⟩
    obtain ⟨_,r⟩:=v
    exact ⟨_,l.sum r⟩

theorem Paint.linear (h:Paint n f G) (p u v:ι→K) (c:K) :
    G p (fun i=>u i+c*v i)=G p u+c*G p v:=by
  induction h with
  | lit=>grind
  | sub _ _ a b=>simp only [a,b];grind
  | ramp i _ a=>simp only [a];grind

theorem Paint.along (h:Paint n f G) (p q:ι→K):
    Unary (fun _:K=>True) (fun x=>f (stroke p q x)):=by
  have a:Base (fun _:K=>True):=⟨trivial,trivial,fun _ _=>trivial,fun _ _=>trivial,fun _ _=>trivial⟩
  have b:=Sundial.unary a
  induction h with
  | lit=>exact Unary.const trivial
  | sub _ _ m l=>exact b.sub m l
  | ramp i _ l=>
    have e:Unary (fun _:K=>True) (fun x=>stroke p q x i):=by
      rw [show (fun x=>stroke p q x i)=(fun x=>p i*x-(0-q i)) by funext;unfold stroke;grind]
      exact b.sub (b.mul (Unary.const trivial) (Unary.variableZ a)) (Unary.const trivial)
    exact b.mul e l

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem Paint.limit (h:Paint n f G)
    (a:∀i,Follows A (fun n=>P n i) (p i)) (b:∀i,Follows A (fun n=>Q n i) (q i)):
    Follows A (fun n=>f (P n)) (f p) ∧ Follows A (fun n=>G (P n) (Q n)) (G p q):=by
  induction h with
  | lit c=>exact ⟨Follows.fixed A c,Follows.fixed A (0:K)⟩
  | sub _ _ u v=>exact ⟨u.1.sub v.1,u.2.sub v.2⟩
  | ramp i _ v=>exact ⟨(a i).prod v.1,Sundial.approaching ((b i).prod v.1) ((a i).prod v.2)⟩

theorem Paint.along_grad (h:Paint n f G) (p q:ι→K) (x:K) :
    Grad free (fun t=>f (stroke p q t)) x (G (stroke p q x) p):=by
  induction h with
  | lit c=>exact Grad.constants free x c
  | sub _ _ a b=>exact a.sub b
  | ramp i _ l=>
    have a:Grad free (fun t=>stroke p q t i) x (p i):=by
      have b:=((Grad.constants free x (p i)).prod (Grad.identity free x)).add (Grad.constants free x (q i))
      rw [show (0:K)*x+p i*1+0=p i by grind] at b
      exact b
    exact a.prod l

theorem Paint.live (cp:Supremum K) (h:Paint n f G) (u:f p≠f q):
    0<n ∧ ∃v w:ι→K,G w v≠0:=by
  have k:∃v w:ι→K,G w v≠0:=by
    apply Classical.byContradiction
    intro no
    let v:=fun i=>q i-p i
    have a:∀x:K,Grad free (fun t=>f (stroke v p t)) x 0:=by
      intro x
      have e:G (stroke v p x) v=0:=Classical.byContradiction (fun m=>no ⟨_,_,m⟩)
      exact e ▸ h.along_grad v p x
    have b:=Sundial.level_segment cp (show (0:K)<1 by grind) (fun x _=>a x)
    rw [show stroke v p 0=p by funext;unfold stroke;grind,
        show stroke v p 1=q by funext;unfold stroke v;grind] at b
    exact u b
  obtain ⟨v,w,l⟩:=k
  exact ⟨Nat.pos_of_ne_zero (fun e=>l (h.flat e _ _)),_,_,l⟩

end
end Aperture101.Motion
