import ApertureClear101
/- A minimal nonzero equation and its pseudo-division at a free pair. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}
variable {r s:K×K→K} {f g:K×K→K→K}

def Strict (S:K→Prop) (x y z:K) (n:Nat) :=
  ∀f:K×K→K→K,Degree (Coeff S) n f→f (x,y) z=0→∀u v,f u v=0

structure Lowest (S:K→Prop) (x y z:K) (n:Nat) (P:Form K) : Prop where
  legal : Defined S P
  root : P.at3 x y z=0
  less : Strict S x y z n
  bounded : Degree (Coeff S) (n+1) (row P)
  nonzero : ∃u v, row P u v≠0

theorem minimal (b:Base S) (h:Vanishing S x y z) :
    ∃n P, Lowest S x y z n P := by
  obtain ⟨f,a,p,q⟩:=h
  obtain ⟨m,k⟩:=a.poly b
  clear a
  induction m generalizing f with
  | zero =>
    rw [k.small rfl] at q
    obtain ⟨_,_,w⟩:=q
    exact False.elim (w rfl)
  | succ m ih =>
    by_cases d:Strict S x y z m
    · obtain ⟨P,h,rfl⟩:=k.presents b
      exact ⟨m,P,⟨h,p,d,k,q⟩⟩
    apply Classical.byContradiction
    intro no
    apply d
    intro g e r u v
    apply Classical.byContradiction
    exact fun w=>no (ih g r ⟨u,v,w⟩ e)

theorem Lowest.lead (h:Lowest S x y z n P) (b:Base S) (i:Free S [x,y]) :
    ∃r:K×K→K,Coeff S r ∧ r (x,y)≠0 ∧
    ∃f:K×K→K→K,Degree (Coeff S) n f ∧ ∀u v,row P u v=r u*v^n+f u v := by
  obtain ⟨r,p,f,g,t⟩:=h.bounded.last (coeff b)
  refine ⟨r,p,?_,f,g,t⟩
  intro no
  have e:=p.rigid b i no
  have a:row P (x,y) z=0:=h.root
  rw [t,e] at a
  have s:=h.less f g (by grind)
  obtain ⟨u,v,w⟩:=h.nonzero
  apply w
  rw [t,e,s]
  grind

def Divides (S:K→Prop) (x y:K) (P:Form K) (f:K×K→K→K) :=
  ∃r:K×K→K, Coeff S r ∧ r (x,y)≠0 ∧ ∃g:K×K→K→K,
    Presents S g ∧ ∀u v,r u*f u v=row P u v*g u v

theorem divided_zero (b:Base S) (e:∀u v,f u v=0) : Divides S x y P f :=
  ⟨_,.lit b.one,by grind,_,.lit b.zero,fun u v=>by rw [e];grind⟩

theorem Lowest.divide (h:Lowest S x y z n P) (b:Base S) (i:Free S [x,y])
    (q:Degree (Coeff S) m f) (w:f (x,y) z=0) : Divides S x y P f := by
  induction m generalizing f with
  | zero=>exact divided_zero b (h.less _ (q.more (by omega)) w)
  | succ m ih=>
    by_cases l:m<n
    · exact divided_zero b (h.less _ (q.more (by omega)) w)
    obtain ⟨r,p,a,g,j,t⟩:=h.lead b i
    obtain ⟨s,d,k,e,u⟩:=q.last (coeff b)
    have a₁:Degree (Coeff S) m (fun u v=>r u*k u v-s u*(g u v*v^(m-n))) :=
      (e.scale (coeff b) p).sub (((j.shift (m-n)).more (by omega)).scale (coeff b) d)
    have a₂:∀o v,r o*k o v-s o*(g o v*v^(m-n))=
        r o*f o v-row P o v*(s o*v^(m-n)) := by
      intro o v
      rw [u,t]
      have r₁ : v^m=v^n*v^(m-n):= by rw [← Semiring.pow_add,Nat.add_sub_of_le (by omega)]
      rw [r₁]
      grind
    have a₃:row P (x,y) z=0:=h.root
    have a₄:r (x,y)*k (x,y) z-s (x,y)*(g (x,y) z*z^(m-n))=0:=by rw [a₂,w,a₃];grind
    obtain ⟨c,pc,nc,T,pt,t₁⟩:=ih a₁ a₄
    refine ⟨_,pc.mul p,by grind,_,
      pt.add (pc.presents.mul (d.presents.mul (Presents.argz.power b (m-n)))) b,?_⟩
    intro o v
    have hh:=t₁ o v
    dsimp only at hh
    rw [a₂] at hh
    grind

theorem Lowest.divide_form (h:Lowest S x y z n P) (b:Base S) (i:Free S [x,y])
    (q:Defined S Q) (w:Q.at3 x y z=0) : Divides S x y P (row Q) := by
  obtain ⟨_,r⟩:=q.poly b
  exact h.divide b i r w
end
end Aperture101.Sundial
