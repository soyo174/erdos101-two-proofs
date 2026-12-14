import ApertureBeaconSynchronize101
/- A normalized template defines a form over its scalar subfield on the mother space. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

variable {G₀:(V→K)→Prop} {J₀:V→V→K} {s₀:List V} {Z₀:V→K} {π:Trace.Map S}

def Tint (D:(V→K)→Prop) (S:K→Prop) (s:List V) (Z:V→K) (f:V→K) : Prop :=
  D f ∧ ∀p∈s,S (Z p*f p)

def Ray (S:K→Prop) (G₀:(V→K)→Prop) (p:V) (c:K) : Prop :=
  c≠0 ∧ ∀f,G₀ f→S (c*f p)

def Color (S:K→Prop) (G₀:(V→K)→Prop) (p:V) : Prop := ∃c,Ray S G₀ p c

theorem synthesize (d:Space D) (o:D (fun _=>1)) (c:∀q∈u,D (L q)) (f:V→K) :
    D (value u L f):=by
  induction u with
  | nil=>
    have e:value [] L f=(fun _ :V=>(0:K)*1):=by funext;change (0:K)=0*1;grind only
    rw [e]; exact d.mul o _
  | cons p u ih=>
    have e:value (p::u) L f=(fun i=>value u L f i-((0:K)-f p)*L p i):=by
      funext i;rw [value_cons];grind only
    rw [e]
    exact d.erase (ih (fun q m=>c _ (List.mem_cons_of_mem _ m))) (c _ List.mem_cons_self) _

theorem value_tint (b:Base S) (z:∀q∈u,S (x*L q p)) (a:∀q∈u,S (f q)) :
    S (x*value u L f p):=by
  induction u with
  | nil=>
    change S (x*0)
    rw [Semiring.mul_zero];exact b.zero
  | cons q u ih=>
    rw [value_cons,Semiring.left_distrib,←Semiring.mul_assoc]
    exact b.add (b.mul (z _ List.mem_cons_self) (a _ List.mem_cons_self))
      (ih (fun i m=>z _ (List.mem_cons_of_mem _ m)) (fun i m=>a _ (List.mem_cons_of_mem _ m)))

theorem value_cut (π:Trace.Map S) (z:∀q∈u,S (x*L q p)) (f:V→K) :
    x*value u L (fun q=>π.get (f q)) p=π.get (x*value u L f p):=by
  induction u with
  | nil=>
    change x*(0:K)=π.get (x*0)
    rw [Semiring.mul_zero,π.zero]
  | cons q u ih=>
    rw [value_cons,value_cons,Semiring.left_distrib,Semiring.left_distrib,
      ←Semiring.mul_assoc,←Semiring.mul_assoc x (L q p) (f q),π.add,π.mul (z _ List.mem_cons_self),
      ih (fun i m=>z _ (List.mem_cons_of_mem _ m))]

theorem value_scale (n:x≠0) (z:∀q∈u,L q p=x⁻¹*J₀ q p) (f:V→K) :
    x*value u L f p=value u J₀ f p:=by
  induction u with
  | nil=>exact Semiring.mul_zero _
  | cons q u ih=>
    rw [value_cons,value_cons,Semiring.left_distrib,z _ List.mem_cons_self,
      ih (fun i m=>z _ (List.mem_cons_of_mem _ m))]
    have :=Field.mul_inv_cancel n
    grind only

theorem tint_cols (a:Sheet s t X Z D l n) (r:Image s t X l Z u L)
    (w:∀x∈l,S x) :
    ∃P:V→V→K,∀q∈u,Tint D S s Z (P q) ∧ ∀p∈s,P q p=(Z p)⁻¹*L q p:=by
  apply Classical.axiomOfChoice (β:=fun _ :V=>V→K) (r:=fun q P=>q∈u→Tint D S s Z P ∧ ∀p∈s,P p=(Z p)⁻¹*L q p)
  intro q
  by_cases m:q∈u
  · obtain ⟨g,c,e⟩:=a.extend (r.columns q m)
    refine ⟨g,fun _=>⟨⟨c,?_⟩,e⟩⟩
    intro p h
    rw [e _ h,←Semiring.mul_assoc,Field.mul_inv_cancel (r.nonzero p),Semiring.one_mul]
    exact w _ (r.price q m p h)
  exact ⟨fun _=>0,fun z=>False.elim (m z)⟩


def Repro (D G₀:(V→K)→Prop) (S:K→Prop) (s₀:List V) : Prop :=
  ∀f,D f→∀π:Trace.Map S,(∀x,S (π.get x))→
    ∃g,G₀ g ∧ ∀p∈s₀,∀c,Ray S G₀ p c→c*g p=π.get (c*f p)

theorem Sheet.replay (a:Sheet s t X Z D l n) (d:Space D) (o:D (fun _=>1))
    (k:Key D s₀ s) (b:Base S) (w:∀x∈l,S x) : Repro D (Tint D S s Z) S s₀:=by
  obtain ⟨u,L,_,r⟩:=a.fit s (List.Subset.refl _) (fun _ _ h=>h)
  obtain ⟨P,h⟩:=tint_cols a r w
  have r₀:∀q∈u,D (P q):=fun q m=>(h _ m).1.1
  intro f m π ps
  let v:=fun q=>Z q*f q
  have j:=synthesize d o r₀ v
  have e:∀p∈s,value u P v p=f p:=by
    intro p i
    have eq:=value_scale (L:=P) (J₀:=L) (p:=p) (u:=u) (r.nonzero p)
      (fun q m=>(h q m).2 p i) v
    have k₀:value u L v p=Z p*f p:=(r.iff f).mp (a.restrict m) _ i
    have nz:=r.nonzero p
    grind only
  have y:=k _ (d.erase j m 1) (fun p i=>by rw [e _ i];grind only)
  let v₀:=fun q=>π.get (v q)
  refine ⟨value u P v₀,⟨synthesize d o r₀ _,?_⟩,?_⟩
  · intro p i
    exact value_tint b (fun q m=>(h _ m).1.2 p i) (fun _ _=>ps _)
  · intro p i c r
    have e₀:value u P v p=f p:=by have c₀:=y p i;grind only
    rw [←e₀]
    exact value_cut π (fun q e=>r.2 _ (h _ e).1) v
end Beacon
end
end Aperture101.Motion
