import AperturePort101
/- Linear field of definition from the marked directions and three anchoring coordinates. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Parallel
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

def Settled (σ:List V) (E:List (Quad V)) (X Y:V→K) (W:Quad V→K×K):Prop:=
  ∀{U₁ U₂:V→K} {ν:Quad V→K},Redraw E W U₁ U₂ ν→homothety σ X Y U₁ U₂

def normal (X:V→K) (p:V) (u:K) (i:V):K:=(X i-X p)*u
def origin (X Y:V→K) (W:Quad V→K×K) (p:V) (u:K) (e:Quad V):K:=
  ((W e).2+(W e).1*X p-Y p)*u

variable [LE K]
theorem normalize (r:Raw σ E X Y W R) (p₀:V) (u:K):
    Redraw E W (normal X p₀ u) (normal Y p₀ u) (origin X Y W p₀ u):=by
  intro e he i
  have t:=r.sh _ he _ (chosen i e)
  unfold normal origin
  rw [t];grind

omit [LE K] in
theorem project_redraw (g:Redraw E W U₁ U₂ ν) (p:Trace.Map S)
    (h:∀e∈E,S (W e).1):
    Redraw E W (fun i=>p.get (U₁ i)) (fun i=>p.get (U₂ i)) (fun e=>p.get (ν e)):=by
  intro e he i
  dsimp only
  rw [g _ he i,p.add,p.mul (h _ he)]

theorem origin_known (r:Raw σ E X Y W R) (b:Base S)
    (h:∀e∈E,S (W e).1) (v:∀i∈σ,S (normal X p₀ u i)∧S (normal Y p₀ u i)):
    ∀e∈E,S (origin X Y W p₀ u e):=by
  intro e he
  have q:=normalize r p₀ u e he .A
  have t:=v _ (designate r.gr .A e he)
  have d:=b.sub t.2 (b.mul (h _ he) t.1)
  rw [q] at d
  have l:∀a b:K,a+b-a=b:=by intros;grind
  rwa [l] at d

theorem Settled.from_slopes {p q:V} (r:Raw σ E X Y W R)
    (a:Settled σ E X Y W) (b:Base S) (h:∀e∈E,S (W e).1)
    (u:p∈σ) (v:q∈σ) (ne:X q≠X p):
    let t:=(X q-X p)⁻¹
    (∀i∈σ,S (normal X p t i)∧S (normal Y p t i)) ∧ ∀e∈E,S (origin X Y W p t e):=by
  intro t
  suffices z:∀i∈σ,S (normal X p t i)∧S (normal Y p t i) from ⟨z,origin_known r b h z⟩
  obtain ⟨f,g,l⟩:=Trace.project b (Ne.symm Field.zero_ne_one)
  obtain ⟨α,β,γ,k⟩:=a (project_redraw (normalize r p t) f h)
  dsimp only at k
  have p₁:=k p u
  have p₂:normal X p t p=0:=by unfold normal;grind
  have p₃:normal Y p t p=0:=by unfold normal;grind
  have q₁:normal X p t q=1:=Field.mul_inv_cancel (by grind)
  have q₂:=(k q v).1
  rw [p₂,p₃,f.zero] at p₁
  rw [q₁,l] at q₂
  have lt:(X q-X p)*α=1:=by grind only
  have z:t=α:=by
    have i:(X q-X p)*t=1:=q₁
    grind only
  intro i hi
  obtain ⟨x,y⟩:=k i hi
  have hx:normal X p t i=f.get (normal X p t i):=by
    rw [x];unfold normal;rw [z];grind only
  have hy:normal Y p t i=f.get (normal Y p t i):=by
    rw [y];unfold normal;rw [z];grind only
  exact ⟨hx.symm ▸ g _,hy.symm ▸ g _⟩

theorem Settled.anchored {p q:V} (r:Raw σ E X Y W R) (a:Settled σ E X Y W)
    (b:Base S) (h:∀e∈E,S (W e).1) (u:p∈σ) (v:q∈σ) (ne:X q≠X p)
    (sx:S (X p)) (sy:S (Y p)) (tx:S (X q)):
    (∀i∈σ,S (X i) ∧ S (Y i)) ∧ ∀e∈E,S (W e).2:=by
  have z:=a.from_slopes r b h u v ne
  have c:=Field.mul_inv_cancel (show X q-X p≠0 by grind)
  have k (A:V→K) (i:V) (o:S (A p)) (f:S (normal A p (X q-X p)⁻¹ i)):S (A i):=by
    have w:(X q-X p)*normal A p (X q-X p)⁻¹ i+A p=A i:=by
      unfold normal;grind
    rw [← w]
    exact b.add (b.mul (b.sub tx sx) f) o
  have y:∀i∈σ,S (X i) ∧ S (Y i):=fun i l=>⟨k _ _ sx (z.1 i l).1,k _ _ sy (z.1 i l).2⟩
  refine ⟨y,?_⟩
  intro e he
  have i:=y _ (designate r.gr .A e he)
  have w:=b.sub i.2 (b.mul (h e he) i.1)
  rw [r.sh e he _ (chosen .A e),show ∀a b:K,a+b-a=b from by intros;grind] at w
  exact w

variable [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem settled (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) {d:Nat} (dp:0<d) (J:Nat):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y:V→K}
      {W:Quad V→K×K},N≤σ.length→Raw σ E X Y W R→Strong σ E J→
      σ.length^2≤d*E.length→Settled σ E X Y W:=by
  obtain ⟨N,p,a⟩:=rigid law cg bar cp rp dp J
  refine ⟨N,p,?_⟩
  intro σ E X Y W n r j t U₁ U₂ ν h
  exact a n r j t h
end Parallel
end
end Aperture101.Motion
