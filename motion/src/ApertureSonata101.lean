import ApertureConcerto101
/- Three unrelated real bivariate polynomials, one per mark-pencil, robust and unbounded in coefficient height. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

variable {q':Quad V→V} {P₂:K→K→K} {p₀:K×K}
    {L₀ L₁':V→List (K×K)} {ℓ:List (K×K)}

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

def Tuned (t:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K) (d k:Nat) (δ:K)
    (g:Quad V→K) :=
  ∃M:Nat→Quad V→K,(∀i<k,Rowwise t q w d (M i)) ∧ ∀e∈t, fitting k δ (fun i=>M i e) (g e)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Tuned.sub (u:Tuned t q w d k δ g) (i:v⊆t) : Tuned v q w d k δ g:=by
  obtain ⟨M,a,b⟩:=u
  exact ⟨M,fun _ hi=>(a _ hi).restrict i,fun _ m=>b _ (i m)⟩

theorem tune (cp:Supremum K) (dp:0<δ) (r:Tuned v q w d k δ g)
    (u:v.Sublist t) (p:0<t.length) (n:t.Nodup)
    (b:∀y:List (Quad V), y.Sublist t→y⊆v→Notated y q w (allowance d) k δ g→
      (k+1)*Q*y.length≤t.length):
    Q*v.length<t.length:=by
  obtain ⟨M,a,h⟩:=r
  apply divide (P:=fun j e=>Leading k (fun i=>M i e) j) u p n
  · intro e m
    obtain ⟨j,i,q,_⟩:=h e m
    obtain ⟨j,p⟩:=headroom (u₀:=fun j=>M j e) (k:=k) ⟨j,i,q⟩
    exact ⟨j,p.1,p⟩
  intro i m s e q r
  have nz:∀f∈s,M i f≠0:=fun _ a=>(r _ a).2.1
  exact b s e q ⟨_,normalize_cuts cp m (fun _ h=>(a _ h).restrict q) nz,
    fun _ i=>⟨norm_row (r _ i),leading_fit (r _ i) (h _ (q i)) dp⟩⟩

theorem sonata (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0<R) (lp:0<Lw) (T:K) (D Q d k:Nat) (d₀:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t v:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
      {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K},
      Spray A R H D I t x y w X Y W → N<t.length → v.Sublist t →
      Scales v x a₁ a₂ a₃ Lw T g₁ g₂ g₃ →
      Tuned v Quad.a w d k δ g₁ → Tuned v Quad.b w d k δ g₂ →
      Tuned v Quad.c w d k δ g₃ → Q*v.length<t.length:=by
  obtain ⟨N,δ,p,z⟩:=concerto cg bar cp rp lp T D ((k+1)*((k+1)*((k+1)*Q))) (allowance d)
    k d₀ (by repeat apply Nat.mul_pos <;> try omega)
  refine ⟨N,δ,p,?_⟩
  intro A I H t v x y w X Y W a₁ a₂ a₃ g₁ g₂ g₃ s n r sc u v' h
  have t₀:0<t.length:=by omega
  apply tune cp p u r t₀ s.sample.nd
  intro l e j r₁
  apply Nat.le_of_lt
  apply tune cp p (v'.sub j) e t₀ s.sample.nd
  intro m f y r₂
  apply Nat.le_of_lt
  apply tune cp p (h.sub (List.Subset.trans y j)) f t₀ s.sample.nd
  intro b g o r₃
  have L:=List.Subset.trans o y
  exact Nat.le_of_lt (z s n g (sc.sub (List.Subset.trans L j)) (r₁.sub L) (r₂.sub o) r₃)

end
end Aperture101.Glint
