import ApertureChorus101
/- Each of the three weights may be forecast from its own pencil separately. -/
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

structure Notated (t:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K) (h k:Nat) (δ:K)
    (g:Quad V→K):Prop where
  score : ∃M:Nat→Quad V→K, Markers t q w h k M ∧ Guided t k δ M g

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Notated.sub (u:Notated t q w h k δ g) (i:v⊆t) : Notated v q w h k δ g:=by
  obtain ⟨M,a,b⟩:=u.score
  exact ⟨M,fun _ hi z=>(a _ hi z).sub i,fun _ m=>b _ (i m)⟩

def unrelated (V:Type) (R Lw T:K) (D Q h k N:Nat) (δ:K) :=
    ∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t v:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
      {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K},
      Spray A R H D I t x y w X Y W → N<t.length → v.Sublist t →
      Scales v x a₁ a₂ a₃ Lw T g₁ g₂ g₃ →
      Notated v Quad.a w h k δ g₁ → Notated v Quad.b w h k δ g₂ →
      Notated v Quad.c w h k δ g₃ → Q*v.length<t.length

theorem concerto (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0<R) (lp:0<Lw) (T:K) (D Q h k:Nat) (d:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧ unrelated V R Lw T D Q h k N δ:=by
  have dq:=Nat.mul_pos d q
  have ps:0<pane (D*Q):=by unfold pane;omega
  have bp:0<budget k:=by unfold budget;repeat apply Nat.mul_pos <;> try omega
  obtain ⟨J,jp,f⟩:=cg.weighted bar cp (pane (D*Q)) (budget k) ps bp
  obtain ⟨η,u,z⟩:=f R rp
  obtain ⟨ε,δ,i,o,safe⟩:=safeguard rp u lp
  obtain ⟨N,m,b,c⟩:=conference (T:=R) cg cp i o (D*Q) J k h T
  refine ⟨N^2,m,b,?_⟩
  intro A I H t v x y w X Y W a₁ a₂ a₃ g₁ g₂ g₃ s n r sc p q h
  obtain ⟨S,α,β,Z,raw,den,sr,ox⟩:=s.peep safe.1
  have low:N≤S.length:=by
    apply Nat.le_of_not_gt
    intro no
    have := Nat.pow_le_pow_left (Nat.le_of_lt no) 2
    have := (sides raw.gr).2.2
    omega
  apply Nat.lt_of_not_ge
  intro bad
  have dd:S.length^2≤D*Q*v.length:=by
    rw [Nat.mul_assoc]
    exact Nat.le_trans den (Nat.mul_le_mul_left D bad)
  obtain ⟨M₁,r₁,o₁⟩:=p.score
  obtain ⟨M₂,r₂,o₂⟩:=q.score
  obtain ⟨M₃,r₃,o₃⟩:=h.score
  obtain ⟨U,F,_,sub,raw',a,e,m₁,m₂,m₃⟩:=c (raw.restrict r) (sr.sub r.subset) dd low
    r₁ r₂ r₃ o₁ o₂ o₃ sc.alpha sc.beta sc.gamma
  have zero:0<F.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le
    (Nat.pow_pos (Nat.lt_of_lt_of_le jp a)) e)
  have st:=sub.trans r
  exact chorus safe lp rp raw' zero (fun _ i=>ephemeris s (st.subset i))
    (fun _ i=>ox _ (st.subset i)) (sc.sub sub.subset) m₁ m₂ m₃
    (z a (by rw [←Nat.pow_two];exact e) raw'.gr raw'.th raw'.sh raw'.gp raw'.bx)

end
end Aperture101.Glint
