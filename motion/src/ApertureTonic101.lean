import ApertureTurnstile101
/- A uniform nonconcentration certificate on all small children, with no exceptional coefficient fibres. -/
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

variable {G₀:Nat→K→K→K}
def footprint (x:V→K) (w:Quad V→K×K) (k:Nat) (δ:K)
    (G:Nat→K→K→K) (e:Quad V) :=
  ∃i<k,Box (δ*magnitude (readout w G i e))
    (stripe k (fun j=>readout w G j e) (ratio dots x e))

def active (k d:Nat) (G:Nat→K→K→K):=
  (∀i<k,ScreenPoly K d (G i)) ∧ ∃i<k,liveCurve (G i)

def escape (x:V→K) (w:Quad V→K×K) (t:List (Quad V)) (k d Q:Nat) (δ:K) :=
  ∀G:Nat→K→K→K,active k d G → Q*count t (footprint x w k δ G)<t.length

theorem weak_test (dp:0<δ) (u:footprint x w k δ G₀ e) (i:j₀<k):
    forecast_error x k δ (readout w G₀) e ∨ onCurve (G₀ j₀) w e:=by
  obtain ⟨j,h,g⟩:=u
  by_cases m:readout w G₀ j e≠0
  · exact .inl ⟨j,h,m,g⟩
  by_cases y:readout w G₀ j₀ e=0
  · exact .inr y
  left
  refine ⟨j₀,i,y,?_⟩
  apply g.widen
  rw [show readout w G₀ j e=0 from not_not.mp m]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (Std.le_of_lt dp)
  unfold magnitude
  split <;> split <;> grind

theorem spread_out (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (rp:0<R) (D Q k d:Nat) (d₀:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K},
      Spray A R H D I t x y w X Y W → N<t.length →
      edgeLimit (2*Q) d D*edgeLimit (2*Q) d D≤I →
      escape x w t k d Q δ:=by
  obtain ⟨N,δ,u,g⟩:=anti_locus cg bar cp R rp D (2*Q) k d d₀ (by omega)
  refine ⟨N,δ,u,?_⟩
  intro A I H t x y w X Y W p n z G h
  obtain ⟨f,j,m,v⟩:=h
  have a:=g p n f
  have b:= anti_curve p (by omega) z (f j m) v
  have l:=Radar.count_union (p:=footprint x w k δ G)
    (q:=forecast_error x k δ (readout w G)) (w:=onCurve (G j) w) t
    (fun _ _ r=>weak_test u r m)
  have d':=Nat.mul_le_mul_left Q l
  rw [Nat.mul_add] at d'
  rw [Nat.mul_assoc] at a b
  change Q*count t (footprint x w k δ G)≤Q*count t (forecast_error x k δ (readout w G))+
    Q*count t (onCurve (G j) w) at d'
  omega

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Spray.trim (p:Spray A R H D I t x y w X Y W) (u:J≤I) :
    Spray A R H D J t x y w X Y W :=
  ⟨p.sample,p.rows,p.normal,p.native_chart,fun z=>Nat.le_trans
    (Nat.mul_le_mul_right _ u) (p.thin z)⟩

theorem table (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0<R) (g:Flow V R D H) :
    ∃J:Nat,0<J ∧ ∀Q k d:Nat,0<Q→∃δ:K,0<δ ∧
      ∀I N:Nat,∃t:List (Quad V),∃ x y w X Y W,
        N<t.length ∧ Spray free R H J I t x y w X Y W ∧ escape x w t k d Q δ :=by
  obtain ⟨J,p,h⟩:=spray cp g
  refine ⟨J,p,?_⟩
  intro Q k d q
  obtain ⟨z,δ,l,v⟩:=spread_out cg bar cp R rp J Q k d p q
  refine ⟨δ,l,?_⟩
  intro I N
  let L:=edgeLimit (2*Q) d J
  obtain ⟨t,x,y,w,X,Y,W,j,b⟩:=h (I+L*L+1) (N+z) (by omega)
  exact ⟨_,_,_,_,_,_,_,by omega,b.trim (by omega),v b (by omega) (by unfold L at *;omega)⟩

end
end Aperture101.Glint
