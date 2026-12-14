import ApertureReed101
/- Calibrate three independent menus. Label-dependent scales may be arbitrarily large or small. -/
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

def safeguards (R η L ε δ:K) :=
  0<δ ∧ 2*δ≤1 ∧ (4*(2*R+1)+1)*δ≤η ∧ ε=δ*L

theorem safeguard (rp:0<R) (hp:0<η) (lp:0<Lw):
    ∃ε δ:K,0<ε ∧ ε<Lw ∧ safeguards R η Lw ε δ:=by
  obtain ⟨δ,p,h⟩:=scale_down (w:=4*(2*R+1)+1+2*η) (by grind) hp
  have s:=OrderedRing.mul_pos p rp
  have u:=OrderedRing.mul_pos p hp
  have q:2*δ≤1:=by apply Variation.drop_right hp;grind
  have j:=OrderedRing.mul_le_mul_of_nonneg_right q (Std.le_of_lt lp)
  exact ⟨δ*Lw,δ,OrderedRing.mul_pos p lp,by grind,p,q,by grind,rfl⟩

theorem change_scale {u f v:K} (dp:0<δ) (h:ε=δ*Lw) (lu:Lw≤u)
    (p:0<f) (b:Box ε (u-v)):
    Box (δ*(f*u)) (f*u-f*v):=by
  have a:=b.widen (show ε≤δ*u by rw [h];exact OrderedRing.mul_le_mul_of_nonneg_left lu (Std.le_of_lt dp))
  have q:=a.prod (show Box f f by unfold Box;grind)
  unfold Box at *
  grind

theorem fee {u u' v v' t t' c:K}
    (g:safeguards R η Lw ε δ)
    (vp:0<v)
    (m:Box (δ*u) (u-u')) (m':Box (δ*v) (v-v'))
    (cost:Box (2*R+1) t) (j:Box δ (t'-t))
    (eq:u=v*t) (k:c=v'*t'):
    Box (η*v') (c-u'):=by
  obtain ⟨p,half,price,_⟩:=g
  have a:=OrderedRing.mul_le_mul_of_nonneg_right half (Std.le_of_lt vp)
  have b:v≤2*v':=by unfold Box at m';grind
  have s:0<v':=by grind
  have h₁:=m'.prod cost
  have h₂:=j.prod (show Box v' v' by unfold Box;grind)
  have c₀:=OrderedRing.mul_le_mul_of_nonneg_left cost.2 (Std.le_of_lt vp)
  have c₁:=OrderedRing.mul_le_mul_of_nonneg_left (show u≤v*(2*R+1) by grind) (Std.le_of_lt p)
  have c₂:=OrderedRing.mul_le_mul_of_nonneg_left b (show 0≤δ*(2*R+1) by
    apply OrderedRing.mul_nonneg (Std.le_of_lt p);have:=cost.1;have:=cost.2;grind)
  have c₃:=OrderedRing.mul_le_mul_of_nonneg_right price (Std.le_of_lt s)
  unfold Box at *
  grind

def harmonizes (x a b c:V→K) (g h i:Quad V→K) (e:Quad V) :=
  a e.a*g e=c e.c*i e*(ratio dots x e-1) ∧
  b e.b*h e=c e.c*i e*ratio dots x e

theorem match_fees (c:safeguards R η Lw ε δ) (lp:0<Lw) (rp:0<R)
    (raw:Raw s t a b Z R) (m:e∈t) (d:Box (2*R) (ratio dots x e))
    (p:Box δ (ratio dots a e-ratio dots x e))
    (h:harmonizes x a₁ a₂ a₃ g₁ g₂ g₃ e)
    (p₁:0<a₁ e.a) (p₂:0<a₂ e.b) (p₃:0<a₃ e.c)
    (w₁:Lw≤g₁ e) (w₂:Lw≤g₂ e) (w₃:Lw≤g₃ e)
    {u v l:V→K} (o:Box ε (g₁ e-u e.a)) (q:Box ε (g₂ e-v e.b)) (r:Box ε (g₃ e-l e.c)):
    calibrated a (fun i=>a₃ i*l i) (fun i=>a₁ i*u i) (fun i=>a₂ i*v i) η e:=by
  have i₃:=OrderedRing.mul_pos p₃ (Std.lt_of_lt_of_le lp w₃)
  have c₀:=change_scale c.1 c.2.2.2 w₃ p₃ r
  have ha:Quad.b (α:=V) ≠ Quad.a:=by
    have : a e.a+1≤a e.b:=(raw.gp _ m _ m).1
    intro q; have:=congrFun q e; grind
  constructor
  · refine fee (t':=ratio dots a e-1) c i₃ (change_scale c.1 c.2.2.2 w₁ p₁ o) c₀
      (t:=ratio dots x e-1) (by unfold Box at *;grind) (by unfold Box at *;grind) h.1 ?_
    rw [unscaled_report raw.gp _ _ m,(revisit_eq raw.gr raw.gp raw.bx lp rp (.inl rfl) m).2]
    simp
  · refine fee c i₃ (change_scale c.1 c.2.2.2 w₂ p₂ q) c₀
      (d.widen (by grind)) p h.2 ?_
    rw [unscaled_report raw.gp _ _ m,(revisit_eq raw.gr raw.gp raw.bx lp rp (.inr rfl) m).2]
    simp only [if_neg ha];grind

end
end Aperture101.Glint
