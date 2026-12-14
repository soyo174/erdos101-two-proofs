import PaletteRoot101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}

open Array101.Palette
open Array101.Palette.Scale
open Array101.Palette.Scale.Tile (Ledger levy)
variable {B : Type} {table : Book V (Quad V) B} {L : List B} {S : List V}
  {C D h l : Nat}

/-- The crossing diameter of an integer-stamp square scales linearly.
No role count of a row is weighted by a degree. -/
theorem diameter (thin : ThinLines s (point x y))
    (ok : ∀f∈P, AtMark s t x y Z (A:K) H f) (ep : e∈P) (fp : f∈P)
    (pa : 0<A) (pk : 0<k)
    (near : Near k (post s t x y Z e) (post s t x y Z f)) :
    Radar.dist s x y Z e f ≤ budget A H*k := by
  have top := ok e ep
  have a := top.size
  have eq : (shell A:K) = 4*(A:K)+1 := by
    unfold shell
    rw [Semiring.natCast_add,Semiring.natCast_mul];grind
  obtain ⟨r,pr,load,p⟩ := buffer thin top ok ep pa (show 0<shell A by unfold shell;omega) k
  rw [eq] at load
  have l : attends f f.a := .inl rfl
  have r' : attends f f.b := .inr (.inl rfl)
  have gap := ((ok _ fp).gaps (ok _ fp).mark).1
  have y₀ := p f fp near f.a l
  have y₁ := p f fp near f.b r'
  have ax := top.box _ (incident_mem top.graph (ok _ fp).mark l)
  unfold residual at y₀ y₁
  rw [top.shines _ (ok _ fp).mark _ l] at y₀
  rw [top.shines _ (ok _ fp).mark _ r'] at y₁
  refine Nat.le_trans ((cell top.graph.nv).length_le_of_subset ?_)
    (Nat.le_trans load (save pk _ _))
  intro i hi
  obtain ⟨m,w⟩ := mem.mp hi
  have b := shade a pr (Z e) (Z f) (x f.a) (x f.b) (x i)
    gap ax (top.box _ m) y₀ y₁
  refine mem.mpr ⟨m,?_⟩
  unfold Radar.meets Radar.val at w
  unfold Box at b
  unfold residual Radar.val rad
  grind

def order (A H D : Nat) := 6 + D + 2*D*D + 2*D*budget A H +
    levy (budget A H) * levy (budget A H)

def unit (C D : Nat) := 24*C*D

theorem tall_enough (c : 6≤C) (dp : 0<D) (pd : 2*D*D≤C) (h₀ : unit C D ≤ h) :
    ∃l:Nat, 0<l ∧ 24*C*l*D ≤ h ∧ D*h ≤ width C l 0 ∧ width C l 0 ≤ C*C*h ∧ h<unit C D*(l+1) := by
  let l := h / unit C D
  have u0 : 0<unit C D := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) dp
  have lp : 0<l := (Nat.le_div_iff_mul_le u0).mpr (by rw [Nat.one_mul];exact h₀)
  have lo : unit C D * l ≤ h := Nat.mul_div_le _ _
  have hi : h < unit C D * (l+1) := Nat.lt_mul_div_succ _ u0
  have eq : width C l 0 = C*C*(24*C*l) := by
    unfold Scale.width Scale.wide Scale.bank Scale.level
    rw [Nat.pow_zero,Nat.mul_one]
    ac_rfl
  have price : 24*C*l*D ≤ h := by
    rw [show 24*C*l*D=unit C D*l by unfold unit;ac_rfl]
    exact lo
  refine ⟨l,lp,price,?_,?_,hi⟩
  · have b := Nat.le_trans (Nat.le_of_lt hi) (Nat.mul_le_mul_left _ (by omega : l+1≤2*l))
    have bd := Nat.mul_le_mul_left D b
    rw [show D*(unit C D*(2*l)) = (2*D*D)*(24*C*l) by unfold unit;ac_rfl] at bd
    rw [eq]
    exact Nat.le_trans bd (Nat.mul_le_mul_right _
      (Nat.le_trans pd (Nat.le_mul_of_pos_left _ (by omega))))
  · rw [eq]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_mul_of_pos_right _ dp) price)

structure Boards (s : List V) (t : List (Quad V)) (x y : V → K) (Z : Quad V → K × K)
    (table : Book V (Quad V) B) (L : List B) (S : List V) (A H D h : Nat) : Prop where
  aperture : 0<A
  scale : 0<D
  clean : (L.flatMap table.rows).Nodup
  sizes : ∀u∈L, h ≤ D*(table.sh u).length ∧ (table.sh u).length ≤ D*h
  active : ∀u∈L,table.sh u ⊆ S
  slots : ∀e∈L.flatMap table.rows, e.a∈table.labels e ∧ e.b∈table.labels e
  den : table.D ≤ D
  ample : S.length*S.length ≤ D*(L.flatMap table.rows).length
  thin : ThinLines s (point x y)
  mark : ∀e∈L.flatMap table.rows, AtMark s t x y Z (A:K) H e
  whole : ∀e∈L.flatMap table.rows, ∀f∈L.flatMap table.rows,
    Near (D*S.length) (post s t x y Z e) (post s t x y Z f)
  small : ∀u∈L, ∀e∈table.rows u, ∀f∈table.rows u,
    Near h (post s t x y Z e) (post s t x y Z f)

theorem Boards.fit_all (p : Boards s t x y Z table L S A H D h)
    (small : unit (order A H D) D ≤ h)
    (high : zeta (order A H D) ≤ table.z)
    (large : stars (order A H D) + order A H D * order A H D * h ≤ S.length) :
    ∃l, Cover s t x y Z table L S (order A H D) A H l := by
  let C := order A H D
  have c : 6≤C := by unfold C order;omega
  have dp := p.scale
  have d : D≤C := by unfold C order;omega
  have bd : 2*D*D≤C := by unfold C order;omega
  have long : 2*D*budget A H ≤ C := by unfold C order;omega
  have paid : levy (budget A H)*levy (budget A H) ≤ C := by unfold C order;omega
  change stars C + C*C*h ≤ S.length at large
  obtain ⟨l,lp,lo,cap,ceil,lo₀⟩ := tall_enough c dp bd small
  have pos₀ : 0<S.length := by have := Scale.pos c;omega
  have pos₁ : 0<h := Nat.lt_of_lt_of_le (Nat.mul_pos
    (Nat.mul_pos (by decide) (show 0<C by omega)) dp) small
  refine ⟨l,c,lp,high,Nat.le_trans p.den d,p.aperture,paid,(by change stars C≤_;omega),
    Nat.le_trans ceil (by omega),Nat.le_trans p.ample (Nat.mul_le_mul_right _ d),
    p.clean,?_,p.active,p.slots,p.thin,p.mark,?_,?_⟩
  · intro u m
    have ix := p.sizes u m
    rw [Nat.mul_comm (D) _] at ix
    simp only [Scale.width,Scale.level,Nat.pow_zero,Nat.mul_one] at cap
    exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans lo ix.1) dp,Nat.le_trans ix.2 cap⟩
  · intro e he f hf
    have fee := diameter p.thin p.mark he hf p.aperture
      (Nat.mul_pos p.scale pos₀) (p.whole e he f hf)
    refine Nat.le_trans (Nat.mul_le_mul_left 2 fee) ?_
    rw [show 2*(budget A H*(D*S.length)) = 2*D*budget A H*S.length by ac_rfl]
    exact Nat.mul_le_mul_right _ long
  · intro u m e he f hf
    have fee := diameter p.thin p.mark (List.mem_flatMap.mpr ⟨u,m,he⟩)
      (List.mem_flatMap.mpr ⟨u,m,hf⟩) p.aperture pos₁ (p.small u m e he f hf)
    have high₀ := Nat.mul_le_mul_left (budget A H) (Nat.le_trans (Nat.le_of_lt lo₀)
      (Nat.mul_le_mul_left _ (by omega : l+1 ≤ 2*l)))
    rw [show budget A H*(unit C D*(2*l))=(2*D*budget A H)*(24*C*l)
      by unfold unit;ac_rfl] at high₀
    have eq : Scale.width C l 0 = C*C*(24*C*l) := by
      unfold Scale.width Scale.wide Scale.bank Scale.level
      rw [Nat.pow_zero,Nat.mul_one]
      ac_rfl
    rw [eq]
    exact Nat.le_trans fee (Nat.le_trans high₀ (Nat.mul_le_mul_right _
      (Nat.le_trans long (Nat.le_mul_of_pos_left _ (by omega)))))

/-- Only D, A and H enter the exception and positive-density costs.
First choose these constants, then the template length scale h as large
as needed, finally the mother size. The same U and Y serve all tests. -/
theorem Boards.supply (p : Boards s t x y Z table L S A H D h)
    (small : unit (order A H D) D ≤ h)
    (high : zeta (order A H D) ≤ table.z)
    (large : stars (order A H D) + order A H D * order A H D * h ≤ S.length) :
    ∃U : List (Quad V), U.Sublist (L.flatMap table.rows) ∧
      S.length*S.length < rate (order A H D)*U.length ∧
      ∃Y : Tree table {e // e∈U}, ∀m∈U, ∃e, m∈table.rows (Y.host e) := by
  obtain ⟨_,q⟩ := p.fit_all small high large
  exact q.realize

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.diameter
#print axioms Aperture101.Burst.Meter.Boards.supply