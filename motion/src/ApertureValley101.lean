import AperturePool101
/- Jointly generic real five-coordinate rows and exclusion of all countably many projective witnesses. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}

variable {M:Motor K}
structure Tests (V K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Prop where
  law:NoCode V K
  cg:Cages V K
  bar:Barrier V K
  cp:Supremum K

variable {r:Tests V K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem chart_links (g:FrameGraph s t (point X Y)) (h:i₀≠j₀):
    Net.Links s t (name i₀) (name j₀):=
  ⟨designate g _,designate g _,fun _ a _ b=>role_unique g h a b⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem star_bill (g:FrameGraph s t (point X Y)) (u:V→Prop):
    count t (fun e=>u (name .A e))≤count s u*s.length:=by
  change (Net.part t (fun e=>u (name .A e))).length≤(Net.part s u).length*s.length
  rw [←Net.prod_len]
  have j:=chart_links g (show Role.A≠.B by simp)
  apply Net.fit (f:=fun e=>(name .A e,name .B e)) (Net.cell g.nd)
  · intro i w
    obtain ⟨p,m⟩:=Net.mem.mp w
    exact Net.pair_iff.mpr ⟨Net.mem.mpr ⟨j.left _ p,m⟩,j.right _ p⟩
  intro i a k b c
  exact j.inj _ (Net.mem.mp a).1 _ (Net.mem.mp b).1 (Prod.mk.inj c).1 (Prod.mk.inj c).2

namespace Clear

theorem loose (h:Clear A R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J) (g:Library S):
    Fog free A.t A.pay (fun e=>¬Untied S (A.base5 e)):=by
  apply Fog.loose g (k:=5) (fun _=>rfl)
  intro n F u q p
  obtain ⟨N,_,δ,dp,hb⟩:=five r.law r.cg r.bar r.cp (by grind : 0≤R) jp p 0 u
  refine ⟨fun m e=>Box δ (script n F (row5 0 (A.x m) (A.w m) e)),
    free.tails ⟨N,?_⟩,?_⟩
  · intro m v
    exact Nat.le_of_lt (hb (Nat.le_trans v (Nat.le_of_lt (h.big m)))
      (h.raw m) (h.strong m) (h.height m))
  intro e j b
  have c:=(h.ray5 r.cp j).scripted (G:=fun _=>F) (F:=F) (n:=n)
    (fun _ _=>Follows.fixed free _)
  rw [b] at c
  apply free.more (c δ dp)
  intro m a
  simpa only [show ∀z:K,z-0=z by intros;grind] using a

theorem one_motor (h:Clear A R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (ep:0<ε) (M:Motor K):
    Fog free A.t A.pay (fun e=>Pinned M (A.hit .A e)):=by
  intro q p
  obtain ⟨N,_,δ,dp,hb⟩:=Array101.Reed.transfer r.law r.cg r.bar r.cp R J q H ε rp jp p ep M
  let P:=fun n i=>Box δ (A.u n i-M.X (A.x n i) (A.y n i)) ∧
    Box δ (A.v n i-M.Y (A.x n i) (A.y n i))
  refine ⟨fun n e=>P n (name .A e),free.tails ⟨N,?_⟩,?_⟩
  · intro n a
    have g:=hb (Nat.le_trans a (Nat.le_of_lt (h.big n))) (h.raw n) (h.strong n)
      (h.height n) (h.rate n) (h.small n) (h.away n)
    unfold Album.pay
    rw [Nat.pow_two]
    refine Nat.le_trans (Nat.mul_le_mul_left q (star_bill (h.raw n).gr (P n))) ?_
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt g)
  intro e j a
  obtain ⟨x,y,u,v⟩:=h.label r.cp (h.visits j .A)
  have l:=follows_add ((Follows.fixed free M.i).prod x) ((Follows.fixed free M.j).prod y)
  have b:=u.sub (follows_add (follows_add (follows_add (Follows.fixed free M.p)
    ((Follows.fixed free M.a).prod x)) ((Follows.fixed free M.b).prod y)) (l.prod x))
  have c:=v.sub (follows_add (follows_add (follows_add (Follows.fixed free M.q)
    ((Follows.fixed free M.c).prod x)) ((Follows.fixed free M.d).prod y)) (l.prod y))
  let i:=atSlot .A e
  have e₁:(A.pt i).u-M.X (A.pt i).x (A.pt i).y=0:=by rw [show (A.pt i).u=M.X (A.pt i).x (A.pt i).y from a.1];grind
  have e₂:(A.pt i).v-M.Y (A.pt i).x (A.pt i).y=0:=by rw [show (A.pt i).v=M.Y (A.pt i).x (A.pt i).y from a.2];grind
  change Follows free _ ((A.pt i).u-M.X (A.pt i).x (A.pt i).y) at b
  change Follows free _ ((A.pt i).v-M.Y (A.pt i).x (A.pt i).y) at c
  rw [e₁] at b
  rw [e₂] at c
  apply free.more (free.both (b δ dp) (c δ dp))
  intro m a
  simp only [show ∀z:K,z-0=z by intros;grind] at a
  exact a

theorem untouchable (h:Clear A R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (ep:0<ε) (g:Library S):
    Fog free A.t A.pay (fun e=>∃M:Motor K,(∀x∈M.script8,S x) ∧ Pinned M (A.hit .A e)) :=
  Fog.motors g (h.one_motor r rp jp ep)

end Clear
end Ridge
end
end Aperture101.Motion
