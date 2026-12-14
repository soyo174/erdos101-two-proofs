import ApertureFret101
/- Root-menu thinning uses no coefficient-dependent loss in density. -/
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

theorem divide {P:Nat→Quad V→Prop} (u:v.Sublist t) (p:0<t.length) (n:t.Nodup)
    (o:∀e∈v,∃i<k,P i e)
    (b:∀i<k,∀y:List (Quad V),y.Sublist t→y⊆v→(∀e∈y,P i e)→(k+1)*Q*y.length≤t.length):
    Q*v.length<t.length:=by
  apply gather (k:=k) (P₀:=fun i e=>e∈v ∧ P i e) p u n
  · intro e h
    obtain ⟨i,j,k⟩:=o e h
    exact ⟨_,j,h,k⟩
  exact fun i j=>b i j _ List.filter_sublist (fun _ g=>(mem.mp g).2.1)
    (fun _ g=>(mem.mp g).2.2)

def budget (k:Nat):=(k+1)*((k+1)*((k+1)*1))

structure Scales (t:List (Quad V)) (x a b c:V→K) (L U:K) (g h i:Quad V→K):Prop where
  left: ∀v,0<a v
  right: ∀v,0<b v
  center: ∀v,0<c v
  alpha: Band t L U g
  beta: Band t L U h
  gamma: Band t L U i
  match_: ∀e∈t,harmonizes x a b c g h i e

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Scales.sub (u:Scales t x a₁ a₂ a₃ Lw T g₁ g₂ g₃) (p:v⊆t):
    Scales v x a₁ a₂ a₃ Lw T g₁ g₂ g₃:=
  ⟨u.left,u.right,u.center,fun _ m=>u.alpha _ (p m),fun _ m=>u.beta _ (p m),
    fun _ m=>u.gamma _ (p m),fun _ m=>u.match_ _ (p m)⟩

theorem chorus (safe:safeguards R η Lw ε δ) (lp:0<Lw) (rp:0<R)
    (raw:Raw s t a b Z R) (p:0<t.length) (d:∀e∈t,Box (2*R) (ratio dots x e))
    (near:∀e∈t,Box δ (ratio dots a e-ratio dots x e))
    (scl:Scales t x a₁ a₂ a₃ Lw T g₁ g₂ g₃)
    (m₁:Menu t Quad.a k ε g₁) (m₂:Menu t Quad.b k ε g₂) (m₃:Menu t Quad.c k ε g₃)
    (limit:∀w u v:V→K,(∀i,0<w i)→budget k*count t (calibrated a w u v η)≤t.length):False:=by
  obtain ⟨U,_,d₁⟩:=m₁
  obtain ⟨V',_,d₂⟩:=m₂
  obtain ⟨Z',z',d₃⟩:=m₃
  apply Nat.lt_irrefl t.length
  conv => lhs; rw [←Nat.one_mul t.length]
  apply divide (List.Sublist.refl _) p raw.gr.nd (P:=fun i e=>Box ε (g₁ e-U i e.a)) d₁
  intro i _ l hm _ h₁
  apply Nat.le_of_lt
  apply divide hm p raw.gr.nd (P:=fun j e=>Box ε (g₂ e-V' j e.b)) (fun _ y=>d₂ _ (hm.subset y))
  intro j _ m nm sub h₂
  apply Nat.le_of_lt
  apply divide nm p raw.gr.nd (P:=fun h e=>Box ε (g₃ e-Z' h e.c)) (fun _ y=>d₃ _ (nm.subset y))
  intro h _ r rm bs h₃
  let A:=fun z=>a₁ z*U i z
  let B:=fun z=>a₂ z*V' j z
  let C:=fun z=>a₃ z*Z' h z
  apply Nat.le_trans _ (limit C A B (fun z=>OrderedRing.mul_pos (scl.center _) (z' _ _)))
  apply Nat.mul_le_mul_left
  apply (raw.gr.nd.sublist rm).length_le_of_subset (l₂:=part t (calibrated a C A B η))
  intro e u
  have a':=rm.subset u
  exact mem.mpr ⟨a',match_fees safe lp rp raw a' (d _ a') (near _ a') (scl.match_ _ a')
    (scl.left _) (scl.right _) (scl.center _)
    (scl.alpha _ a').2 (scl.beta _ a').2 (scl.gamma _ a').2
    (u:=U i) (v:=V' j) (l:=Z' h) (h₁ _ (sub (bs u))) (h₂ _ (bs u)) (h₃ _ u)⟩

end
end Aperture101.Glint
