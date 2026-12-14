import GlassCodes101
namespace Array101.Glass
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}


def seen (L:List (K×K)) (x y:V→K) (i:V):=sky x y i∈L

def roof :List (K×K)→K
  | []=>1
  | v::l=>rad v.2+roof l

theorem cover_plus (L:List (K×K)) : 0<roof L:=by
  induction L with
  | nil=>rw [roof];grind
  | cons h t ih=>rw [roof];have:=mag_nonneg h.2;grind

theorem cover (h:seen L x y p) : rad (y p)≤roof L:=by
  have q:sky x y p∈L:=h
  clear h
  induction L with
  | nil=>simp at q
  | cons z l ih=>
    rw [roof]
    have:=cover_plus l
    have:=mag_nonneg z.2
    rcases List.mem_cons.mp q with v|v
    · rw [←v];simp only [sky];grind
    have:=ih v
    grind

def pickScale (C:K) (L:List (K×K)):=(C*roof L)⁻¹

structure Kit (s:List V) (t:List (Quad V)) (x y:V→K) (w:Quad V→K×K)
    (R C:K) (B m:Nat) (L:List (K×K)) : Prop where
  raw:Raw s t x y w R
  len:s.length=m
  list:L.length≤2*m
  mass:s.length≤B*count s (seen L x y)
  lift:Normed s t x B C
  pos:1≤C

theorem Kit.above (g:Kit s t x y w R C B m L):
    0<pickScale C L ∧ ∀p∈s, rad (pickScale C L*y p) ≤ 1:=by
  have j:Lift t x y (fun e=>(w e).1) (fun e=>(w e).2):=
    fun e he i=>g.raw.sh _ he _ (chosen _ e)
  have v:=g.pos
  have i:=OrderedRing.mul_pos (show 0<C by grind) (cover_plus L)
  have h:=pos_inv i
  refine ⟨h,?_⟩
  intro p hp
  have z:=Normed.control g.lift j (seen L x y) g.mass (show 0≤C by grind)
    (fun _ _ a=>cover a) _ hp
  have e:=OrderedRing.mul_le_mul_of_nonneg_left z (show 0≤(C*roof L)⁻¹ by grind)
  rw [Field.inv_mul_cancel (show C*roof L≠0 by grind)] at e
  rw [pickScale,mag_mul,show rad ((C*roof L)⁻¹)=(C*roof L)⁻¹ by unfold rad;grind]
  exact e

theorem Kit.sheared (g:Kit s t x y w R C B m L)
    (a:K) (h: a=0 ∨ a=pickScale C L ∨ a=2*pickScale C L ∨ a=3*pickScale C L):
    ∃W:Quad V→K×K,Raw s t (tilt a x y) y W (8*R+3):=by
  refine chart g.raw a ?_
  intro i h₁
  have:=g.above.2 _ h₁
  unfold Box;unfold rad at this
  rcases h with rfl|rfl|rfl|rfl<;>grind

def only (k:Nat) (P:V→Prop) (e:Quad V):=
  P (pick k .D e) ∧ ∀i,i≠.D→¬P (pick k i e)

def extra (x y:V→K) (s:List V) (L G:List (K×K)) :=
  ∃p∈s,¬seen L x y p ∧ seen G x y p

theorem plus4 {I:Type} (t:List I) (P Q A B C:I→Prop)
    (h:∀e∈t,P e→Q e ∨ A e ∨ B e ∨ C e):
    count t P≤count t Q+count t A+count t B+count t C:=by
  simp only [count_total,←total_plus]
  refine total_mono _ ?_
  intro e he
  have:=h _ he
  unfold yes;grind

def Council (V:Type) (R C:K) (B m k d:Nat) (F:List (K×K)→List (K×K)):=
  ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {L:List (K×K)},
      Kit s t x y w R C B m L → m*m≤d*count t (only k (seen L x y)) →
      extra x y s L (F L)

end
end Array101.Glass
