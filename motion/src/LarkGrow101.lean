import LarkMenu101
namespace Array101.Lark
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

open Array101.Glass

variable {E:Type} {A₀:E→V→K×K} {F:E→Prop} {q₀:Role} {s₁ s₂:List V}
 {W₀ W₁:List (Quad V)} {d₀ d₁ k₀ k₁ b₀ b₁ c₀ c₁ g₀ q₁ D:Nat}

variable {𝔬:List E} {h₀:E} {X₀ Y₀:E→V→K} {W:E→Quad V→K×K} {𝔨:Nat→Nat}

def breach (P Q:V→Prop) (e:Quad V):=∃i j:Role,P (name i e) ∧ ¬Q (name j e)

def Limited (V:Type) (R:K) (D k m q:Nat):=
  ∀{E:Type} {T:List E} {s:List V} {t:List (Quad V)} {X Y:E→V→K} {W:E→Quad V→K×K},
   ∀(g:E),g∈T→m≤s.length→Gallery T s t X Y W R→D*count t (breach (known T X Y k) (known T X Y q)) <s.length^2

theorem size_bound {a b:Nat} (p:0<d) (u:a^2≤d*b^2):a≤d*b:=by
  have v:=Nat.le_mul_of_pos_left (d*b^2) p
  have g:a*a≤d*b*(d*b):=by grind
  exact Nat.le_of_not_lt (fun h=>Nat.not_le_of_lt (Nat.mul_lt_mul_of_lt_of_lt h h) g)

theorem local_rate (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (rp:0≤R) (dp:0<D):
    ∃m:Nat,∀k:Nat,∃q:Nat, k≤q ∧ Limited V R D k m q:=by
  let r:=6144*D
  have hr:0<r:=by unfold r;omega
  obtain ⟨N,h⟩:=short law cg bar cp R r rp hr
  let m:=24*D*(2*r*(N+1))+16
  refine ⟨m,?_⟩
  intro k
  obtain ⟨q,f⟩:=h k (16*m)
  refine ⟨k+q,by omega,?_⟩
  intro E T s t X Y W z hz h₀ u
  let p:=known T X Y k
  let b:=known T X Y (k+q)
  let l:=Hol.select t (breach p b)
  have j:l.Sublist t:=List.filter_sublist
  have g:=u.sub j
  have a:=g _ hz
  apply Nat.lt_of_not_ge
  intro big
  obtain ⟨v,F,iv,iF,y,thin,v₀,v₁,v₂⟩:=cg.pick a.gr a.th a.sh big
    (show 16≤m by unfold m;omega) h₀
  have m₀:=size_bound (show 0<24*D by omega) v₁
  have v₃:2*r*(N+1)≤v.length:=Nat.le_of_mul_le_mul_left
    (show 24*D*(2*r*(N+1))≤24*D*v.length by unfold m at m₀;omega) (by omega)
  have a':Raw v F (X z) (Y z) (W z) R:=
    ⟨y,thin,fun _ h=>a.sh _ (iF.subset h),
      fun _ h _ j=>a.gp _ (iF.subset h) _ (iF.subset j),fun _ h=>a.bx _ (iv.subset h)⟩
  have vp:0<v.length:=Nat.lt_of_lt_of_le
    (Nat.mul_pos (show 0<2*r by omega) (Nat.succ_pos _)) v₃
  obtain ⟨v',i,F',j₀,c,hv,mv,g'⟩:=strong (d:=r) a' vp v₂
  have ge:=g.on (i.trans iv) (j₀.trans iF) c
  have low:N+1≤v'.length:=Nat.le_of_mul_le_mul_left (Nat.le_trans v₃ hv) (by omega)
  have step(e)(v:e∈F'):breach p b e:=(select_in (iF.subset (j₀.subset v))).2
  have price:=narrow c p (fun _ h=>by obtain ⟨i,_,k,_⟩:=step _ h;exact ⟨i,k⟩)
  have pv:v'.length≤2*r*count v' p:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<v'.length by omega)
    have gg:=Nat.le_trans mv (Nat.mul_le_mul_left _ price)
    grind
  have k':=f v'.length (by omega) (Nat.le_trans i.length_le v₀) ge g' rfl pv
  obtain ⟨e,he⟩:=List.exists_mem_of_length_pos
    (show 0<F'.length from Nat.pos_of_mul_pos_left
      (Nat.lt_of_lt_of_le (Nat.pow_pos (show 0<v'.length by omega)) mv))
  obtain ⟨_,j,_,no⟩:=step e he
  exact no (Nat.le_trans (k' _ (designate c.gr j _ he)) (Nat.le_add_left ..))


end
end Array101.Lark

#print axioms Array101.Lark.local_rate