import LinnetField101
namespace Array101.Linnet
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
variable {𝔣:List E} {z₀ z₁:E} {t₀ t₁:Nat}

open Array101.Lark Array101.Bird
open Aperture101.Motion (Jet)
variable {J₀:V→Jet K} {A₁ A₂ U Q:V→Prop} {V₁:List V} {E₁:List (Quad V)}

theorem passage_rate (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (rp:0≤R) (dp:0<D):
    ∃m:Nat,∀k:Nat,∃q:Nat, k≤q ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},m≤s.length→Raw s t x y w R→∀P:V→Prop,D*count t (breach (Ticket s t R P k) (Ticket s t R P q))<s.length^2:=by
  let r:=6144*D
  have hr:0<r:=by unfold r;omega
  obtain ⟨N,h⟩:=quick law cg bar cp R r rp hr
  let m:=24*D*(2*r*(N+1))+16
  refine ⟨m,?_⟩
  intro k
  obtain ⟨q,_,f⟩:=h k
  let maxK:=k+(q+(k+1)*(16*m))
  refine ⟨maxK,by unfold maxK;omega,?_⟩
  intro s t X Y W h₀ u P
  let p:=Ticket s t R P k
  let b:=Ticket s t R P maxK
  let l:=Hol.select t (breach p b)
  have j:l.Sublist t:=List.filter_sublist
  have a:Raw s l X Y W R:=⟨u.gr.restrict (.refl _) j (fun _ h=>u.gr.g.vertices _ (j.subset h)),u.th,fun _ h=>u.sh _ (j.subset h),fun _ h _ b=>u.gp _ (j.subset h) _ (j.subset b),u.bx⟩
  apply Nat.lt_of_not_ge
  intro big
  obtain ⟨v,F,iv,iF,y,thin,v₀,v₁,v₂⟩:=cg.pick a.gr a.th a.sh big
    (show 16≤m by unfold m;omega) h₀
  have m₀:=size_bound (show 0<24*D by omega) v₁
  have v₃:2*r*(N+1)≤v.length:=Nat.le_of_mul_le_mul_left
    (show 24*D*(2*r*(N+1))≤24*D*v.length by unfold m at m₀;omega) (by omega)
  have a':Raw v F X Y W R:=
    ⟨y,thin,fun _ h=>a.sh _ (iF.subset h),
      fun _ h _ j=>a.gp _ (iF.subset h) _ (iF.subset j),fun _ h=>a.bx _ (iv.subset h)⟩
  have vp:0<v.length:=Nat.lt_of_lt_of_le
    (Nat.mul_pos (show 0<2*r by omega) (Nat.succ_pos _)) v₃
  obtain ⟨v',i,F',j₀,c,hv,mv,g'⟩:=strong (d:=r) a' vp v₂
  have low:N+1≤v'.length:=Nat.le_of_mul_le_mul_left (Nat.le_trans v₃ hv) (by omega)
  have step(e)(v:e∈F'):breach p b e:=(select_in (iF.subset (j₀.subset v))).2
  have price:=Lark.narrow c p (fun _ h=>by obtain ⟨i,_,k,_⟩:=step _ h;exact ⟨i,k⟩)
  have pv:v'.length≤2*r*count v' p:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<v'.length by omega)
    have gg:=Nat.le_trans mv (Nat.mul_le_mul_left _ price)
    grind
  have k':=frame (P:=P) f (i.trans iv) ((j₀.trans iF).trans j) (by omega:N≤v'.length) c g' pv
  obtain ⟨e,he⟩:=List.exists_mem_of_length_pos
    (show 0<F'.length from Nat.pos_of_mul_pos_left
      (Nat.lt_of_lt_of_le (Nat.pow_pos (show 0<v'.length by omega)) mv))
  obtain ⟨_,o,_,no⟩:=step e he
  exact no ((k' _ (designate c.gr o _ he)).weaken (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (k+1) (Nat.le_trans i.length_le v₀)) q) (Nat.le_add_left ..)))



end
end Array101.Linnet
#print axioms Array101.Linnet.passage_rate