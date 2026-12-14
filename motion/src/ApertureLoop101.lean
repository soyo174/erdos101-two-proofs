import ApertureGlobe101
/- Construct prices from vanishing closed gain by a basepoint in each reachable component. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Mast
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

variable {Z:V→Fin 4→K} {C T₄:Quad V→Fin 4→K} {P Q L:V→K}
  {p q ℓ ρ ξ μ:Fin 4→K} {f:ChartCoef K} {B:Nat} {ζ η:Quad V→K}

variable {i j k₀:V}

def balanced (E:List (Quad V)) (X U₁:V→K):Prop:=∀i:V,∀c:K,Route E X U₁ i i c→c=0

theorem extend (a:Route E X U₁ i j x) (b:Route E X U₁ j k₀ y):
    Route E X U₁ i k₀ (x+y):=by
  induction a with
  | stay i=>rw [AddCommMonoid.zero_add];exact b
  | @tack i j r a₀ b₀ e _ ih=>
    have m:a₀+b₀+y=a₀+(b₀+y):=by grind
    rw [m]
    exact Route.tack e (ih b)

theorem back (a:Track E X U₁ i j x):Track E X U₁ j i (-x):=by
  obtain ⟨e,h,o,p,q,t,u,v,w,eq⟩:=a
  exact ⟨e,h,p,o,q,u,t,w,v,by grind⟩

theorem invert (a:Route E X U₁ i j x):Route E X U₁ j i (-x):=by
  induction a with
  | stay i=>
    rw [show -(0:K)=0 by grind]
    exact .stay _
  | @tack i j r a₀ b₀ e _ ih=>
    rw [show -(a₀+b₀)=-b₀+(-a₀+0) by grind]
    exact extend ih (.tack (back e) (.stay _))

theorem prices (h:balanced E X U₁):
    ∃z:V→K,∀i j:V,∀c:K,Track E X U₁ i j c→c=z i-z j:=by
  let reach:V→V→Prop:=fun i j=>∃x,Route E X U₁ i j x
  have r (i:V):∃j,reach i j:=⟨i,0,.stay _⟩
  let root:=fun i=>(r i).choose
  have route (i:V):reach i (root i):=(r i).choose_spec
  refine ⟨fun i=>(route i).choose,?_⟩
  intro i j c a
  have eq:reach i=reach j:=by
    funext k
    apply propext
    constructor
    · rintro ⟨b,t⟩;exact ⟨_,.tack (back a) t⟩
    rintro ⟨b,t⟩;exact ⟨_,.tack a t⟩
  have q:root i=root j:=by
    unfold root
    exact (show ∀(u v:V→Prop),u=v→∀(a:∃i,u i)(b:∃j,v j),a.choose=b.choose by
      intro u v e;cases e;intros;rfl) _ _ eq (r i) (r j)
  have v:Route E X U₁ i (root i) (route i).choose:=(route i).choose_spec
  have w:Route E X U₁ j (root j) (route j).choose:=(route j).choose_spec
  have b:Route E X U₁ (root j) i (-(route i).choose):=Eq.mp (congrArg (fun z=>Route E X U₁ z i (-(route i).choose)) q) (invert v)
  have l:=h _ _ (extend (.tack a w) b)
  grind only


variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem value (r:Raw σ E X Y W R) (b:balanced E X U₁):∃z,priced E X U₁ z:=by
  obtain ⟨z,p⟩:=prices b
  refine ⟨z,?_⟩
  intro e₀ u
  let m:Role→V:=fun i=>name i e₀
  let d:Role→Role→K:=fun i j=>reportDiff X U₁ (m i) (m j)-z (m i)-z (m j)
  have g (i j:Role) (t:i≠j):X (m i)≠X (m j):=Parallel.diffRoles r _ u i j t
  have pair (i j:Role) (t:i≠j):
      U₁ (m i)-U₁ (m j)=(X (m i)-X (m j))*(d i j+z (m i)+z (m j)):=by
    have l:=Field.mul_inv_cancel (show X (m i)-X (m j)≠0 by have h:=g i j t;grind)
    unfold d reportDiff;grind only
  have flip (i j:Role) (t:i≠j):d i j=d j i:=by
    have l:=Field.mul_inv_cancel (show X (m i)-X (m j)≠0 by have h:=g i j t;grind)
    have a:=pair i j t
    have b:=pair j i (Ne.symm t)
    grind only
  have star (i j k:Role) (t:i≠k) (q:j≠k):d i k=d j k:=by
    have v:=p (m i) (m j) _ ⟨e₀,u,i,j,k,rfl,rfl,g i k t,g j k q,rfl⟩
    unfold d
    change reportDiff X U₁ (m i) (m k)-reportDiff X U₁ (m j) (m k)=z (m i)-z (m j) at v
    grind only
  refine ⟨d .B .A,?_⟩
  intro i j
  by_cases h:i=j
  · rw [h];grind
  have a:d i j=d .B .A:=by
    by_cases v:j=.A
    · exact v ▸ star i .B j h (by grind)
    rw [star i .A j h (Ne.symm v),flip .A j (Ne.symm v),star j .B .A v (by grind)]
  rw [←a]
  exact pair i j h

theorem unroll_iff (r:Raw σ E X Y W R) (g:phase E X U₁ U₂ W ζ η):
    unrolled E X Y U₁ U₂↔balanced E X U₁:=by
  constructor
  · exact fun u _ _ p=>u.closed p
  intro b
  obtain ⟨z,p⟩:=value r b
  exact p.unroll r (fun e h=>⟨ζ e,η e,g e h⟩)


theorem free_if_balanced (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (bp:0<B) (k m:Nat):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y U₁ U₂:V→K}
      {W:Quad V→K×K} {ζ η:Quad V→K} {f:ChartCoef K},
      N≤σ.length→Raw σ E X Y W R→Strong σ E J→
      phase E X U₁ U₂ W ζ η→balanced E X U₁→¬display σ X Y U₁ U₂→Active m 7 f→
      B*count E (inspect k m f X W ζ η)<σ.length^2:=by
  obtain ⟨N,v,p⟩:=blanket_phase law cg bar cp rp jp bp k m
  refine ⟨N,v,?_⟩
  intro σ E X Y U₁ U₂ W ζ η f n r j g b np h
  exact Nat.lt_of_not_ge (fun d=>np (p n r j g ((unroll_iff r g).mpr b) h d))

end Mast

end
end Aperture101.Motion
