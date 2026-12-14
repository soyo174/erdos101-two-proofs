import PearlTouch101
namespace Array101.Pearl
open Aperture101.Motion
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
  {w : Quad V → K×K} {R δ : K} {n d k I Q D B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
variable {J:V→Jet K}

def factor (x:V→K) (J:V→Jet K) (c u:K) (i:V):K:=(J i).dx*(c*x i+u)⁻¹

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rate {q h u c v a b r m dx dy:K}
    (y:b=q*a+h) (t:dy*(c*a+u)=dx*(c*b+v))
    (p:dy=q*dx+m*(a-r)) (n:dx≠0) (l:c*h+v-q*u≠0):
    m*(c*h+v-q*u)⁻¹≠0 ∧ dx*(c*a+u)⁻¹=m*(c*h+v-q*u)⁻¹*(a-r):=by
  have e:m*(a-r)*(c*a+u)=dx*(c*h+v-q*u):=by grind
  have f:m*(a-r)*(c*a+u)≠0:=by rw [e];grind
  have i:=Field.mul_inv_cancel l
  have j:=Field.mul_inv_cancel (show c*a+u≠0 by grind)
  have z:dx*(c*a+u)⁻¹=m*(c*h+v-q*u)⁻¹*(a-r):=by
    calc
      _ = (dx*(c*h+v-q*u))*(c*h+v-q*u)⁻¹*(c*a+u)⁻¹:=by grind
      _ = _:= by rw [←e];grind
  exact ⟨by grind,z⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tilt {c u v:K} (sh:Net.Shines t x y w) (em:e∈t) (p:Flex k e x (w e).1 J)
    (b:bad k x y J c u v e)
    (n:¬tangent k x y w u v c 0 0 c 0 0 e):
    ∃z:K,z≠0 ∧ ∀i:Role,i≠.D→factor x J c u (pick k i e)=z*(x (pick k i e)-x (pick k .D e)):=by
  obtain ⟨m,_,a⟩:=p
  have ht (i:Role):y (pick k i e)=(w e).1*x (pick k i e)+(w e).2:=Tilt.height sh em _
  have z:c*(w e).2+v-(w e).1*u≠0:=by
    intro eq
    apply n
    simp only [tangent,xfield,yfield,ht]
    grind
  have θ (i:Role) (ni:i≠.D) :=
    rate (ht i) (b i ni) (a i ni).2.1 (a i ni).1 z
  exact ⟨_,(θ .A (by simp)).1,fun i m=>(θ i m).2⟩

theorem radial (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K) (R:K) (D Q k:Nat):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {J:V→Jet K},
    Raw s t x y w R→s.length^2≤D*t.length→N≤s.length→(∀e∈t,Flex k e x (w e).1 J)→
    ∀c u v:K,c≠0∨u≠0∨v≠0→Q*count t (bad k x y J c u v)≤t.length:=by
  obtain ⟨m,mp,f⟩:=Tilt.forbid law bar cp (D*(2*Q)) k R
  refine ⟨m+13*(D*(2*Q))+1,Nat.succ_pos _,?_⟩
  intro s t x y w J g b n p c u v ne
  let L:=select t (bad k x y J c u v)
  have sl:L.Sublist t:=List.filter_sublist
  let P:=tangent k x y w u v c 0 0 c 0 0
  have sp:(select L P).Sublist t:=List.filter_sublist.trans sl
  let E:=select L (fun e=>¬P e)
  have se:E.Sublist t:=List.filter_sublist.trans sl
  have z:live u v c 0 0 c 0 0:=by unfold live;grind
  have e₁:count L P≤13*s.length:=touches (g.restrict sp) (k:=k) z (fun _ m=>(select_in m).2)
  have e₂:2*Q*count L P≤t.length:=
    Nat.le_trans (Nat.mul_le_mul_left _ e₁) (thirteen b (by omega))
  have e₃:2*Q*E.length≤t.length:=by
    apply Nat.le_of_not_gt
    intro a
    refine f (by omega:m≤s.length)
      (Nat.le_trans b (show D*t.length≤D*(2*Q)*E.length by
        rw [Nat.mul_assoc];exact Nat.mul_le_mul_left D (Nat.le_of_lt a)))
      (g.restrict se) (factor x J c u) ?_
    intro e h
    exact tilt g.sh (se.subset h) (p _ (se.subset h)) (select_in (select_in h).1).2 (select_in h).2
  have hb:count L P+E.length=L.length:=Abel.cntSplit L P
  change Q*L.length≤t.length
  rw [←hb,Nat.mul_add]
  rw [Nat.mul_assoc] at e₂ e₃
  omega

end
end Array101.Pearl
#print axioms Array101.Pearl.radial
