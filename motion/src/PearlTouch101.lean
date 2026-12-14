import PearlCost101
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem interpolate {u v a b c d f g r s m x y z:K}
    (p:yfield v c d f g x (r*x+s)=r*xfield u a b f g x (r*x+s)+m*(x-z))
    (q:yfield v c d f g y (r*y+s)=r*xfield u a b f g y (r*y+s)+m*(y-z)) (e:x≠y):
    yfield v c d f g z (r*z+s)=r*xfield u a b f g z (r*z+s):=by
  unfold xfield yfield at *
  have j:(x-y)*((yfield v c d f g z (r*z+s))-r*xfield u a b f g z (r*z+s))=0:=by
    unfold xfield yfield
    grind
  unfold xfield yfield at j
  grind

def trace (J:V→Jet K) (x y:V→K) (u v a b c d f g:K) (i:V):Prop:=
  (J i).dx=xfield u a b f g (x i) (y i) ∧ (J i).dy=yfield v c d f g (x i) (y i)

theorem from_two {u v a b c d f g:K} (r:Raw s t x y w R) (em:e∈t) (z:Flex k e x (w e).1 J)
    (ii:i≠.D) (oo:o≠.D) (no:i≠o) (p:trace J x y u v a b c d f g (pick k i e))
    (q:trace J x y u v a b c d f g (pick k o e)):tangent k x y w u v a b c d f g e:=by
  have h (i:Role) : y (pick k i e)=(w e).1*x (pick k i e)+(w e).2:=Tilt.height r.sh em _
  obtain ⟨m,_,fo⟩:=z
  have eq (j:Role) (ne:j≠.D) (v₀:trace J x y u v a b c d f g (pick k j e)):
      yfield v c d f g (x (pick k j e)) ((w e).1*x (pick k j e)+(w e).2)=
      (w e).1*xfield u a b f g (x (pick k j e)) ((w e).1*x (pick k j e)+(w e).2)+
      m*(x (pick k j e)-x (pick k .D e)):=by
    rw [←h,←v₀.1,←v₀.2]
    exact (fo _ ne).2.1
  simp only [tangent,h]
  exact interpolate (eq _ ii p) (eq _ oo q) (disjoint_at r.gp (spin_ne k no) e em)

theorem touches (g:Raw s t x y w R) {u v a b c d f₀ g₀:K}
    (h:live u v a b c d f₀ g₀) (r:∀e∈t,tangent k x y w u v a b c d f₀ g₀ e):
    t.length≤13*s.length:=by
  let j:=pick k .D (V:=V)
  let l:=pick k .A (V:=V)
  let P:=fixed x y u v a b c d f₀ g₀
  let E:=fun e=>P (j e)
  have id (e:Quad V):attends e (j e):=by
    change attends e (name (spinRole k .D) e)
    cases spinRole k .D <;>simp [attends,name]
  have knownj:known s t j:=designate g.gr _
  have knownl:known s t l:=designate g.gr _
  have small:count t (fun e=>¬E e)≤s.length:=by
    refine Abel.charge (l:=select t (fun e=>¬E e)) (f:=j)
      (g.gr.nd.sublist List.filter_sublist) (fun e m=>knownj _ (select_in m).1) ?_
    intro e m f n a₀
    obtain ⟨em,de⟩:=select_in m
    obtain ⟨fn,_⟩:=select_in n
    have z:=r _ em
    have z':=r _ fn
    unfold E P fixed at de
    simp only [tangent] at z z'
    change pick k .D e=pick k .D f at a₀
    rw [←a₀] at z'
    have i:attends f (j e):=by change attends f (pick k .D e);rw [a₀];exact id _
    refine Variation.equal_gradient g.gr g.sh em fn (id e) i ?_
    have non:xfield u a b f₀ g₀ (x (j e)) (y (j e))≠0:=by
      intro eq;exact de ⟨eq, z.trans (by rw [eq];grind)⟩
    change xfield _ _ _ _ _ (x (pick k .D e)) (y (pick k .D e))≠0 at non
    grind
  let Z:=select s P
  have knownZ:∀e∈select t E,j e∈Z:=by
    intro e m
    exact Abel.selected.mpr ⟨knownj _ (select_in m).1,(select_in m).2⟩
  have cap (i:V) (_:i∈Z):(block (select t E) j i).length≤s.length:=by
    have ss:(block (select t E) j i).Sublist t:=OrderCut.sub.trans List.filter_sublist
    refine Abel.charge (f:=l) (g.gr.nd.sublist ss) (fun e m=>knownl _ (ss.subset m)) ?_
    intro e m f n same
    exact role_unique g.gr (spin_ne k (show Role.D≠.A by simp))
      (ss.subset m) (ss.subset n) ((select_in m).2.trans (select_in n).2.symm) same
  have lim:count t E≤12*s.length:=
    Nat.le_trans (OrderCut.complete (select t E) knownZ)
      (Nat.le_trans (total_le _ _ _ cap) (Nat.mul_le_mul_right _ (twelve g.th g.gr.nv h)))
  have:=Abel.cntSplit t E
  omega

theorem tangents (V:Type) (R:K) (D Q k:Nat):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
    Raw s t x y w R→s.length^2≤D*t.length→N≤s.length→
    ∀u v a b c d f g:K,live u v a b c d f g→
      Q*count t (tangent k x y w u v a b c d f g)≤t.length:=by
  refine ⟨13*(D*Q)+1,Nat.succ_pos _,?_⟩
  intro s t x y w g b n u v a b₀ c d f g₀ h
  let P:=tangent k x y w u v a b₀ c d f g₀
  have ss:(select t P).Sublist t:=List.filter_sublist
  have q:count t P≤13*s.length:=touches (g.restrict ss) (k:=k) h (fun _ m=>(select_in m).2)
  exact Nat.le_trans (Nat.mul_le_mul_left _ q) (thirteen b n)

end
end Array101.Pearl
#print axioms Array101.Pearl.tangents
#print axioms Array101.Pearl.from_two
