import TiltKnot101
namespace Array101.Tilt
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

def knot (t:List (Quad V)) (k:Nat) := Moss.Knot t
  (pick k .A) (pick k .B) (pick k .C) (pick k .D)
def side (t:List (Quad V)) (k:Nat) (u:V) (μ:V→K) :=
  factor t (pick k .A) (pick k .C) (pick k .D) u μ

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem aj (g:Raw s t x y w R) (k:Nat) : OrderCut.Clear t (pick k .A) (pick k .D) :=
  fun _ m _ n=>role_unique g.gr (spin_ne k (show Role.A≠.D by simp)) m n

theorem receipt (g:Raw s t x y w R) (p:East t x β k) (em:e∈t) (m:u∈s)
    (f:knot t k u e):
    ∃a∈menu s x y u (pick k .D e),
      scale β (pick k .B e) - scale β (pick k .A e)=
        side t k u (scale β) (pick k .A e)*a:=by
  obtain ⟨l,l₀,q,q₀,h,r,v,b,n⟩:=f
  have z:=lifted (i:=.A) (o:=.B) g p em (by simp) (by simp) (by simp)
  have z':=lifted (i:=.A) (o:=.C) g p l₀ (by simp) (by simp) (by simp)
  have z'':=lifted (i:=.B) (o:=.C) g p q₀ (by simp) (by simp) (by simp)
  rw [←h,b] at z'
  rw [←r,←v] at z''
  obtain ⟨o,j⟩:=meet g.gr (designate g.gr _ _ em) m n z z' z''
  refine ⟨ratioAt x y (pick k .D e) u (pick k .D q),
     List.mem_map.mpr ⟨_,Abel.selected.mpr ⟨designate g.gr _ _ q₀,o⟩,rfl⟩,?_⟩
  rw [side,factor_at (aj g k) l₀ h.symm b];exact j

structure Loom (t:List (Quad V)) (x y μ α z:V→K) (k:Nat) : Prop where
  lift : ∀e∈t,Lift x y μ (pick k .A e) (pick k .B e) (pick k .D e)
  tie : ∀e∈t,μ (pick k .B e)-μ (pick k .A e)=z (pick k .A e)*α (pick k .D e)

theorem threaded (g:Raw s t x y w R) (p:East t x β k) (dp:0<d)
    (sz:2*Moss.fee (12*d)<s.length) (den:s.length^2≤d*t.length):
    ∃l:List (Quad V),l.Sublist t ∧ s.length^2≤(2*Moss.fee (12*d))*4*l.length ∧
       ∃α z:V→K,Loom l x y (scale β) α z k:=by
  obtain ⟨u,m,L,sub,large,Kn⟩:=Moss.anchor (seats g.gr k)
    (designate g.gr _) (aj g k) g.gr.nv sz dp den
  let A (e:Quad V):=side t k u (scale β) (pick k .A e)
  let B (e:Quad V):=scale β (pick k .B e)-scale β (pick k .A e)
  have h (e:Quad V) (em:e∈L):∃a∈menu s x y u (pick k .D e),B e=A e*a:=
    receipt g p (sub.subset em) m (Kn e em)
  let a (e:Quad V) := if z:e∈L then Classical.choose (h e z) else 0
  have y' (e:Quad V) (em:e∈L):a e∈menu s x y u (pick k .D e) ∧ B e=A e*a e:=by
    unfold a;rw [dif_pos em];exact Classical.choose_spec (h _ em)
  have pos:0<s.length:=by omega
  have bound (e:Quad V) (em:e∈L):(menu s x y u (pick k .D e)).length≤4:=by
    obtain ⟨_,_,_,_,_,_,_,_,n⟩:=Kn e em
    exact menu_size g.th (designate g.gr _ _ (sub.subset em)) m n
  obtain ⟨l,q,f,w,v⟩:=Sail.choose_one 0 (pick k .D) (menu s x y u) a
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos pos) large))
    (fun e z=>(y' e z).1) bound
  refine ⟨l,q.trans sub,?_,w,side t k u (scale β),?_,?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.le_trans large (Nat.mul_le_mul_left _ f)
  · exact fun e em=>lifted g p (sub.subset (q.subset em)) (by simp) (by simp) (by simp)
  intro e em
  rw [←v e em];exact (y' _ (q.subset em)).2

end
end Array101.Tilt
#print axioms Array101.Tilt.threaded
