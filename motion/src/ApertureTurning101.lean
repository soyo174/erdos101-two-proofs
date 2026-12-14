import ApertureSpindle101
/- Cyclic projectivity preserves all physical incidences including vertical lines. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Net (dots Shines)
open Array101.Hol Array101.Hol.Physical
variable {s:List V} {x y:V→K} {Z:Quad V→K×K}
    {H R t a b c d u v w ε:K} {f₁ f₂ f₃:V→K}


theorem lift_det {i j k:V} (nz:H≠0)
    (a:pole d (x i)≠0) (b:pole d (x j)≠0) (c:pole d (x k)≠0) :
    orient3 (point (rise H d x) (liftY d x y) i) (point (rise H d x) (liftY d x y) j)
      (point (rise H d x) (liftY d x y) k) = 0 →
    orient3 (point x y i) (point x y j) (point x y k)=0 := by
  rw [coord_expr,coord_expr]
  intro eq
  have c1 : rise H d x i*pole d (x i)=H := Field.div_mul_cancel a
  have c2 : rise H d x j*pole d (x j)=H := Field.div_mul_cancel b
  have c3 : rise H d x k*pole d (x k)=H := Field.div_mul_cancel c
  have d1 : liftY d x y i*pole d (x i)=2*y i := Field.div_mul_cancel a
  have d2 : liftY d x y j*pole d (x j)=2*y j := Field.div_mul_cancel b
  have d3 : liftY d x y k*pole d (x k)=2*y k := Field.div_mul_cancel c
  have e:=congrArg (fun u=>u*pole d (x i)*pole d (x j)*pole d (x k)) eq
  have l : 4*H*(x i*(y j-y k)-y i*(x j-x k)+(x j*y k-x k*y j))=0 := by
    unfold pole at c1 c2 c3 d1 d2 d3 e
    grind
  grind

theorem Well.still_thin (h:Well s W x y Z R) (r:1≤R) (p:North x W R d) :
    ThinLines s (point (rise (rr R) d x) (liftY d x y)) := by
  intro i m j n ne
  refine Nat.le_trans ?_ (h.thin _ m _ n ne)
  apply mass_mono
  intro k l
  have a:=h.nonzero p _ m
  have b:=h.nonzero p _ n
  have c:=h.nonzero p _ l
  have v:=rr_big r
  have f:=lift_det (y:=y) (show rr R≠0 by grind) c a b
  unfold tick
  split <;> split <;> grind

theorem Well.still_clear (h:Well s W x y Z R) (r:1≤R) (p:North x W R d) :
    DistinctPoints s (point (rise (rr R) d x) (liftY d x y)) := by
  apply points_distinct
  intro i m j n e f
  have a:=h.nonzero p _ m
  have b:=h.nonzero p _ n
  have v:=rr_big r
  have c1 : rise (rr R) d x i*pole d (x i)=rr R := Field.div_mul_cancel a
  have c2 : rise (rr R) d x j*pole d (x j)=rr R := Field.div_mul_cancel b
  have d1 : liftY d x y i*pole d (x i)=2*y i := Field.div_mul_cancel a
  have d2 : liftY d x y j*pole d (x j)=2*y j := Field.div_mul_cancel b
  have same : pole d (x i)=pole d (x j) := by grind
  have xx : x i=x j := by unfold pole at same;grind
  have yy : y i=y j := by grind
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,v,nd⟩:=h.graph.g.points.distinct _ m _ n ne
  unfold CapVal101.wedge point at nd
  rw [xx,yy] at nd
  grind

theorem Well.still_shining (h:Well s W x y Z R) (r:1≤R) (p:North x W R d) :
    Shines (W.map next) (rise (rr R) d x) (liftY d x y) (liftZ (rr R) d Z) := by
  intro e ne i u
  obtain ⟨e,m,rfl⟩:=List.mem_map.mp ne
  have v:attends e i := (next_attends e i).mp u
  have eq:=h.shines _ m _ v
  have a:=h.nonzero p _ (incident_mem h.graph m v)
  have g:=rr_big r
  have c1 : rise (rr R) d x i*pole d (x i)=rr R := Field.div_mul_cancel a
  have d1 : liftY d x y i*pole d (x i)=2*y i := Field.div_mul_cancel a
  have c2 : (liftZ (rr R) d Z (next e)).1*rr R=d*(Z e).1+2*(Z e).2 :=
    Field.div_mul_cancel (by grind)
  change _=(liftZ (rr R) d Z (next e)).1*rise (rr R) d x i+ -(Z e).1
  have b:=congrArg (fun z=>(liftZ (rr R) d Z (next e)).1*z) c1
  unfold pole at a b d1
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem common_pair {a b:V} (g:FrameGraph s W (point x y))
    (u:e∈W) (v:f∈W) (i:inner e a b) (j:inner f a b) : e=f := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,t,_,h⟩:=off_survivor g u v no (inner_attends j).1 j
  obtain ⟨r,t,eq⟩:=collinear_span g.g g.col u i t
  exact h (span_orient_zero eq)

theorem Well.rotates (h:Well s W x y Z R) (r:1≤R) (p:North x W R d) :
    Well s (W.map next) (rise (rr R) d x) (liftY d x y) (liftZ (rr R) d Z) (rr R) := by
  have nz : rr R≠0 := by have:=rr_big r;grind
  have m:=h.new_gap r p
  have l:=h.still_shining r p
  have g : GeometryGraph s (W.map next) (point (rise (rr R) d x) (liftY d x y)) := by
    refine ⟨h.still_clear r p,?_,?_⟩
    · intro e u
      obtain ⟨e,v,rfl⟩:=List.mem_map.mp u
      have:=h.graph.g.properE _ v
      simp [CapAD101.proper,next] at *
      grind
    intro e u
    obtain ⟨e,v,rfl⟩:=List.mem_map.mp u
    obtain ⟨a,b,c,z⟩:=h.graph.g.vertices _ v
    exact ⟨b,c,z,a⟩
  refine ⟨⟨g,?_,h.graph.nv,?_,?_,?_⟩,h.still_thin r p,l,m,?_,?_⟩
  · intro e t i u
    have x : rise (rr R) d x e.a+1≤rise (rr R) d x e.b := (m e t e t).1
    exact graph_line (l _ t _ (.inl rfl)) (l _ t _ (.inr (.inl rfl))) (l _ t _ u) (by grind)
  · apply injective_map101 h.graph.nd
    intro e _ f _ eq
    exact congrArg prev eq
  · intro e u f v w b c
    obtain ⟨a,t⟩:=w
    have n:=(direct_data (g.properE _ u) (g.vertices _ u) b).2.2
    obtain ⟨z,i,rfl⟩:=List.mem_map.mp u
    obtain ⟨j,k,rfl⟩:=List.mem_map.mp v
    have q:=inner_attends (e:=next z) (a:=a) (b:=t) (Or.inl b)
    have w:=inner_attends (e:=next j) (a:=a) (b:=t) (Or.inl c)
    exact congrArg next (common_pair h.graph i k
      (inner_of_attends ((next_attends _ _).mp q.1) ((next_attends _ _).mp q.2) n)
      (inner_of_attends ((next_attends _ _).mp w.1) ((next_attends _ _).mp w.2) n))
  · intro e u f v ne
    obtain ⟨z,i,rfl⟩:=List.mem_map.mp u
    obtain ⟨j,k,rfl⟩:=List.mem_map.mp v
    have jj:inner j j.b j.c := .inl (by simp [CapAD101.edges])
    obtain ⟨w,t,_,b⟩:=off_survivor h.graph i k (fun e=>ne (congrArg _ e)) (.inl rfl) jj
    have l:=h.graph.g.vertices _ k
    exact ⟨w,(next_attends _ _).mpr t,fun e=>b (lift_det nz
      (h.nonzero p _ (incident_mem h.graph i t))
      (h.nonzero p _ l.2.1) (h.nonzero p _ l.2.2.1) e)⟩
  · intro i a
    exact (spin_data r (pole_bound p.bound (h.box _ a)) (h.away p _ a)).2.1
  intro i a
  obtain ⟨e,t,u⟩:=h.used _ a
  exact ⟨next e,List.mem_map_of_mem t,(next_attends _ _).mpr u⟩
end
end Aperture101.Meridian
