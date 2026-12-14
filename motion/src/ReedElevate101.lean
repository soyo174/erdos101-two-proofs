import ReedTransfer101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

open CapVal101 CapViewAD101
def altitude (x y:V→K) (a b c:K) (i:V):K:=(y i-a*x i-b)*c
def datum (w:Quad V→K×K) (a b c:K) (e:Quad V):K×K:=(((w e).1-a)*c,((w e).2-b)*c)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem altPoint (q:DistinctPoints s (point x y)) (a b c:K) (cp:c≠0):
    DistinctPoints s (point x (altitude x y a b c)):=by
  refine ⟨fun _ _=>⟨2,by simp [point];grind⟩,?_⟩
  intro i m j n h
  by_cases u:x i=x j
  · have v:y i≠y j:=by
      intro z
      obtain ⟨o,p,no⟩:=q.distinct _ m _ n h
      have t:point x y i=point x y j:=by funext; simp only [point,u,z]
      apply no;rw [t];unfold wedge;grind
    have z:altitude x y a b c i≠altitude x y a b c j:=by unfold altitude;grind
    exact ⟨1,2,by simp [wedge,point];grind⟩
  exact ⟨0,2,by simp [wedge,point];grind⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem altOrient (x y:V→K) (a b c:K) (cp:c≠0) (i j k:V)
    (e:orient3 (point x (altitude x y a b c) i) (point x (altitude x y a b c) j)
      (point x (altitude x y a b c) k)=0):
    orient3 (point x y i) (point x y j) (point x y k)=0:=by
  have h:orient3 (point x y i) (point x y j) (point x y k)*c=
      orient3 (point x (altitude x y a b c) i) (point x (altitude x y a b c) j)
      (point x (altitude x y a b c) k):=by
    simp [orient3,wedge,point,altitude];grind
  grind

theorem elevate (q:Raw s T x y w R) (a b c:K) (cp:c≠0):
    Raw s T x (altitude x y a b c) (datum w a b c) R:=by
  have h:Net.Shines T x (altitude x y a b c) (datum w a b c):=by
    intro e m i l
    unfold altitude datum;rw [q.sh _ m _ l];dsimp;grind
  refine ⟨?_,?_,h,q.gp,q.bx⟩
  · refine ⟨⟨altPoint q.gr.g.points a b c cp,q.gr.g.properE,q.gr.g.vertices⟩,
      ?_,q.gr.nv,q.gr.nd,q.gr.uq,?_⟩
    · intro e m i l
      have eq:x e.a+1≤x e.b:=(q.gp _ m _ m).1
      exact graph_line (h _ m e.a (.inl rfl)) (h _ m e.b (.inr (.inl rfl))) (h _ m i l) (by grind)
    intro e m f n z
    obtain ⟨i,u,r⟩:=q.gr.apart _ m _ n z
    exact ⟨i,u,fun t=>r (altOrient x y a b c cp _ _ _ t)⟩
  intro i hi j hj n
  refine Nat.le_trans ?_ (q.th _ hi _ hj n)
  rw [pop_filter,pop_filter]
  apply List.Nodup.length_le_of_subset (q.gr.nv.filter _)
  intro k t
  obtain ⟨u,v⟩:=List.mem_filter.mp t
  exact List.mem_filter.mpr ⟨u,decide_eq_true (altOrient x y a b c cp _ _ _ (of_decide_eq_true v))⟩


theorem pairExists {E:Type} {l:List E} (h:l.Nodup) (p:2≤l.length):
    ∃a∈l,∃b∈l,a≠b:=by
  match l with
  | []=>simp at p
  | a::[]=>simp at p
  | a::b::l=>exact ⟨a,by simp,b,by simp,fun z=>(List.nodup_cons.mp h).1 (by simp [z])⟩

theorem uplift (q:Raw s T x y w R) (n:2≤T.length):
    ∃a b c:K,c≠0 ∧
      let y':=fun p=>(y p-a*x p-b)*c
      let w':=fun e=>(((w e).1-a)*c,((w e).2-b)*c)
      Raw s T x y' w' R ∧ Height s T x y' w':=by
  obtain ⟨e,m,f,k,t⟩:=pairExists q.gr.nd n
  let z:=fun i=>y i-(w e).1*x i-(w e).2
  obtain ⟨a,u,g,b⟩:=extreme z s
  have a₀:0<a:=by
    obtain ⟨i,j,no⟩:=q.gr.apart _ k _ m (Ne.symm t)
    have v:=g _ (incident_mem q.gr k j)
    apply Classical.byContradiction
    intro w₀
    apply no
    have r:=linked q m .A
    have t:=linked q m .B
    change y e.a=_ at r
    change y e.b=_ at t
    have l:y i=(w e).1*x i+(w e).2:=by unfold Box z at v;grind
    simp [orient3,wedge,point,r,t,l,name];grind
  obtain ⟨i,v,h⟩:=b.resolve_left (show a≠0 by grind)
  obtain ⟨c,p,x₀⟩:=scale_down a₀ (show (0:K)<1 by grind)
  refine ⟨(w e).1,(w e).2,c,by grind,elevate q _ _ _ (by grind),
    fun j r=>?_,⟨e,m,by apply Prod.ext <;> dsimp <;> grind⟩,i,v,?_⟩
  · change Box 1 (z j*c)
    rw [CommSemiring.mul_comm];exact rescale p x₀ (g _ r)
  change z i*c=1 ∨ z i*c= -1
  grind

end
end Array101.Reed
#print axioms Array101.Reed.uplift