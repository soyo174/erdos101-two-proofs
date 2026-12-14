import ApertureGlow101
/- Restoring unit gaps in a chart normalized over a field of slopes. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Parallel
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

variable {C:K} {j₀ k₀ q₀:V} {B:Nat}

def face (X Y:V→K) (W:Quad V→K×K) (p₀:V) (u:K) (e:Quad V):K×K:=
  ((W e).1,origin X Y W p₀ u e)

theorem normal_eq (j:u≠0)
    (h:normal X p₀ u q₀=normal X p₀ u k₀):X q₀=X k₀:=by
  unfold normal at h
  grind

theorem normal_det (j:u≠0)
    (h:orient3 (point (normal X p₀ u) (normal Y p₀ u) q₀)
      (point (normal X p₀ u) (normal Y p₀ u) j₀)
      (point (normal X p₀ u) (normal Y p₀ u) k₀)=0):
    orient3 (point X Y q₀) (point X Y j₀) (point X Y k₀)=0:=by
  have t:=det_iff.mp h
  apply det_iff.mpr
  unfold normal at t
  have g:((X q₀-X k₀)*(Y j₀-Y k₀)-(X j₀-X k₀)*(Y q₀-Y k₀))*(u*u)=0:=by grind only
  have y:u*u≠0:=by grind
  clear t
  grind

theorem normal_pts (j:u≠0) (s:DistinctPoints σ (point X Y)) (p:V):
    DistinctPoints σ (point (normal X p u) (normal Y p u)):=by
  refine ⟨fun i _=>⟨2,by simp [point];grind⟩,?_⟩
  intro i hi k hk ne
  by_cases h:normal X p u i=normal X p u k
  · by_cases v:normal Y p u i=normal Y p u k
    · obtain ⟨f,g,t⟩:=s.distinct _ hi _ hk ne
      have r:point X Y i=point X Y k:=by
        funext l
        simp only [point,normal_eq j h,normal_eq j v]
      exact False.elim (t (by rw [r];unfold wedge;grind))
    exact ⟨1,2,by simp [wedge,point];grind⟩
  exact ⟨0,2,by simp [wedge,point];grind⟩

theorem normal_thin (z:u≠0) (th:ThinLines σ (point X Y)) (nd:σ.Nodup) (p:V):
    ThinLines σ (point (normal X p u) (normal Y p u)):=by
  intro i hi j hj ne
  refine Nat.le_trans ?_ (th i hi j hj ne)
  rw [pop_filter,pop_filter]
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro k hk
  obtain ⟨b,v⟩:=List.mem_filter.mp hk
  exact List.mem_filter.mpr ⟨b,decide_eq_true (normal_det z (of_decide_eq_true v))⟩

theorem normal_frame (z:u≠0) (g:FrameGraph σ E (point X Y))
    (sh:Net.Shines E (normal X p₀ u) (normal Y p₀ u) (face X Y W p₀ u))
    (ab:∀e∈E,normal X p₀ u e.a≠normal X p₀ u e.b):
    FrameGraph σ E (point (normal X p₀ u) (normal Y p₀ u)):=by
  refine ⟨⟨normal_pts z g.g.points _,g.g.properE,g.g.vertices⟩,?_,g.nv,g.nd,g.uq,?_⟩
  · intro e he i hi
    exact graph_line (sh _ he e.a (.inl rfl)) (sh _ he e.b (.inr (.inl rfl)))
      (sh _ he i hi) (ab _ he)
  intro e he f hf ne
  obtain ⟨i,a₀,b₀⟩:=g.apart _ he _ hf ne
  exact ⟨i,a₀,fun m=>b₀ (normal_det z m)⟩

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem normal_raw (r:Raw σ E X Y W R) (p:p₀∈σ) (l:1≤u) (h:u≤C):
    Raw σ E (normal X p₀ u) (normal Y p₀ u) (face X Y W p₀ u) ((R+R)*C):=by
  have nz:u≠0:=by grind
  have d:0≤u:=by grind
  have sh:Net.Shines E (normal X p₀ u) (normal Y p₀ u) (face X Y W p₀ u):=by
    intro e he i hi
    exact Array101.Wave.Lift.on (normalize r p₀ u) he hi
  have i (j k:V) (w:X j+1≤X k):normal X p₀ u j+1≤normal X p₀ u k:=by
    have v:=OrderedRing.mul_le_mul_of_nonneg_right w d
    unfold normal
    grind
  have gp:Gap Net.dots E (normal X p₀ u):=by
    intro e he f hf
    have w:=r.gp _ he _ hf
    exact ⟨i _ _ w.1,i _ _ w.2.1,i _ _ w.2.2⟩
  have ab (e:Quad V) (he:e∈E):normal X p₀ u e.a≠normal X p₀ u e.b:=by
    have z:normal X p₀ u e.a+1≤normal X p₀ u e.b:=(gp _ he _ he).1
    grind
  refine ⟨normal_frame nz r.gr sh ab,normal_thin nz r.th r.gr.nv _,sh,gp,?_⟩
  intro i hi
  have y:Box (R+R) (X i-X p₀):=by
    have t:=r.bx _ hi;have z:=r.bx _ p
    unfold Box at *;grind
  exact y.prod (show Box C u by unfold Box;grind)

theorem zoom_window (r:Raw σ E X Y W R) (b:Base S) (h:∀e∈E,S (W e).1)
    (v:Settled σ E X Y W) (e:e₀∈E) (c:S C) (z:R+R≤C):
    ∃u:K,1≤u ∧ u≤C ∧ ∀i∈σ,
      S (normal X e₀.a u i) ∧ S (normal Y e₀.a u i):=by
  have p:e₀.a∈σ:=designate r.gr .A _ e
  have q:e₀.b∈σ:=designate r.gr .B _ e
  have g:X e₀.a+1≤X e₀.b:=(r.gp _ e _ e).1
  have d:X e₀.b-X e₀.a≤C:=by
    have a:=r.bx _ p
    have f:=r.bx _ q
    unfold Box at *
    grind
  let t:=(X e₀.b-X e₀.a)⁻¹
  have nt:0<t:=invpositive (by grind)
  have eq:(X e₀.b-X e₀.a)*t=1:=Field.mul_inv_cancel (by grind)
  have l:1≤C*t:=by
    have :=OrderedRing.mul_le_mul_of_nonneg_right d (Std.le_of_lt nt)
    grind
  have m:C*t≤C:=by
    have :=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤X e₀.b-X e₀.a by grind) (Std.le_of_lt nt)
    have j:t≤1:=by grind
    have :=OrderedRing.mul_le_mul_of_nonneg_left j (show 0≤C by grind)
    grind
  refine ⟨C*t,l,m,?_⟩
  intro i hi
  have old:= (v.from_slopes r b h p q (by grind)).1 i hi
  have w (G:V→K) (u:S (normal G e₀.a t i)):S (normal G e₀.a (C*t) i):=by
    rw [show normal G e₀.a (C*t) i=C*normal G e₀.a t i by unfold normal;grind]
    exact b.mul c u
  exact ⟨w _ old.1,w _ old.2⟩
end Parallel
end
end Aperture101.Motion
