import ApertureHearth101
/- Real deformations at a finite-clock parameter reflect every vanishing determinant. -/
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

variable {σ:List V} {i₀ j₀ k₀:V} {X Y U₁ U₂:V→K}
def nudge (a:K) (X U₁:V→K) (i:V):K:=4*X i+a*U₁ i

structure Clock (D:Pen K) (a:K) (σ:List V) (X U₁:V→K):Prop where
  unit : D a=1
  left : ∀i∈σ,D (X i)=0
  right : ∀i∈σ,D (U₁ i)=0

theorem Clock.move (p:Clock D a σ X U₁) {i:V} (hi:i∈σ):
    D (nudge a X U₁ i)=U₁ i:=by
  have f:D (4:K)=0:=by rw [show (4:K)=1+1+1+1 by grind];simp only [D.add,D.one];grind
  unfold nudge
  rw [D.add,D.mul,D.mul,f,p.unit,p.left _ hi,p.right _ hi]
  grind

theorem Clock.equality (p:Clock D a σ X U₁) (ch:Unramified K)
    (hi:i₀∈σ) (hj:j₀∈σ)
    (h:nudge a X U₁ i₀=nudge a X U₁ j₀):X i₀=X j₀:=by
  have t:=congrArg D.fn h
  rw [p.move hi,p.move hj] at t
  have four:(4:K)≠0:=by have z:=ch 4 (by decide);rwa [←Semiring.ofNat_eq_natCast] at z
  unfold nudge at h
  rw [t] at h
  grind

theorem peel (ch:Unramified K) (q:x*y=z*w)
    (xx:D (D x)=0) (yy:D (D y)=0) (zz:D (D z)=0) (ww:D (D w)=0):
    (x-a*D x)*(y-a*D y)=(z-a*D z)*(w-a*D w):=by
  have m:=congrArg D.fn q
  have n:=congrArg D.fn m
  rw [D.mul,D.mul] at m
  simp only [D.mul,D.add,xx,yy,zz,ww] at n
  have f:(2:K)≠0:=by have t:=ch 2 (by decide);rwa [←Semiring.ofNat_eq_natCast] at t
  have t:D x*D y=D z*D w:=by grind only
  calc
    _=x*y-a*(D x*y+x*D y)+a*a*(D x*D y):=by grind only
    _=_:=by rw [m,t,q];grind only

theorem det_iff {X Y:V→K} {i j k:V}:
    orient3 (point X Y i) (point X Y j) (point X Y k)=0↔
    (X i-X k)*(Y j-Y k)=(X j-X k)*(Y i-Y k):=by
  simp [orient3,wedge,point]
  grind

theorem Clock.reflect (p:Clock D a σ X U₁) (q:Clock D a σ Y U₂)
    (ch:Unramified K) (hi:i₀∈σ) (hj:j₀∈σ) (hk:k₀∈σ)
    (h:orient3 (point (nudge a X U₁) (nudge a Y U₂) i₀)
      (point (nudge a X U₁) (nudge a Y U₂) j₀)
      (point (nudge a X U₁) (nudge a Y U₂) k₀)=0):
    orient3 (point X Y i₀) (point X Y j₀) (point X Y k₀)=0:=by
  have step {T U:V→K} (z:Clock D a σ T U) {i:V} (m:i∈σ):
      D (D (nudge a T U i-nudge a T U k₀))=0:=by
    rw [D.sub,z.move m,z.move hk,D.sub,z.right _ m,z.right _ hk];grind
  have d:=peel (a:=a) ch (det_iff.mp h) (step p hi) (step q hj) (step p hj) (step q hi)
  simp only [D.sub,p.move hi,p.move hj,p.move hk,q.move hi,q.move hj,q.move hk] at d
  unfold nudge at d
  have z:(16:K)≠0:=by have t:=ch 16 (by decide);rwa [←Semiring.ofNat_eq_natCast] at t
  apply det_iff.mpr
  grind only


theorem Clock.points (p:Clock D a σ X U₁) (q:Clock D a σ Y U₂) (ch:Unramified K)
    (u:DistinctPoints σ (point X Y)):
    DistinctPoints σ (point (nudge a X U₁) (nudge a Y U₂)):=by
  refine ⟨fun i _=>⟨2,by simp [point];grind⟩,?_⟩
  intro i hi j hj nij
  by_cases h:nudge a X U₁ i=nudge a X U₁ j
  · by_cases v:nudge a Y U₂ i=nudge a Y U₂ j
    · obtain ⟨f,g,ne⟩:=u.distinct _ hi _ hj nij
      have t:point X Y i=point X Y j:=by
        funext l
        simp only [point,p.equality ch hi hj h,q.equality ch hi hj v]
      exact False.elim (ne (by rw [t];unfold wedge;grind))
    exact ⟨1,2,by simp [wedge,point];grind⟩
  exact ⟨0,2,by simp [wedge,point];grind⟩

theorem Clock.thin (p:Clock D a σ X U₁) (q:Clock D a σ Y U₂) (ch:Unramified K)
    (th:ThinLines σ (point X Y)) (nd:σ.Nodup):
    ThinLines σ (point (nudge a X U₁) (nudge a Y U₂)):=by
  intro i hi j hj ne
  refine Nat.le_trans ?_ (th i hi j hj ne)
  rw [pop_filter,pop_filter]
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro k hk
  obtain ⟨u,v⟩:=List.mem_filter.mp hk
  exact List.mem_filter.mpr ⟨u,decide_eq_true (p.reflect q ch u hi hj (of_decide_eq_true v))⟩

theorem Clock.frame {E:List (Quad V)} {W:Quad V→K×K}
    (p:Clock D a σ X U₁) (q:Clock D a σ Y U₂) (ch:Unramified K)
    (g:FrameGraph σ E (point X Y))
    (sh:Net.Shines E (nudge a X U₁) (nudge a Y U₂) W)
    (ab:∀e∈E,nudge a X U₁ e.a≠nudge a X U₁ e.b):
    FrameGraph σ E (point (nudge a X U₁) (nudge a Y U₂)):=by
  refine ⟨⟨p.points q ch g.g.points,g.g.properE,g.g.vertices⟩,?_,g.nv,g.nd,g.uq,?_⟩
  · intro e he i hi
    exact graph_line (sh _ he e.a (.inl rfl)) (sh _ he e.b (.inr (.inl rfl)))
      (sh _ he i hi) (ab _ he)
  intro e he f hf ne
  obtain ⟨i,a₀,b₀⟩:=g.apart _ he _ hf ne
  have d:=g.g.vertices f hf
  exact ⟨i,a₀,fun m=>b₀ (p.reflect q ch (incident_mem g he a₀) d.1 d.2.1 m)⟩

end Parallel
end
end Aperture101.Motion
