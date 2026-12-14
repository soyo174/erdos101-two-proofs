import ApertureMixer101
/- A uniform scalar mesh estimate, including the dimension-zero cap. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


namespace Borsuk
open Array101.Hol (count)
open Array101.Harp (dot)
variable {N:Nat}

variable {f g:List V→Bool} {a:V} {L:List V} {R:V→V} {μ:List V→V}
  {j n:Nat} {h:V→Prop} {color:V→Nat} {sgn:V→Bool} {b₀:Bool}
open Array101.Harp (unit Linear dot_linear)
variable {a₀ b₁:Vec K N} {q:Vec K N→K} {L₁ L₂:List (Vec K N)} {p:Fin (N+1)}
  {d₀ r₀ δ ε:K}
variable {a b:K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Fine (q:Vec K N→K) (d:K) (l:List (Vec K N)):Prop:=
  ∀x∈l,∀y∈l,q x-q y≤d

omit [LT K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Fine.weaken (h:Fine q a L₁) (t:a≤b) (p:L₂.Sublist L₁):Fine q b L₂:=
  fun x e y l=>Std.le_trans (h x (p.subset e) y (p.subset l)) t

def loss (ε:K):Nat→K
  | 0=>ε
  | n+1=>loss ε n*(2:K)⁻¹

theorem lose (n:Nat) (z:K):2*loss z (n+1)=loss z n:=by
  rw [loss];have a:=twice_inv K;grind

theorem guard_loss (e:0<ε) (n:Nat):0<loss ε n ∧ loss ε n≤ε:=by
  induction n with
  | zero=>simp only [loss];grind
  | succ j ih=>have b:=lose j ε;grind

theorem near_center (f:Linear q) (r:Fine q a L₁) (e:0<ε) (t:ε≤a):
    ∀v∈L₁,Box (a-loss ε L₁.length) (q (blend L₁)-q v):=by
  induction L₁ with
  | nil=>simp
  | cons x l ih=>
    have i:=guard_loss e l.length
    have j:=lose l.length ε
    intro v hv
    unfold Box
    rw [List.length_cons]
    cases l with
    | nil=>rw [List.mem_singleton.mp hv,blend];grind
    | cons y l=>
      have g:=lin_two f x y l
      have v₀:=r x (.head _) v hv
      have v₁:=r v hv x (.head _)
      rcases List.mem_cons.mp hv with rfl|m
      · have b:=extent (q:=q) (a:=q v-a) (b:=q v+a) (L₁:=y::l) f (by simp)
          (by
            intro z hz
            have c:=r v (.head _) z (.tail _ hz)
            have d:=r z (.tail _ hz) v (.head _)
            grind only)
        grind only
      have h:=ih (r.weaken (Std.le_refl _) (.cons x (.refl _))) v m
      unfold Box at h
      grind only

theorem Branch.thinner (p:Branch blend L₁ L₂) (f:Linear q) (r:Fine q a L₁)
    (e:0<ε) (t:ε≤a):Fine q (a-loss ε L₁.length) L₂:=by
  induction p with
  | base=>simp [Fine]
  | @step x l u z i m p ih=>
    have h:=ih (r.weaken (Std.le_refl _) i)
    have c:=near_center f r e t
    let d:=a-loss ε (x::l).length
    let o:=q (blend (x::l))
    have b:=p.extent (a:=o-d) (b:=o+d) f
      (by intro v e;have j:=c _ (i.subset e);unfold Box at j;unfold o d;grind only)
    have l₀:=guard_loss e (x::l).length
    have y:=lose l.length ε
    have l₁:=guard_loss e l.length
    rw [m] at h
    intro v hv w hw
    rcases List.mem_cons.mp hv with rfl|j <;>rcases List.mem_cons.mp hw with rfl|k
    · grind
    · have n:=b _ k;unfold o d at n;grind only
    · have n:=b _ j;unfold o d at n;grind only
    have n:=h v j w k
    rw [List.length_cons];grind only


theorem shrink (f:Linear q) (e:0<ε) (x:Inside blend k L₁ L₂)
    (r:Fine q (ε+(k:K)*loss ε L₁.length) L₁):Fine q ε L₂:=by
  induction x with
  | now=>rw [Semiring.natCast_zero] at r;exact r.weaken (by grind) (.refl _)
  | @more l t s k i u ih=>
    have a:=guard_loss e l.length
    have g:0≤(k:K):=by grind
    have h:=OrderedRing.mul_nonneg g (Std.le_of_lt a.1)
    have c:=i.thinner f r e (by rw [Semiring.natCast_succ];grind)
    apply ih
    rw [i.length]
    exact c.weaken (by rw [Semiring.natCast_succ];grind) (.refl _)

theorem mesh (cp:Supremum K) (N:Nat) (a:K) (e:0<ε):
    ∃k:Nat,∀q:Vec K N→K,Linear q→(∀i,Box a (q (unit i)))→
      ∀L,Cap anti (poleAt K N) N L→∀s,Inside blend k L s→Fine q ε s:=by
  have b:0<loss ε (N+1):=(guard_loss e _).1
  obtain ⟨k,n⟩:=Sundial.arch cp ((a+a)*(loss ε (N+1))⁻¹)
  have z:=Field.mul_inv_cancel (show loss ε (N+1)≠0 by grind)
  have h₁:=OrderedRing.mul_lt_mul_of_pos_right n b
  have ee:(a+a)*(loss ε (N+1))⁻¹*loss ε (N+1)=a+a:=by grind only
  have v:a+a≤ε+(k:K)*loss ε (N+1):=by grind
  refine ⟨k,?_⟩
  intro q h m L c s t
  apply shrink h e t
  rw [c.length]
  have base:∀u∈L,Box a (q u):=by
    intro u j
    obtain ⟨i,r,rfl|rfl⟩:=c.axis (Nat.le_refl _) u j
    · exact m i
    have w:=m i
    rw [lin_anti h]
    unfold Box at *;grind only
  intro x hx y hy
  have w:=base _ hx
  have g:=base _ hy
  unfold Box at w g
  grind only

end Borsuk

end
end Aperture101.Motion
