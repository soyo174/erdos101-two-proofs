import ApertureCobbles101
/- Every prescribed triple is uniformly algebraically free, with center-dependent coefficients. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

variable {q':Quad V→V} {P₂:K→K→K} {p₀:K×K}
    {L₀ L₁':V→List (K×K)} {ℓ:List (K×K)}

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

open Array101.Abel Array101.Abel.Palette
variable {θ:Role→K} {α:Nat→Role→K} {S:K→Prop} {L:Nat→List K} {i₀ i₁ i₂:Nat}

variable {M₀:Index3→K} {C₀:Nat→Index3→K}


variable {o:Role}

variable {G:Trio→K→K→K} {j:Trio}

theorem glimpse_one (z:0<δ) (h:instanceAt x w k δ o G e) (a:j∈cube k):
    local_hit o k δ (fun i=>G i.2 (w e).1 (w e).2) (anglesAt x e) ∨
      onCurve (G j) w e:=by
  by_cases b:onCurve (G j) w e
  · exact .inr b
  left
  refine ⟨fun p=>⟨j,a,b⟩,?_⟩
  obtain ⟨i,f,r⟩:=h
  by_cases n:G i (w e).1 (w e).2=0
  · refine ⟨j,a,b,?_⟩
    apply r.widen
    rw [n]
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (Std.le_of_lt z)
    unfold magnitude;split <;> split <;> grind
  exact ⟨i,f,n,r⟩

theorem granted (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (o:Role) (B D Q k d:Nat) (b:0<B) (d₀:0<D) (q:0<Q):
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K},
      Spray A (B:K) H D I t x y w X Y W → N<t.length →
      edgeLimit (2*Q) d D*edgeLimit (2*Q) d D≤I →
      evasion x w t o k d Q δ:=by
  obtain ⟨N,δ,u,g⟩:=near_single law cg bar cp o B D (2*Q) k (d+d) b d₀ (by omega)
  refine ⟨N,δ,u,?_⟩
  intro A I H t x y w X Y W s n z G f
  let M:=fun (i:Index3) (e:Quad V)=>G i.2 (w e).1 (w e).2
  let P:=fun e=>local_hit o k δ (fun j=>M j e) (anglesAt x e)
  let v:=part t P
  have sub:v.Sublist t:=List.filter_sublist
  have a:2*Q*count t P<t.length:=g (M:=M) s n sub
    (fun i b=>(along s (fun _=>.inl rfl) (f.1 i.2 (in_sector.mp b))).restrict sub.subset)
    (fun i b=>(along s (fun _=>.inr (.inl rfl)) (f.1 i.2 (in_sector.mp b))).restrict sub.subset)
    (fun _ b=>(mem.mp b).2)
  obtain ⟨j,m,h⟩:=f.2
  have fees:2*Q*count t (onCurve (G j) w)<t.length:=
    anti_curve s (by omega) z (f.1 j m) h
  have l:=Radar.count_union (p:=instanceAt x w k δ o G) (q:=P) (w:=onCurve (G j) w) t
    (fun _ _ r=>glimpse_one u r m)
  have w₀:=Nat.mul_le_mul_left Q l
  rw [Nat.mul_add] at w₀
  rw [Nat.mul_assoc] at a fees
  change Q*count t (instanceAt x w k δ o G) ≤ Q*count t P+Q*count t (onCurve (G j) w) at w₀
  omega

theorem sunlit (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (b:0<B) (g:Flow V (B:K) D H):
    ∃J:Nat,0<J ∧ ∀o:Role,∀Q k d:Nat,∃δ:K,0<δ ∧
      ∀I N:Nat,∃t:List (Quad V),∃ x y w X Y W,
        N<t.length ∧ Spray free (B:K) H J I t x y w X Y W ∧ evasion x w t o k d Q δ:=by
  obtain ⟨J,p,h⟩:=spray cp g
  refine ⟨J,p,?_⟩
  intro o Q k d
  obtain ⟨z,δ,l,v⟩:=granted law cg bar cp o B J (Q+1) k d b p (Nat.succ_pos _)
  refine ⟨δ,l,?_⟩
  intro I N
  let L:=edgeLimit (2*(Q+1)) d J
  obtain ⟨t,x,y,w,X,Y,W,j,b⟩:=h (I+L*L+1) (N+z) (by omega)
  have ki:=v b (by omega) (by unfold L at *;omega)
  refine ⟨_,_,_,_,_,_,_,by omega,b.trim (by omega),?_⟩
  intro G l₀
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ Q)) (ki G l₀)

end
end Aperture101.Glint
