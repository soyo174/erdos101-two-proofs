import ApertureIncidenceMeter101
import ApertureSkeleton101
/- A point-count saving for every nonzero curve simultaneously over all small children. -/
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

def onCurve (P:K→K→K) (w:Quad V→K×K) (e:Quad V):=P (w e).1 (w e).2=0

def toll (d D:Nat):= 2*(d+d)*D + 2*(d+d)*D + d*d*(d*d)

theorem indivisible (g:Spray A R H D I t x y w X Y W) (a:k*k≤I)
    (p:ScreenPoly K d P₂) (r:liveCurve P₂) :
    k*count t (onCurve P₂ w)≤toll d D*t.length:=by
  obtain ⟨_,s,z,u,_⟩:=Ultra.exists_at g.native_chart
  obtain ⟨ℓ,hl,b⟩:=p.knots r x y
  obtain ⟨L,b' ,c⟩:=p.covers x y
  have n:t.length ≤ s.length*s.length:=by
    rw [←Nat.pow_two];exact (Physical.sides z.gr).2.2
  let good:=fun e:Quad V=>fun i=>w e∈L i
  let left:=fun e:Quad V=>good e e.a ∧ good e e.c
  let right:=fun e:Quad V=>good e e.b ∧ good e e.d
  let dots':=fun e=>w e∈ℓ
  have sum:count t (onCurve P₂ w)≤count t left+count t right+count t dots':=by
    rw [count_total,count_total,count_total,count_total,←total_plus,←total_plus]
    apply total_mono
    intro e j
    have h:onCurve P₂ w e→left e ∨ right e ∨ dots' e:=by
      intro o
      have f (i:V) (m:Hit dots e i) (no:¬good e i):frozen P₂ (x i) (y i):=
        Classical.byContradiction fun h=>no (c i (w e) (g.rows e j _ m) o h)
      have q:=g.rows e j
      have s:=g.sample.gap _ j _ j
      have xa:x e.a+1≤x e.b:=s.1
      have xb:x e.b+1≤x e.c:=s.2.1
      have xc:x e.c+1≤x e.d:=s.2.2
      have za:=q e.a (.inl rfl)
      have zb:=q e.b (.inr (.inl rfl))
      have zc:=q e.c (.inr (.inr (.inl rfl)))
      have zd:=q e.d (.inr (.inr (.inr rfl)))
      have ha:=f e.a (.inl rfl)
      have hb:=f e.b (.inr (.inl rfl))
      have hc:=f e.c (.inr (.inr (.inl rfl)))
      have hd:=f e.d (.inr (.inr (.inr rfl)))
      have rab:=b za zb (by grind)
      have rad:=b za zd (by grind)
      have rcb:=b zc zb (by grind)
      have rcd:=b zc zd (by grind)
      unfold left right dots';grind
    unfold yes
    split <;> split <;> split <;> split <;> grind
  have l:k*count t left≤2*(d+d)*D*t.length:=
    two_lines g a s n u (v:=part t left) List.filter_sublist
      (fun _ i=>(z.gr.g.vertices _ (mem.mp i).1).1)
      (fun _ i=>(z.gr.g.vertices _ (mem.mp i).1).2.2.1)
      g.sample.ac b' b' (fun _ i=>(mem.mp i).2.1) (fun _ i=>(mem.mp i).2.2)
  have r:k*count t right≤2*(d+d)*D*t.length:=
    two_lines g a s n u (v:=part t right) List.filter_sublist
      (fun _ i=>(z.gr.g.vertices _ (mem.mp i).1).2.1)
      (fun _ i=>(z.gr.g.vertices _ (mem.mp i).1).2.2.2)
      g.sample.bd b' b' (fun _ i=>(mem.mp i).2.1) (fun _ i=>(mem.mp i).2.2)
  have k₀:k≤I:=Nat.le_trans (Nat.le_mul_self k) a
  have f:k*count t dots'≤d*d*(d*d)*t.length:=Nat.le_trans
    (pins g k₀ (v:=part t dots') (ℓ:=ℓ) List.filter_sublist (fun _ i=>(mem.mp i).2))
    (Nat.mul_le_mul_right _ hl)
  apply Nat.le_trans (Nat.mul_le_mul_left _ sum)
  rw [toll,Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add l r) f

def edgeLimit (Q d D:Nat) := Q*toll d D+1

theorem anti_curve (g:Spray A R H D I t x y w X Y W) (tp:0<t.length)
    (a:edgeLimit Q d D*edgeLimit Q d D≤I)
    (p:ScreenPoly K d P₂) (r:liveCurve P₂):
    Q*count t (onCurve P₂ w)<t.length:=by
  have u:=indivisible g a p r
  apply Nat.lt_of_mul_lt_mul_left (a:=edgeLimit Q d D)
  have eq:edgeLimit Q d D * (Q*count t (onCurve P₂ w)) =
      Q*(edgeLimit Q d D *count t (onCurve P₂ w)):=by grind
  rw [eq]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left Q u)
  rw [←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) tp

end
end Aperture101.Glint
