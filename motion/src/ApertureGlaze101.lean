import ApertureMirage101
/- Closure of the finite-degree classes under arithmetic, and jointly continuous two-block polynomials. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

open Array101.Wave (Strong Lift Normed force full slice strong)
open Net (rad)
variable {c₁ d₁:Quad V→K} {z₁:V→K} {L:K}


open Array101.Wave (Safe slide pick_small)
open Day (local_pair cost OrderedFieldView)
open Net (Shines)
variable {ι:Type} {ℓ:List ι} {U':List V} {σ τ:Quad V→ι→K} {Y':V→ι→K}

variable {F':ViewTest ι K} {p q:ι→K} {fn:(ι→K)→K} {grd:(ι→K)→(ι→K)→K}
    {Q:Nat} {o:Role} {β:ι→K} {a₁ b₁:Nat→ι→K} {u₁:Nat→K}

open Array101.Harp (Frame Linear toll toll_pos)
open Array101.Abel (charge selected)
open Net (rad_box)
open Burst (mag_mul mag_nonneg)
variable {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K} {j':Role}
  {q₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K} {G₀:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ:Type} {f₂:(ι→K)→(κ→K)→K} {P₂:Nat→ι→K} {Q₂:Nat→κ→K}
  {a₂:ι→K} {b₂:κ→K} {p₀:Fin (m+1)→K} {f₁:(ι→K)→(Fin (m+1)→K)→K}
  {Φ:(ι→K)→Prop} {o₀:Role} {x₀ y₀:K}

variable {f₃ g₃:(ι→K)→K} {g₂:(ι→K)→(κ→K)→K}
    {ψ:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

def Polished (f:(ι→K)→K):Prop:=∃n:Nat,Tint n f

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem Polished.lit (a:K):Polished (fun _:ι→K=>a):=⟨0,_,.lit _⟩

theorem Polished.sub (f:Polished f₃) (g:Polished g₃):Polished (fun p=>f₃ p-g₃ p):=by
  obtain ⟨n,_,l⟩:=f
  obtain ⟨m,_,r⟩:=g
  exact ⟨n+m,_,.sub (l.raise (by omega)) (r.raise (by omega))⟩

theorem Polished.sum (f:Polished f₃) (g:Polished g₃):Polished (fun p=>f₃ p+g₃ p):=by
  obtain ⟨n,_,l⟩:=f
  obtain ⟨m,_,r⟩:=g
  exact ⟨n+m,_,(l.raise (by omega)).sum (r.raise (by omega))⟩

theorem Polished.scale (f:Polished f₃) (a:K):Polished (fun p=>a*f₃ p):=by
  obtain ⟨n,_,l⟩:=f
  exact ⟨n,_,l.multiplier a⟩

theorem Polished.ramp (f:Polished f₃) (i:ι):Polished (fun p=>p i*f₃ p):=by
  obtain ⟨n,_,l⟩:=f
  exact ⟨n+1,_,.ramp i l⟩

theorem Polished.coord (i:ι):Polished (fun p:ι→K=>p i):=by
  simpa only [Semiring.mul_one] using (Polished.lit (1:K)).ramp i

theorem Polished.mul (f:Polished f₃) (g:Polished g₃):Polished (fun p=>f₃ p*g₃ p):=by
  obtain ⟨n,_,h⟩:=f
  induction h with
  | lit c=>exact g.scale c
  | @sub n a b _ _ _ _ A B=>
    rw [show (fun p=>(a p-b p)*g₃ p)=(fun p=>a p*g₃ p-b p*g₃ p) by funext;grind]
    exact A.sub B
  | @ramp n i a _ _ u=>
    simp only [Semiring.mul_assoc]
    exact u.ramp i

theorem Polished.pow (f:Polished f₃) (n:Nat):Polished (fun p=>f₃ p^n):=by
  induction n with
  | zero=>simp only [Semiring.pow_zero];exact .lit _
  | succ n ih=>simp only [Semiring.pow_succ];exact ih.mul f

theorem Polished.replace {g:(κ→K)→ι→K} (f:Polished f₃) (z:∀i,Polished (fun p=>g p i)):
    Polished (fun p=>f₃ (g p)):=by
  obtain ⟨n,_,h⟩:=f
  induction h with
  | lit c=>exact .lit c
  | sub _ _ a b=>exact a.sub b
  | ramp i _ a=>exact (z i).mul a

end algebra

theorem Polished.limit (f:Polished f₃) (a:SequenceNear P₂ a₂):
    Follows free (fun n=>f₃ (P₂ n)) (f₃ a₂):=by
  obtain ⟨_,_,h⟩:=f
  exact (h.limit a a).1

structure Joined (F:(ι→K)→(κ→K)→K):Prop where
  flow:Coupled F
  left:∀q, Polished (fun p=>F p q)
  right:∀p,Polished (F p)

theorem Joined.scalar (v:K):Joined (fun _:ι→K=>fun _:κ→K=>v):=
  ⟨fun _ _=>Follows.fixed free v,fun _=>.lit _,fun _=>.lit _⟩

theorem Joined.lift₁ (h:Polished f₃):Joined (fun p=>fun _:κ→K=>f₃ p):=
  ⟨fun a _=>h.limit a,fun _=>h,fun _=>.lit _⟩

theorem Joined.lift₂ {f:(κ→K)→K} (h:Polished f):Joined (fun _:ι→K=>f):=
  ⟨fun _ a=>h.limit a,fun _=>.lit _,fun _=>h⟩

theorem Joined.sub (f:Joined f₂) (g:Joined g₂):Joined (fun x y=>f₂ x y-g₂ x y):=
  ⟨fun a b=>(f.flow a b).sub (g.flow a b),fun _=>(f.left _).sub (g.left _),
    fun _=>(f.right _).sub (g.right _)⟩

theorem Joined.sum (f:Joined f₂) (g:Joined g₂):Joined (fun x y=>f₂ x y+g₂ x y):=
  ⟨fun a b=>follows_add (f.flow a b) (g.flow a b),fun _=>(f.left _).sum (g.left _),
    fun _=>(f.right _).sum (g.right _)⟩

theorem Joined.mul (f:Joined f₂) (g:Joined g₂):Joined (fun x y=>f₂ x y*g₂ x y):=
  ⟨fun a b=>(f.flow a b).prod (g.flow a b),fun _=>(f.left _).mul (g.left _),
    fun _=>(f.right _).mul (g.right _)⟩

theorem Joined.pow (f:Joined f₂) (n:Nat):Joined (fun x y=>f₂ x y^n):=by
  induction n with
  | zero=>simp only [Semiring.pow_zero];exact .scalar _
  | succ n ih=>simp only [Semiring.pow_succ];exact ih.mul f

end
end Aperture101.Motion
