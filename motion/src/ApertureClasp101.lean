import ApertureStreak101
/- Embedding arbitrary formal plotted polynomials in the bounded individual-degree script. -/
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

variable {κ':Type} {sk:(Fin m×Bool→K)→K} {Y₁ Y₂:Fin (m+1)→K}

variable {A₂:Trio→(ι→K)→K} {H₂:Trio→(Fin m×Bool→K)→K} {j₂:Trio} {c₂:Trio→K} {b₀:Role→K}

variable {f₄ g₄:ChartCoef K} {ℓ₀:List (Fin m×Bool)} {ℓ₂:List (ι⊕Role)}
  {v₀:Nat→(ι→K)→K}

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem ink_raise (n:Nat) (i:ι) (v:i∈ℓ) (f:ChartCoef K):
    ∃g:ChartCoef K,∀p:ι→K,ink (n+1) ℓ g p=p i*ink n ℓ f p:=by
  induction ℓ generalizing f with
  | nil=>simp at v
  | cons a l ih=>
    rcases List.mem_cons.mp v with q|q
    · subst i
      let F (j:Nat) (w:ExpKey):=if w∈ilist n l.length then f (j::w) else 0
      let g:ChartCoef K:=fun u=>match u with
      | []=>0
      | 0::_=>0
      | (j+1)::w=>F j w
      refine ⟨g,?_⟩
      intro p
      have e (j):script (n+1) (F j) (l.map p)=script n (fun w=>f (j::w)) (l.map p):=by
        apply script_pad (by omega)
        · intro w b;rw [List.length_map] at b;exact if_pos b
        intro w b;rw [List.length_map] at b;exact if_neg b
      have h:script (n+1) (fun _=>0) (l.map p)=0:=script_zero (fun _ _=>rfl)
      unfold ink
      rw [List.map_cons,script,script,stripe]
      change script (n+1) (fun _=>0) (l.map p)+stripe n (fun j=>script (n+1) (F j) (l.map p)) (p a)*p a=_
      simp only [h,e]
      grind
    have r (j:Nat):∃g:ChartCoef K,∀p:ι→K,ink (n+1) l g p=p i*ink n l (fun w=>f (j::w)) p:=
      ih q _
    let g:ChartCoef K:=fun u=>match u with
      | []=>0
      | j::w=>if j<n then (r j).choose w else 0
    refine ⟨g,?_⟩
    intro p
    unfold ink
    rw [List.map_cons,script,script,←stripe_scale]
    apply stripe_pad (by omega)
    · intro j b
      simp only [g,if_pos b]
      exact (r j).choose_spec p
    intro j b _
    simp only [g,if_neg (Nat.not_lt_of_ge b)]
    exact script_zero (fun _ _=>rfl)

theorem ink_fixed (n:Nat) (l:List ι) (c:K):
    ∃g:ChartCoef K,∀p:ι→K,ink (n+1) l g p=c:=by
  induction l with
  | nil=>exact ⟨fun _=>c,fun _=>rfl⟩
  | cons a l ih=>
    obtain ⟨g,h⟩:=ih
    refine ⟨spike 0 g,?_⟩
    intro p
    unfold ink at *
    rw [List.map_cons,spike_lift (by omega),h,Semiring.pow_zero,Semiring.mul_one]

theorem Tint.inked (a:Tint n fn) (p:∀i:ι,i∈ℓ):
    ∃g:ChartCoef K,∀w:ι→K,ink (n+1) ℓ g w=fn w:=by
  obtain ⟨_,h⟩:=a
  induction h with
  | @lit n c=>exact ink_fixed n ℓ c
  | sub _ _ u v=>
    obtain ⟨f,i⟩:=u
    obtain ⟨g,j⟩:=v
    refine ⟨fun k=>f k-g k,?_⟩
    intro w
    unfold ink at *
    rw [script_sub,i,j]
  | @ramp n i f _ _ a=>
    obtain ⟨g,j⟩:=a
    obtain ⟨r,u⟩:=ink_raise (n+1) i (p i) g
    exact ⟨r,fun a=>by rw [u,j]⟩

theorem Tint.raise (a:Tint n fn) (b:n≤m):Tint m fn:=by
  obtain ⟨_,h⟩:=a
  exact ⟨_,h.raise b⟩

theorem Tint.lit (c:K) :Tint n (fun _:ι→K=>c):=⟨_,.lit _⟩

theorem Tint.sum (a:Tint n f₃) (b:Tint n g₃):Tint n (fun p=>f₃ p+g₃ p):=by
  obtain ⟨_,h⟩:=a
  obtain ⟨_,f⟩:=b
  exact ⟨_,h.sum f⟩

theorem Tint.sub (a:Tint n f₃) (b:Tint n g₃):Tint n (fun p=>f₃ p-g₃ p):=by
  obtain ⟨_,h⟩:=a
  obtain ⟨_,f⟩:=b
  exact ⟨_,h.sub f⟩

theorem Tint.scale (a:Tint n f₃) (c:K):Tint n (fun p=>c*f₃ p):=by
  obtain ⟨_,h⟩:=a
  exact ⟨_,h.multiplier c⟩

theorem Tint.coord (i:ι):Tint 1 (fun p:ι→K=>p i):=by
  simpa only [Semiring.mul_one] using
    (show Tint (0+1) (fun p:ι→K=>p i*1) from ⟨_,.ramp _ (.lit _)⟩)

theorem Tint.mul (f:Tint n f₃) (g:Tint m g₃):Tint (n+m) (fun p=>f₃ p*g₃ p):=by
  obtain ⟨_,h⟩:=f
  induction h with
  | lit c=>exact (g.scale c).raise (by omega)
  | @sub n a b _ _ _ _ A B=>
    rw [show (fun p=>(a p-b p)*g₃ p)=(fun p=>a p*g₃ p-b p*g₃ p) by funext;grind]
    exact A.sub B
  | @ramp n i a _ _ u=>
    obtain ⟨_,v⟩:=u
    rw [show n+1+m=n+m+1 by omega]
    simp only [Semiring.mul_assoc]
    exact ⟨_,.ramp i v⟩

theorem Tint.alter {g:(κ→K)→ι→K} (f:Tint n f₃) (z:∀i,Tint 1 (fun p=>g p i)):
    Tint n (fun p=>f₃ (g p)):=by
  obtain ⟨_,h⟩:=f
  induction h with
  | lit c=>exact .lit c
  | sub _ _ a b=>exact a.sub b
  | ramp i _ a=>rw [Nat.add_comm];exact (z i).mul a

end algebra

end
end Aperture101.Motion
