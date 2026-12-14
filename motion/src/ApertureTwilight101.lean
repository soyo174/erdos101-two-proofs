import ApertureHorizonLine101
/- A moving polynomial test can be frozen on every narrow cluster, uniformly on all bounded angular data. -/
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

theorem Coupled.relay (cp:Supremum K) (g:Coupled f₂) (L R:K) (p:0<ε):
    ∃δ:K,0<δ ∧ ∀a b:ι→K,∀z:κ→K,
      (∀i,Box L (a i) ∧ Box δ (b i-a i)) → (∀i,Box R (z i)) →
      Box δ (f₂ b z) → Box ε (f₂ a z):=by
  apply Classical.byContradiction
  intro h
  let bad (n:Nat) (v:(ι→K)×(ι→K)×(κ→K)):=
      (∀i,Box L (v.1 i) ∧ Box (tiny K n) (v.2.1 i-v.1 i)) ∧
      (∀i,Box R (v.2.2 i)) ∧ Box (tiny K n) (f₂ v.2.1 v.2.2) ∧ ¬Box ε (f₂ v.1 v.2.2)
  have z (n:Nat):∃v,bad n v:=by
    apply Classical.byContradiction
    intro w
    apply h
    refine ⟨_,tiny_pos K n,?_⟩
    intro a b z r u t
    exact Classical.byContradiction fun e=>w ⟨(a,b,z),r,u,t,e⟩
  let v n:=(z n).choose
  have v₀ (n):bad n (v n):=(z n).choose_spec
  obtain ⟨a,u⟩:=follows_pack cp (L:=L) (P₂:=fun n=>(v n).1) (fun n i=>((v₀ n).1 i).1)
  obtain ⟨b,f⟩:=follows_pack cp (L:=R) (P₂:=fun n=>(v n).2.2) (fun n=>(v₀ n).2.1)
  have y:SequenceNear (fun n=>(v n).2.1) a :=
    fun i=>tiny_touch cp (u i) (free.all fun n=>((v₀ n).1 i).2)
  obtain ⟨d,dp,k⟩:=scale_down (w:=(3:K)) (by grind) p
  obtain ⟨n,aa,bb,cc⟩:=Ultra.exists_at
    (free.both (g y f d dp) (free.both (g u f d dp) (tiny_follows cp d dp)))
  have tu:=(v₀ n).2.2.1
  apply (v₀ n).2.2.2
  unfold Box at *
  grind

def lacquer (n:Nat) (h:Trio→(ι→K)→K) (c:ι→K) (θ:Role→K):K:=
  prism n (fun i=>h i c) (θ .A) (θ .B) (θ .C)

theorem lacquer_relay (a:∀i∈cube n,Polished (A₂ i)):Coupled (lacquer n A₂):=by
  intro P Q c z b v
  unfold lacquer prism
  refine stripe_limit ?_ (v .C)
  intro i hi
  refine stripe_limit ?_ (v .B)
  intro j hj
  refine stripe_limit ?_ (v .A)
  intro l hl
  exact (a (i,j,l) (in_cube.mpr ⟨hi,hj,hl⟩)).limit b

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem screen_lit (n:Nat) (p:0<n) (x:K):ScreenPoly K n (fun _ _=>x):=by
  have s:=ScreenPoly.mono (d:=n) x 0 0 (by omega)
  simpa only [Semiring.pow_zero,Semiring.mul_one] using s

theorem escaped (a:evasion g w' t (spinRole k .D) n (n+n) 1 ε)
    (p:j₂∈cube n) (q:¬Box η (c₂ j₂)) (hp:0<η) (ep:0<ε):
    ∃e∈t,¬Box (ε*η) (prism n c₂ (g (pick k .A e)) (g (pick k .B e)) (g (pick k .C e))):=by
  have nz:c₂ j₂≠0:=by intro u;apply q;rw [u];unfold Box;grind
  have l:η≤magnitude (c₂ j₂):=by
    unfold magnitude
    unfold Box at q
    split <;> grind
  have h:=a (fun i _ _=>c₂ i)
    ⟨fun i _=>screen_lit _ (by have: j₂.1<n := (in_cube.mp p).1;omega) _,
      j₂,p,0,0,nz⟩
  apply Classical.byContradiction
  intro no
  apply Nat.not_lt_of_ge _ h
  rw [Nat.one_mul]
  change t.length≤(List.filter _ t).length
  apply Nat.le_of_eq
  symm
  congr 1
  apply List.filter_eq_self.mpr
  intro e he
  apply _root_.decide_eq_true
  refine ⟨j₂,p,?_⟩
  simp only [next_spin]
  exact (show Box (ε*η) (prism n c₂ (g (pick k .A e)) (g (pick k .B e)) (g (pick k .C e)))
    from Classical.byContradiction (fun j=>no ⟨e,he,j⟩)).widen
      (by have:=OrderedRing.mul_nonneg (show 0≤ε by grind) (show 0≤magnitude (c₂ j₂)-η by grind);grind)

end
end Aperture101.Motion
