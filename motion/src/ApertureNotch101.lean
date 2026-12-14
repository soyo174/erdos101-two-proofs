import ApertureClasp101
/- Intrinsic degree cutoff in a full frame, with the fourth angular variable deliberately absent. -/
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

variable {F₁:(Fin m→K)→K} {x₁ y₁:Fin m→K} {q₁:Nat}

abbrev Register (I:Type):= (I×Bool)⊕Option Bool

def rack3 (S T:ι→K) (x y z:K):Register ι→K
  | .inl (i,true)=>S i
  | .inl (i,false)=>T i
  | .inr none=>x
  | .inr (some false)=>y
  | .inr (some true)=>z

def reads (m:Nat):List (Register (Fin m)):=
  .inr (some true)::.inr (some false)::.inr none::(trackTags m).map Sum.inl

theorem reads_size (m:Nat):(reads m).length=2*m+3:=by simp [reads,labels_length]

theorem reads_all (i:Register (Fin m)):i∈reads m:=by
  rcases i with j|(_|(_|_)) <;> simp [reads,labels_full]

def audit (k:Nat) (x:V→K) (C D:Quad V→ι→K) (e:Quad V):Register ι→K:=
  rack3 (C e) (D e) (x (pick k .A e)) (x (pick k .B e)) (x (pick k .C e))

def depose (U:Quad V→Fin (m+1)→K) (e:Quad V) (i:Fin m):=U e i.succ

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [Field K] in
theorem audit_values (k:Nat) (x:V→K) (σ τ:Quad V→Fin (m+1)→K) (e:Quad V):
    (reads m).map (audit k x (depose σ) (depose τ) e)=
    (fingers (trackTags m)).map (face k x σ τ e):=by
  simp only [reads,fingers,List.map_cons,List.map_map]
  suffices (trackTags m).map (audit k x (depose σ) (depose τ) e ∘ Sum.inl)=
      (trackTags m).map (face k x σ τ e ∘ Sum.inl) by rw [this];rfl
  apply List.map_congr_left
  rintro ⟨i,_|_⟩ _ <;> rfl

variable {p₁:(Register (Fin m)→K)→K} {C₁ D₁:Quad V→Fin m→K}

def regularSet (n k D:Nat) (s:List V) (t:List (Quad V)) (x:V→K) (C E:Quad V→ι→K):Prop:=
  ∀p:(Register ι→K)→K,Tint n p→(∃a,p a≠0)→
    D*count t (fun e=>p (audit k x C E e)=0)<s.length^2

theorem season.regular (h:season D k (n+1) ε s t g σ₀ τ₀) (ep:0<ε):
    regularSet n k D s t g (depose σ₀) (depose τ₀):=by
  rintro p b ⟨a,u⟩
  obtain ⟨f,e⟩:=b.inked reads_all
  have t₀:∃i∈ilist (n+1) (2*m+3),f i≠0:=by
    apply Classical.byContradiction
    intro no
    apply u
    rw [←e a]
    apply script_zero
    intro i j
    rw [List.length_map,reads_size] at j
    exact Classical.byContradiction fun q=>no ⟨i,j,q⟩
  obtain ⟨c,v⟩:=polish t₀
  apply Nat.lt_of_le_of_lt _ (h _ v)
  apply Nat.mul_le_mul_left
  apply count_mono
  intro i _ b
  rw [←e] at b
  unfold ink at b ⊢
  rw [←audit_values k g σ₀ τ₀ i,script_scale,b]
  unfold Box
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem regularSet.defines (h:regularSet n k D s t g C₁ D₁) (p:Tint n p₁)
    (v:s.length^2≤D*count t (fun e=>p₁ (audit k g C₁ D₁ e)=0)) (a:Register (Fin m)→K):
    p₁ a=0:=by
  apply Classical.byContradiction
  intro u
  exact Nat.not_lt_of_ge v (h p₁ p ⟨a,u⟩)

theorem regular_frame (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D) (k n:Nat):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t x y W R→Strong s t J→
      ∃m:Nat,m≤4096*J ∧ ∃Y:V→Fin (m+1)→K,∃σ τ:Quad V→Fin (m+1)→K,
        Frame s t x Y J R ∧ ArrayLift t x (List.finRange (m+1)) Y σ τ (rack R) ∧
        regularSet n k D s t x (depose σ) (depose τ):=by
  obtain ⟨N,p,ε,q,w⟩:=run_many law cg bar cp rp jp (Std.le_of_lt (rack_pos rp)) dp
    (4096*J) k (n+1)
  refine ⟨N+4*J,by omega,?_⟩
  intro s t x y W g r st
  obtain ⟨m,b,Y,i⟩:=Array101.Harp.frame cp r st (by omega) jp
  obtain ⟨σ,τ,l⟩:=studio r i rp
  exact ⟨m,b,Y,σ,τ,i,l,(w _ b k (Nat.le_refl _) _ (Nat.le_refl _) s.length (by omega)
    _ (Std.le_refl _) rfl r st i l).regular q⟩

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem Tint.linear {g:(ι→K)→Fin m→K} (h:Linear F₁)
    (a:∀i,Tint n (fun p=>g p i)):Tint n (fun p=>F₁ (g p)):=by
  have s (l:List (Fin m)):Tint n (fun p=>Variation.tot l (fun i=>F₁ (Array101.Harp.unit i)*g p i)):=by
    induction l with
    | nil=>exact .lit _
    | cons i l ih=>exact ((a i).scale _).sum ih
  rw [show (fun p=>F₁ (g p))=(fun p=>Array101.Harp.dot
    (fun i=>F₁ (Array101.Harp.unit i)) (g p)) by funext p;exact h.dot_units _]
  exact s _

theorem rack3_linear {C E:(κ→K)→ι→K} {a b c:(κ→K)→K}
    (h:∀i,Tint 1 (fun p=>C p i)) (l:∀i,Tint 1 (fun p=>E p i))
    (u:Tint 1 a) (v:Tint 1 b) (w:Tint 1 c)
    (i:Register ι):Tint 1 (fun p=>rack3 (C p) (E p) (a p) (b p) (c p) i):=by
  rcases i with ⟨j,_|_⟩|(_|(_|_))
  · exact l _
  · exact h _
  · exact u
  · exact v
  exact w
end algebra

end
end Aperture101.Motion
