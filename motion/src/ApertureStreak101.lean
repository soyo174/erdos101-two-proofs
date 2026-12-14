import ApertureBeads101
/- One common coefficient margin at every allowed rank, cyclic triple, and degree in a prescribed range. -/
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

def trackTags (m:Nat):List (Fin m×Bool):=
  ((List.finRange m).map (fun i=>(i,true))) ++ ((List.finRange m).map (fun i=>(i,false)))

theorem labels_length (m:Nat):(trackTags m).length=2*m:=by simp [trackTags];omega

theorem labels_full (i:Fin m×Bool):i∈trackTags m:=by
  rcases i with ⟨i,_|_⟩ <;> simp [trackTags]

theorem labels_fresh (m:Nat):(trackTags m).Nodup:=by
  have a (b:Bool) (l:List (Fin m)) (p:l.Nodup): (l.map (fun i=>(i,b))).Nodup:=by
    induction l with
    | nil=>simp
    | cons i l ih=>
      rw [List.map_cons,List.nodup_cons]
      obtain ⟨k,v⟩:=List.nodup_cons.mp p
      exact ⟨by simpa using k,ih v⟩
  apply List.nodup_append.mpr
  refine ⟨a _ _ (List.nodup_finRange _),a _ _ (List.nodup_finRange _),?_⟩
  intro x m y n
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp m
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp n
  simp

/-- Finite alignment of an integer lower cutoff and a positive upper cutoff. -/
theorem marshal {P:Nat→Nat→K→Prop} (N:Nat) (h:∀n≤N,∃a:Nat,∃b:K,0<b ∧
    ∀m≥a,∀c≤b,P n m c):∃a:Nat,∃b:K,0<b ∧ ∀n≤N,∀m≥a,∀c≤b,P n m c:=by
  induction N with
  | zero=>
    obtain ⟨a,b,p,z⟩:=h 0 (by omega)
    exact ⟨a,b,p,fun i g=>by rw [show i=0 by omega];exact z⟩
  | succ N ih=>
    obtain ⟨a,b,p,z⟩:=ih (fun i u=>h i (by omega))
    obtain ⟨d,e,q,w⟩:=h (N+1) (by omega)
    have t:∃r:K,0<r ∧ r≤b ∧ r≤e:=by
      by_cases m:b≤e
      · exact ⟨b,by grind⟩
      exact ⟨e,by grind⟩
    obtain ⟨r,j,r₁,r₂⟩:=t
    refine ⟨a+d,r,j,?_⟩
    intro i hi m hm c hc
    by_cases u:i≤N
    · exact z _ u m (by omega) c (Std.le_trans hc r₁)
    have:i=N+1:=by omega
    rw [this]
    exact w m (by omega) c (Std.le_trans hc r₂)

def season (D k n:Nat) (ε:K) (s:List V) (t:List (Quad V)) (x:V→K)
    (σ τ:Quad V→Fin (m+1)→K):Prop:=
  ∀f:ChartCoef K,presented (ilist n (2*m+3)) f→
    D*count t (fun e=>Box ε (ink n (fingers (trackTags m)) f (face k x σ τ e)))<s.length^2

def runway (V:Type) (J D:Nat) (L R:K) (m k n a:Nat) (ε:K):Prop:=
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K}
        {σ τ:Quad V→Fin (m+1)→K},
      a=s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      ArrayLift t x (List.finRange (m+1)) Y σ τ L→season D k n ε s t x σ τ

theorem run_one (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (lp:0≤L) (dp:0<D) (m k n:Nat):
    ∃a:Nat,∃b:K,0<b ∧ ∀u≥a,∀c≤b,runway V J D L R m k n u c:=by
  obtain ⟨N,_,ε,p,e⟩:=moving law cg bar cp rp jp k n lp (labels_fresh m) dp
  refine ⟨N,ε,p,?_⟩
  intro u j c b s t x y W Y σ τ v r g o q f i
  rw [←labels_length m] at i
  apply Nat.lt_of_le_of_lt _ (e (by omega) r g o q _ i)
  apply Nat.mul_le_mul_left
  apply count_mono
  exact fun _ _ h=>h.widen b

theorem run_many (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (lp:0≤L) (dp:0<D) (M k n:Nat):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧ ∀m≤M,∀j≤k,∀b≤n,∀v≥N,∀c≤ε,
      runway V J D L R m j b v c:=by
  have short (m j:Nat):∃a:Nat,∃w:K,0<w ∧ ∀u≥a,∀c≤w,∀b≤n,
      runway V J D L R m j b u c:=by
    obtain ⟨a,w,p,h⟩:=marshal (P:=fun b u c=>runway V J D L R m j b u c) n
      (fun b _=>run_one law cg bar cp rp jp lp dp m j b)
    exact ⟨a,w,p,fun _ g _ f _ r=>h _ r _ g _ f⟩
  have wide (m:Nat):∃a:Nat,∃w:K,0<w ∧ ∀u≥a,∀c≤w,∀j≤k,∀b≤n,
      runway V J D L R m j b u c:=by
    obtain ⟨a,w,p,h⟩:=marshal (P:=fun j u c=>∀b≤n,runway V J D L R m j b u c) k
      (fun j _=>short m j)
    exact ⟨a,w,p,fun _ g _ f _ r=>h _ r _ g _ f⟩
  obtain ⟨a,w,p,h⟩:=marshal (P:=fun m u c=>∀j≤k,∀b≤n,runway V J D L R m j b u c) M
    (fun m _=>wide m)
  exact ⟨a+1,by omega,w,p,fun _ m _ j _ b u r _ q=>h _ m u (by omega) _ q _ j _ b⟩

theorem springboard (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D) (n:Nat):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t x y W R→s.length^2≤J*t.length→
      ∃u:List V,∃F:List (Quad V),u.Sublist s ∧ F.Sublist t ∧ Raw u F x y W R ∧
        s.length≤2*J*u.length ∧ u.length^2≤2*J*F.length ∧ Strong u F J ∧
        ∃m:Nat,m≤4096*J ∧ ∃Y:V→Fin (m+1)→K,∃σ τ:Quad V→Fin (m+1)→K,
        Frame u F x Y J R ∧ ArrayLift F x (List.finRange (m+1)) Y σ τ (rack R) ∧
        ∀j≤3,∀b≤n,season D j b ε u F x σ τ:=by
  obtain ⟨a,_,w,p,h⟩:=run_many law cg bar cp rp jp (Std.le_of_lt (rack_pos rp)) dp
    (4096*J) 3 n
  refine ⟨2*J*(a+4*J)+1,by omega,w,p,?_⟩
  intro s t x y W g r den
  obtain ⟨u,hu,F,hF,z,size,d,q⟩:=strong r (by omega) den
  have m₀:a+4*J≤u.length:=Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_trans (Nat.le_succ _) g) size) (by omega)
  obtain ⟨m,b,Y,i⟩:=Array101.Harp.frame cp z q (by omega) jp
  obtain ⟨σ,τ,l⟩:=studio z i rp
  exact ⟨u,F,hu,hF,z,size,d,q,m,b,Y,σ,τ,i,l,
    fun _ j _ e=>h _ b _ j _ e u.length (by omega) w (Std.le_refl _) rfl z q i l⟩

end
end Aperture101.Motion
