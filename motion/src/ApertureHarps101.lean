import ApertureFlaring101
/- Trivariate angular probes with a polynomial in arbitrary selected line coordinates. -/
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

def ink (n:Nat) (l:List ι) (f:ChartCoef K) (p:ι→K):=script n f (l.map p)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tint_line (p:∀i<n,Polished (v₀ i)) (j:ι):
    Polished (fun q=>stripe n (fun i=>v₀ i q) (q j)):=by
  induction n generalizing v₀ with
  | zero=>exact .lit _
  | succ n ih=>
    exact (p 0 (by omega)).sum ((ih (v₀:=fun i=>v₀ (i+1))
      (fun i u=>p _ (by omega))).mul (Polished.coord j))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tint_ink (n:Nat) (l:List ι) (f:ChartCoef K):Polished (ink n l f):=by
  induction l generalizing f with
  | nil=>exact .lit _
  | cons j l ih=>exact tint_line (v₀:=fun i=>ink n l (fun b=>f (i::b))) (fun _ _=>ih _) j

theorem ink_nonzero (h:ℓ.Nodup) (a:∃j∈ilist n ℓ.length,f₄ j≠0):∃p,ink n ℓ f₄ p≠0:=by
  induction ℓ generalizing f₄ with
  | nil=>
    obtain ⟨j,u,v⟩:=a
    rw [List.mem_singleton.mp u] at v
    exact ⟨fun _=>0,v⟩
  | cons i l ih=>
    obtain ⟨j,u,v⟩:=a
    obtain ⟨z,j₁,q,j₂,rfl⟩:=in_ilist.mp u
    obtain ⟨b,k⟩:=ih (f₄:=fun r=>f₄ (z::r)) (List.nodup_cons.mp h).2 ⟨q,j₂,v⟩
    obtain ⟨x,p⟩:=nonzero_stripe (c₀:=fun z=>ink n l (fun r=>f₄ (z::r)) b) j₁ k
    let c:ι→K:=fun j=>if j=i then x else b j
    have t:l.map c=l.map b:=by
      apply List.map_congr_left
      intro a ha
      have u:a≠i:=fun j=>(List.nodup_cons.mp h).1 (j ▸ ha)
      simp [c,u]
    refine ⟨c,?_⟩
    simp only [ink,List.map_cons,t,show c i=x by simp [c],script]
    exact p

def rub (n:Nat) (l:List ι) (f:ChartCoef K) (i:Trio):=ink n l (behind f i)

theorem rub_nonzero (h:ℓ.Nodup) (a:∃j∈ilist n (ℓ.length+3),f₄ j≠0):
    ∃i∈cube n,∃p,rub n ℓ f₄ i p≠0:=by
  obtain ⟨k,w,q⟩:=a
  obtain ⟨r,u,k₁,h₁,rfl⟩:=in_ilist.mp w
  obtain ⟨s,v,k₂,h₂,rfl⟩:=in_ilist.mp h₁
  obtain ⟨t,m,k₃,h₃,rfl⟩:=in_ilist.mp h₂
  exact ⟨(r,s,t),in_cube.mpr ⟨u,v,m⟩,ink_nonzero h ⟨k₃,h₃,q⟩⟩

def fingers (l:List ι):List (ι⊕Role):=.inr .C::.inr .B::.inr .A::l.map Sum.inl

def face (k:Nat) (x:V→K) (σ τ:Quad V→Fin (m+1)→K) (e:Quad V):(Fin m×Bool⊕Role)→K:=
  Sum.elim (bundle (σ e) (τ e)) (fun o=>x (pick k o e))

theorem canvas_ink (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (k:Nat) (L:K) (h:ℓ₀.Nodup)
    (u:∃i∈ilist n (ℓ₀.length+3),f₄ i≠0) (a:0<D):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K}
        {σ τ:Quad V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      ArrayLift t x (List.finRange (m+1)) Y σ τ L→
      D*count t (fun e=>Box ε (ink n (fingers ℓ₀) f₄ (face k x σ τ e)))<s.length^2:=by
  obtain ⟨N,p,ε,b,f⟩:=canvas law cg bar cp rp jp k L (fun i _=>tint_ink n ℓ₀ (behind f₄ i))
    (rub_nonzero h u) _ a
  refine ⟨N,p,_,b,?_⟩
  intro s t x y W Y σ τ v r g y₀ q
  have z:=f v r g y₀ q
  simp only [ink,fingers,face,List.map_cons,List.map_map,Sum.elim_inr]
  exact z

theorem ink_limit {F:Nat→ChartCoef K}
    (a:∀i∈ilist n ℓ.length,Follows free (fun u=>F u i) (f₄ i)) (p:SequenceNear P₂ a₂):
    Follows free (fun u=>ink n ℓ (F u) (P₂ u)) (ink n ℓ f₄ a₂):=by
  induction ℓ generalizing F f₄ with
  | nil=>exact a [] (by simp [ilist])
  | cons i l ih=>
    unfold ink
    simp only [List.map_cons,script]
    refine stripe_limit ?_ (p i)
    intro j u
    exact ih (F:=fun n v=>F n (j::v)) (f₄:=fun v=>f₄ (j::v)) (fun k m=>a _ (i_cons u m))

end
end Aperture101.Motion
