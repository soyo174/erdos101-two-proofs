import ApertureTwilight101
/- A nondegenerate angular equation cannot persist at any prescribed frame coordinates. -/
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

def stained (H:Trio→(Fin m×Bool→K)→K) (k n:Nat) (x:V→K) (σ τ:Quad V→Fin (m+1)→K)
    (e:Quad V):K:=lacquer n H (bundle (σ e) (τ e)) (fun i=>x (pick k i e))

theorem tray (l:ArrayLift t g (List.finRange (m+1)) Y₀ σ₀ τ₀ L)
    (c:FixedSpan t (List.finRange (m+1)) σ₀ τ₀ L ε Y₁ Y₂)
    (he:e'∈t) (b:Quad V) (hb:b∈t) (i:Fin m×Bool):
    Box L (bundle (σ₀ e') (τ₀ e') i) ∧
    Box (ε*2) (bundle (σ₀ b) (τ₀ b) i-bundle (σ₀ e') (τ₀ e') i):=by
  have a:=l.sizes i.1.succ (List.mem_finRange _) _ he
  have z:=(c i.1.succ (List.mem_finRange _)).2.2
  have:=z _ he
  have:=z _ hb
  unfold bundle
  split <;> unfold Box at * <;> grind

theorem dyed_sparse (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (L R:K) (D k:Nat) (h:∀i∈cube n,Polished (H₂ i))
    (dp:0<D) (a:j₂∈cube n) (ip:0<η):
    ∃M:Nat,0<M ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K}
      {σ τ:Quad V→Fin (m+1)→K},
    M≤s.length→Raw s t x y W R→ArrayLift t x (List.finRange (m+1)) Y σ τ L→
    D*count t (fun e=>¬Box η (H₂ j₂ (bundle (σ e) (τ e))) ∧
      Box δ (stained H₂ k n x σ τ e))<s.length^2:=by
  let ℓ:=List.finRange (m+1)
  obtain ⟨N,v,ξ,u,p⟩:=spring law cg bar cp R (salary D ℓ.length) 1 k n
  obtain ⟨δ,d,t₀⟩:=Coupled.relay cp (lacquer_relay h) L R (OrderedRing.mul_pos u ip)
  obtain ⟨ε,f,z⟩:=scale_down (w:=(2:K)) (by grind) d
  obtain ⟨M,at₀⟩:=center_narrow cg cp D N dp f L ℓ
  refine ⟨M+1,by omega,_,d,?_⟩
  intro s t x y W Y σ τ b r g
  apply Nat.lt_of_not_ge
  intro paid
  let T:=Array101.Hol.select t (fun e=>¬Box η (H₂ j₂ (bundle (σ e) (τ e))) ∧
      Box δ (stained H₂ k n x σ τ e))
  have sub:T.Sublist t:=List.filter_sublist
  obtain ⟨v',l,_,o,rr,n',b',s₁,s₂,c⟩:=at₀ (r.restrict sub) paid (by omega)
    (g.shorten sub.subset (fun _ i=>i))
  have large:=Nat.lt_of_le_of_lt (Nat.zero_le 0)
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) b')
  obtain ⟨e,he⟩:=List.exists_mem_of_length_pos (Nat.pos_of_mul_pos_left large)
  let B:=bundle (σ e) (τ e)
  have hg:¬Box η (H₂ j₂ B):=(select_in (o.subset he)).2.1
  obtain ⟨d₀,hd,hx⟩:=escaped (c₂:=fun j=>H₂ j B) (p rr n' b' n (Nat.le_refl _)) a hg ip u
  apply hx
  apply t₀ B (bundle (σ d₀) (τ d₀)) (fun i=>x (pick k i d₀))
  · rw [←z]
    exact tray (g.shorten (o.trans sub).subset (fun _ i=>i)) c he _ hd
  · exact fun i=>rr.bx _ (designate rr.gr (spinRole k i) _ hd)
  exact (select_in (o.subset hd)).2.2

def PaleCanvas (V:Type) (R L:K) (J k n:Nat) (H:Trio→(Fin m×Bool→K)→K):Prop:=
  ∀D:Nat,0<D→∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K}
        {σ τ:Quad V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      ArrayLift t x (List.finRange (m+1)) Y σ τ L→
      D*count t (fun e=>Box ε (stained H k n x σ τ e))<s.length^2

theorem canvas (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (k:Nat) (L:K)
    (h:∀i∈cube n,Polished (H₂ i)) (u:∃i∈cube n,∃p,H₂ i p≠0):
    PaleCanvas V R L J k n H₂:=by
  intro D d
  have b:0<2*D:=by omega
  obtain ⟨i,h₀,u⟩:=u
  obtain ⟨N,v,η,o,A⟩:=bundle_sparse law cg bar cp rp jp (h i h₀) u (2*D) b
  obtain ⟨M,_,ε,ep,B⟩:=dyed_sparse law cg bar cp L R _ k h b h₀ o
  refine ⟨N+M,by omega,_,ep,?_⟩
  intro s t x y W Y σ τ n₀ r g f l
  apply halves (A (by omega) r g f l) (B (by omega) r l)
  intro e _ y
  by_cases q:Box η (H₂ i (bundle (σ e) (τ e)))
  · exact .inl q
  exact .inr ⟨q,y⟩

end
end Aperture101.Motion
