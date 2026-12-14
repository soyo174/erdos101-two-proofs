import ApertureGlaze101
/- Uniform approximate Zariski-density for the joint lifted positions of any two different roles. -/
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

def PalePair (V:Type) (R:K) (J:Nat) (i j:Role)
    (f:(Fin (m+1)→K)→(Fin (m+1)→K)→K):Prop:=
  ∀D:Nat,0<D→∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      D*count t (fun e=>Box ε (f (Y (name i e)) (Y (name j e))))<s.length^2

theorem Polished.pale (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (h:Polished f₀) (v:∃p,f₀ p≠0) (o:Role):
    Pale V R J o f₀:=by
  obtain ⟨_,a⟩:=h
  exact tint_sparse law cg bar cp rp jp o a v

theorem Joined.guarded (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (h:Joined ψ) (q:Fin (m+1)→K) (p:0<η) (dp:0<D):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      ∀u:Fin (m+1)→K,(∀i,Box (R+1) (u i)) ∧ ¬Box η (ψ u q) →
      D*count s (fun b=>Box ε (ψ u (Y b)))<s.length:=by
  apply uniform_faint cp rp h.flow dp
  intro P b
  obtain ⟨a,c⟩:=follows_pack cp (L:=R+1) (P₂:=P) (fun n=>(b n).1)
  have y:ψ a q≠0:=by
    intro z
    have v:=h.flow c (.still q)
    rw [z] at v
    obtain ⟨n,t⟩:=Ultra.exists_at (v η p)
    exact (b n).2 (by unfold Box at *;grind)
  exact ⟨a,c,faint (fun i=>(h.right _).pale law cg bar cp rp jp ⟨q,y⟩ i) jp⟩

omit [Field K] in
theorem halves {α:Type} {t:List α} {P Q Z:α→Prop}
    (a:2*D*count t P<n) (b:2*D*count t Q<n) (h:∀i∈t,Z i→P i ∨ Q i):
    D*count t Z<n:=by
  have w:=Nat.mul_le_mul_left D (add_fee h)
  rw [Nat.mul_add] at w
  rw [Nat.mul_assoc] at a b
  omega

theorem joined_sparse (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (ne:i'≠j') (h:Joined ψ) (u:∃p q,ψ p q≠0):
    PalePair V R J i' j' ψ:=by
  intro D d
  obtain ⟨p,q,k⟩:=u
  have b:0<2*D:=by omega
  obtain ⟨N,v,η,o,A⟩:=(h.left q).pale law cg bar cp rp jp ⟨p,k⟩ i' (2*D) b
  obtain ⟨M,_,ε,ep,B⟩:=h.guarded law cg bar cp rp jp q o b
  refine ⟨N+M,by omega,_,ep,?_⟩
  intro s t x y W Y n r g f
  let good (e:Quad V):= (∀l,Box (R+1) (Y (name i' e) l)) ∧ ¬Box η (ψ (Y (name i' e)) q) ∧
      Box ε (ψ (Y (name i' e)) (Y (name j' e)))
  have scarce:2*D*count t good<s.length^2:=by
    apply Nat.lt_of_not_ge
    intro cost
    let T:=Array101.Hol.select t good
    have sub:T.Sublist t:=List.filter_sublist
    obtain ⟨a,_,mass⟩:=audience (r.restrict sub) ne (by omega) cost
    obtain ⟨v,hv⟩:=List.exists_mem_of_length_pos
      (l:=Array101.Hol.select s (Meeting T i' j' a))
      (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (by omega) mass))
    obtain ⟨e,he,u,_⟩:=(select_in hv).2
    have z:(∀l,Box (R+1) (Y a l)) ∧ ¬Box η (ψ (Y a) q):=by
      rw [←u]
      exact ⟨(select_in he).2.1,(select_in he).2.2.1⟩
    apply Nat.not_lt_of_ge (Nat.le_trans mass (Nat.mul_le_mul_left _ ?_))
      (B (by omega) r g f _ z)
    apply count_mono
    rintro b _ ⟨e,he,i,m⟩
    rw [←i,←m]
    exact (select_in he).2.2.2
  apply halves (A (by omega) r g f) scarce
  intro e he y
  by_cases s:Box η (ψ (Y (name i' e)) q)
  · exact .inl s
  exact .inr ⟨fun l=>room r f rp l _ (designate r.gr _ _ he),s,y⟩

end
end Aperture101.Motion
