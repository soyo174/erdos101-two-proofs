import ApertureOrchestra101
/- One dense role near a hypersurface would force an approximately tangent hyperplane carrying a positive part of the frame. -/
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

theorem drain (r:Raw s t g h w' R) (l:ArrayLift t g (List.finRange (m+1)) Y₀ σ₀ τ₀ L)
    (f:Frame s t g Y₀ J R) (z:Normed s t g D δ)
    (rp:0≤R) (dp:1≤δ) (ep:0<η) (np:0<s.length) (o:Role)
    (q:Fin (m+1)→K) (w:∀p,Linear (G₀ p)) (pr:toll J R q*(δ*((R+R)*η))≤ε):
    D*count t (fun e=>¬Box ε (G₀ (Y₀ (name o e)) q) ∧
       Box η (G₀ (Y₀ (name o e)) (σ₀ e)))<s.length^2:=by
  apply Nat.lt_of_not_ge
  intro cost
  let T:=Array101.Hol.select t (fun e=>¬Box ε (G₀ (Y₀ (name o e)) q) ∧
       Box η (G₀ (Y₀ (name o e)) (σ₀ e)))
  have sub:T.Sublist t:=List.filter_sublist
  obtain ⟨j,ne⟩:∃j:Role,o≠j:=by
    exact ⟨go o,by cases o <;> simp [go]⟩
  obtain ⟨p,_,pm⟩:=audience (r.restrict sub) ne np cost
  have hit:∃e∈T,name o e=p:=by
    obtain ⟨v,hv⟩:=List.exists_mem_of_length_pos
      (l:=Array101.Hol.select s (Meeting T o j p)) (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np pm))
    obtain ⟨e,a,b,_⟩:=(selected.mp hv).2
    exact ⟨_,a,b⟩
  have a:=resonant r l f z rp dp ep (w (Y₀ p)) sub p pm (by
    intro e he e'
    rw [←e']
    exact (selected.mp he).2.2) q
  obtain ⟨e,he,u⟩:=hit
  exact (selected.mp he).2.1 (by rw [u];exact (rad_box ..).mp (Std.le_trans a pr))

def Pale (V:Type) (R:K) (J:Nat) (o:Role) (f:(Fin (m+1)→K)→K):Prop:=
  ∀D:Nat,0<D→∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      D*count t (fun e=>Box ε (f (Y (name o e))))<s.length^2

theorem const_pale (V:Type) (R:K) (J:Nat) (o:Role) (a:K) (p:a≠0)
    (h:∀y,f₀ y=a) : Pale V R J o f₀:=by
  intro D _
  obtain ⟨ε,u,v⟩:∃ε:K,0<ε ∧ ¬Box ε a:=by
    by_cases z:0<a
    · obtain ⟨ε,b,t⟩:=scale_down (w:=(2:K)) (by grind) z
      exact ⟨_,b,by unfold Box;grind⟩
    obtain ⟨ε,b,t⟩:=scale_down (w:=(2:K)) (by grind) (show 0< -a by grind)
    exact ⟨_,b,by unfold Box;grind⟩
  refine ⟨1,by decide,_,u,?_⟩
  intro s t x y W Y l _ _ _
  rw [count_zero (fun i _=>by rw [h];exact v),Nat.mul_zero]
  exact Nat.pow_pos l

omit [Field K] in
theorem thirds {T:Type} {G:List T} {p q b c:T→Prop}
    (a:3*D*count G q<n) (d:3*D*count G b<n) (e:3*D*count G c<n)
    (h:∀i∈G,p i→q i ∨ b i ∨ c i): D*count G p<n:=by
  have g:=Nat.mul_le_mul_left D (add_fee h)
  have w:=Nat.mul_le_mul_left D (add_fee (t:=G) (p:=fun i=>b i ∨ c i) (f:=b) (g:=c) (fun _ _ j=>j))
  rw [Nat.mul_add] at g w
  rw [Nat.mul_assoc] at a d e
  omega

theorem deepen (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (h:Paint n f₀ G₀) (rp:0≤R) (jp:0<J)
    (prior:Pale V R J o (fun p=>G₀ p q₀)):Pale V R J o f₀:=by
  intro D dp
  have b:0<3*D:=by omega
  obtain ⟨N,p,L,v,c⟩:=force law cg bar cp R J _ rp jp b
  obtain ⟨M,_,ε,u,a⟩:=prior _ b
  have fee:=toll_pos J rp q₀
  have factor:0<toll J R q₀ * L * (R+R) + 1:=by
    have t:=OrderedRing.mul_pos fee (show 0<L by grind)
    have:=OrderedRing.mul_le_mul_of_nonneg_left (show 0≤R+R by grind)
      (Std.le_of_lt t)
    grind
  obtain ⟨η,ep,eq⟩:=scale_down factor u
  have pr:toll J R q₀*(L*((R+R)*η))≤ε:=by grind
  obtain ⟨N₁,_,δ,z,g⟩:=tangent_sparse law cg bar cp b
    (ℓ:=List.finRange (m+1)) List.mem_finRange h ep R (rack R) o
  refine ⟨N+M+N₁,by omega,_,z,?_⟩
  intro s t x y W Y k r st f
  have ze:Normed s t x (3*D) L:=c (by omega) r st
  obtain ⟨σ,τ,l⟩:=studio r f rp
  have rail:=drain r l f ze rp v ep (by omega) o _ (fun p=>h.linear p) pr
  apply thirds (a (by omega) r st f) (g (by omega) r l) rail
  intro e _ t
  by_cases h₁:Box ε (G₀ (Y (name o e)) q₀)
  · exact .inl h₁
  by_cases h₂:Box η (G₀ (Y (name o e)) (σ e))
  · exact .inr (.inr ⟨h₁,h₂⟩)
  exact .inr (.inl ⟨t,h₂⟩)

/-- Non-concentration on *any* fixed real algebraic hypersurface, even approximately. -/
theorem tint_sparse (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (o:Role) (h:Tint n f₀) (u:∃p,f₀ p≠0):Pale V R J o f₀:=by
  induction n using Nat.strongRecOn generalizing f₀ with
  | ind n ih=>
    obtain ⟨p,hp⟩:=u
    by_cases same:∀q,f₀ q=f₀ p
    · exact const_pale _ _ _ _ _ hp same
    obtain ⟨q,hq⟩:=Classical.not_forall.mp same
    obtain ⟨G,l⟩:=h
    obtain ⟨np,v,w,m⟩:=l.live cp hq
    exact deepen law cg bar cp l rp jp (ih _ (by omega) (l.peel v) ⟨w,m⟩)

end
end Aperture101.Motion
