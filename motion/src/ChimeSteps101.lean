import ChimeTower101
namespace Array101.Chime
open Array101.Harp
open Array101.Wave
open Aperture101.Variation (tot tc tn Mesh mesh_of pencil Tangent)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {F G : List V} {L U : List (V→K)} {h₁ h₂ f g :V→K}
  {a₁ a₂ : (V→K)→K} {P:(V→K)→Prop}

variable {r₀ r₁ s₀ s₁:List V} {W W₀ W₁:List (Quad V)} 
  {ρ₀ ρ₁ :K} {𝔞 𝔟 D₀ D₁ D H₀ k₀ k₁ h₀ h₁ J₀ Q g₀ g₁ b₀ : Nat}
variable {u₀' u₁' : List V} {Δ:Quad V→Quad V→Nat} {U₀ U₁:List (Quad V)} {Z:Nat}

theorem Venue.trail (a:Venue s t x y w 𝔞 H₀ W)
    (p:0<n) (b:0<B) (z:0<Z)
    (j:256*B*(J^m*n)≤s.length)
    (g:wall (amp 𝔞 H₀ B) Z*diameter B≤J) (j₀:0<J):
    let d:=amp 𝔞 H₀ B
    ∃P:List (Quad V),P.Sublist W ∧ Z*W.length≤Z*P.length+m*(s.length*s.length) ∧
    ∃v:Quad V→List (Step V),
      (∀e∈P,Tower x y w (𝔞:K) (Radar.dist s x y w) d (wall d Z*d) (diameter B) J
        n (J^m*n) W e (v e)) ∧
      B*total P (fun e=>m-(v e).length)≤m*(s.length*s.length):=by
  induction m generalizing W with
  | zero=>
    refine ⟨W,List.Sublist.refl _,by simp,fun _=>[],fun _ _=>⟨by simp,by simp⟩,?_⟩
    simp [total_flat]
  | succ m ih=>
    let k:=J^m*n
    let M:=J^(m+1)*n
    let d:=amp 𝔞 H₀ B
    let R:K:=(𝔞:K)
    let Δ:=Radar.dist s x y w
    let G:=wall d Z*d
    have eq:J*k=M:=by unfold k M;rw [Nat.pow_succ];grind
    have p₀:0<k:=Nat.mul_pos (Nat.pow_pos j₀) p
    have lo:n≤k:=Nat.le_mul_of_pos_left n (Nat.pow_pos j₀)
    have hk:k≤M:=by rw [←eq];exact Nat.le_mul_of_pos_left _ j₀
    have c:wall d Z*(diameter B*k)≤M:=by
      rw [←eq,←Nat.mul_assoc];exact Nat.mul_le_mul_right k g
    obtain ⟨P,u,l,cost⟩:=a.cover (show 0<M by omega) b j z c
    obtain ⟨Q,h,q,v,v₀,ct⟩:=ih (a.subset u)
      (Nat.le_trans (Nat.mul_le_mul_left _ hk) j)
    let omitAt:=bad x y w R Δ d G M (diameter B) (diameter B*k) W P
    have lift (e:Quad V):∃l:List (Step V), e∈Q→
        Tower x y w R Δ d G (diameter B) J n M W e l ∧
         m+1-l.length≤m-(v e).length+yes (omitAt e):=by
      by_cases i:e∈Q
      · obtain ⟨l,h,g⟩:=(v₀ e i).charge (J:=m) u.subset (Nat.le_trans lo hk)
          (Nat.le_of_eq eq) hk
        exact ⟨l,fun _=>⟨h,g⟩⟩
      exact ⟨[],fun a=>(i a).elim⟩
    let w':=fun e=>Classical.choose (lift e)
    have w₁ (e) (i:e∈Q):Tower x y w R Δ d G (diameter B) J n M W e (w' e) ∧
         m+1-(w' e).length≤m-(v e).length+yes (omitAt e):=Classical.choose_spec (lift e) i
    refine ⟨Q,h.trans u,?_,w',fun e h=>(w₁ e h).1,?_⟩
    · have:=Nat.le_trans a.sub.length_le (sides a.arena.graph).2.2
      rw [Nat.pow_two] at this
      rw [Nat.succ_mul];omega
    have y:=total_mono Q (f:=fun e=>m+1-(w' e).length)
      (g:=fun e=>m-(v e).length+yes (omitAt e)) (fun e i=>(w₁ e i).2)
    rw [total_plus,←count_total] at y
    have c₁:count Q omitAt≤count P omitAt:=(h.filter _).length_le
    have c₂:B*count P omitAt≤s.length*s.length:=cost
    apply Nat.le_trans (Nat.mul_le_mul_left B y)
    have:=Nat.mul_le_mul_left B c₁
    rw [Nat.mul_add,Nat.succ_mul]
    omega

theorem earnings {I:Type} {j₀:Nat} {P:List I} (v:I→Nat) (p:0<m)
    (g:B*total P (fun e=>m-v e)≤m*n)
    (l:m*(B*j₀)≤m*(B*P.length)+m*n)
    (a:4*n≤B*j₀):
    n≤B*count P (fun e=>¬2*v e≤m):=by
  have c:m*count P (fun e=>2*v e≤m)≤2*total P (fun e=>m-v e):=by
    rw [count_total,←total_const,←total_const]
    apply total_mono
    intro i _
    unfold yes;split<;>omega
  have z:=Nat.le_of_mul_le_mul_left
    (show m*(B*j₀)≤m*(B*P.length+n) by rw [Nat.mul_add];exact l) p
  have u:B*count P (fun e=>2*v e≤m)≤2*n:=by
    apply Nat.le_of_mul_le_mul_left _ p
    have:=Nat.mul_le_mul_left B c
    grind
  have j:=congrArg (B*·) (Abel.cntSplit P (fun e=>2*v e≤m))
  rw [Nat.mul_add] at j
  omega

theorem assemblies (a:Raw s t x y w (𝔞:K)) (p:0<n) (b:0<B)
    (u:0<𝔞) (dense:s.length^2≤B*t.length)
    (j:256*(16*B)*(J^m*n)≤s.length)
    (g:wall (amp 𝔞 (8*B) (16*B)) (m*(16*B))*diameter (16*B)≤J)
    (j₀:0<J) (m₀:0<m):
    let d:=amp 𝔞 (8*B) (16*B)
    ∃P:List (Quad V),P.Sublist t ∧ s.length^2≤16*B*P.length ∧
    ∀e∈P,∃l:List (Step V),m<2*l.length ∧
      Tower x y w (𝔞:K) (Radar.dist s x y w) d (wall d (m*(16*B))*d) (diameter (16*B))
      J n (J^m*n) t e l:=by
  rw [Nat.pow_two] at dense ⊢
  obtain ⟨W,h,q⟩:=Burst.restrict (L:=1) b u (by decide:0<1) a.gr a.sh a.gp a.bx dense [] (by simp)
  have y₀:Venue s t x y w 𝔞 (8*B) W:=
    ⟨⟨⟨a.gr,a.sh,a.gp,a.bx,u,by omega⟩,a.th⟩,h.1,h.2.1⟩
  obtain ⟨P,pt,hp,v,tv,k⟩:=y₀.trail p (show 0<16*B by omega) (Nat.mul_pos m₀
    (show 0<16*B by omega)) j g j₀
  have r:4*(s.length*s.length)≤16*B*W.length:=by grind
  rw [Nat.mul_assoc m,Nat.mul_assoc m (16*B)] at hp
  have cost:=earnings (fun e=>(v e).length) m₀ k hp r
  refine ⟨Hol.select P (fun e=>¬2*(v e).length≤m),
    List.filter_sublist.trans (pt.trans h.1),cost,?_⟩
  intro e he
  obtain ⟨i,h⟩:=select_in he
  exact ⟨v e,Nat.lt_of_not_ge h,(tv e i).shift y₀.sub.subset (Nat.le_refl _)⟩

end
end Array101.Chime

#print axioms Array101.Chime.assemblies