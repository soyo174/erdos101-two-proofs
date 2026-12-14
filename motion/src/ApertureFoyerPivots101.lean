import ApertureFoyerTrade101
/- The intrinsic pivot list has no irrelevant or duplicate coordinates, even for degenerate fixed charts. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}

theorem exception {P:(V→K)→Prop} (a:Key P s F)
    (b:∀G,Key P s G→F.length≤G.length) (i:p∈F):
    ∃f:V→K,P f ∧ Dark (F.erase p) f ∧ ¬Dark s f ∧ f p≠0:=by
  have short₀:¬Key P s (F.erase p):=by
    intro h
    have j:=b _ h
    rw [List.length_erase_of_mem i] at j
    have:=List.length_pos_of_mem i
    omega
  obtain ⟨f,u⟩:=Classical.not_forall.mp short₀
  have h:P f:=Classical.byContradiction (fun n=>u (fun m=>(n m).elim))
  have d:Dark (F.erase p) f:=Classical.byContradiction (fun n=>u (fun _ m=>(n m).elim))
  have k:¬Dark s f:=fun r=>u (fun _ _=>r)
  refine ⟨f,h,d,k,?_⟩
  intro n
  apply k
  apply a _ h
  intro q j
  by_cases e:q=p
  · exact e.symm ▸ n
  exact d q ((List.mem_erase_of_ne e).mpr j)

theorem clean_list (g:∀p∈F,p∉F.erase p):F.Nodup:=by
  induction F with
  | nil=>simp
  | cons i F ih=>
    have n:=g i List.mem_cons_self
    rw [List.erase_cons_head] at n
    refine List.nodup_cons.mpr ⟨n,ih ?_⟩
    intro p m b
    have a:=g p (List.mem_cons_of_mem _ m)
    have h:i≠p:=fun q=>n (q.symm ▸ m)
    simp [h,b] at a

theorem pivot (a:Seen s t) (m:p∈hub s t X):
    p∈s ∧ p∉(hub s t X).erase p ∧
      ∃f:V→K,Scalar t X f ∧ f p=1 ∧ ∀q∈hub s t X,q≠p→f q=0:=by
  obtain ⟨f,h,d,j,g⟩:=exception (pins s t X) (fun _ k=>short k) m
  refine ⟨?_,fun e=>g (d p e),_,(Array101.Harp.scalar t X).mul h (f p)⁻¹,
    Field.inv_mul_cancel g,?_⟩
  · apply Classical.byContradiction
    intro bad
    let z:=fun i=>if i=p then 0 else f i
    obtain ⟨c,u,w⟩:=h
    have l:Scalar t X z:=by
      refine ⟨c,u,?_⟩
      intro e y i
      have k:name i e≠p:=fun r=>bad (r ▸ a e y i)
      simpa only [z,if_neg k] using w e y i
    have y:Dark (hub s t X) z:=by
      intro q m
      by_cases k:q=p
      · simp [z,k]
      simp [z,k,d q ((List.mem_erase_of_ne k).mpr m)]
    apply j
    intro i v
    have b:i≠p:=fun q=>bad (q ▸ v)
    simpa only [z,if_neg b] using pins s t X _ l y i v
  intro q k n
  rw [d q ((List.mem_erase_of_ne n).mpr k),Semiring.mul_zero]

theorem hub_sub (a:Seen s t):hub s t X⊆s:=fun _ i=>(pivot a i).1

theorem hub_nd (a:Seen s t):(hub s t X).Nodup:=clean_list (fun _ i=>(pivot a i).2.1)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Follow (s:List V) (t:List (Quad V)) (X:V→K) (t₀:List (Quad V)) (X':V→K) (δ:K):Prop:=
  ∀z,Scalar t X z→(∀i∈hub s t X,z i=1∨z i=0)→
    ∃f,Scalar t₀ X' f ∧ ∀i∈hub s t X,Box δ (f i-z i)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem spike (a:Seen s t) (c:Follow s t X t₀ X' δ):
    Spike (Scalar t₀ X') (hub s t X) δ:=by
  intro p m
  obtain ⟨_,_,z,k,j,g⟩:=pivot a m
  have h:∀i∈hub s t X,z i=1∨z i=0:=by
    intro i v
    by_cases e:i=p
    · exact .inl (e.symm ▸ j)
    exact .inr (g _ v e)
  obtain ⟨f,l,u⟩:=c _ k h
  refine ⟨f,l,?_,?_⟩
  · rw [←j];exact u _ m
  intro q i n
  have d:=u q i
  rwa [g q i n,show f q-0=f q by grind only] at d

theorem key_of_spike (a:Seen s t):
    ∃δ:K,0<δ ∧ ∀{s₀:List V}{t₀:List (Quad V)}{X':V→K},s⊆s₀→
      Spike (Scalar t₀ X') (hub s t X) δ→
      depth s t X≤depth s₀ t₀ X' ∧ (depth s₀ t₀ X'≤depth s t X→Key (Scalar t₀ X') s₀ s):=by
  obtain ⟨δ,p,b⟩:=stable K (depth s t X)
  refine ⟨δ,p,?_⟩
  intro s₀ t₀ X' sub sp
  obtain ⟨n,u⟩:=b rfl (hub_nd a) ((hub_sub a).trans sub) (Array101.Harp.scalar t₀ X') sp
    (pins s₀ t₀ X')
  exact ⟨n,fun h f k d=>u h _ k (fun _ j=>d _ (hub_sub a j))⟩

/-- A single finite chart: no ambient estimate is needed other than rank ≤ d and approximating
the d pivot columns on their d entries. Perturbation and interpolation radii depend on that
frozen chart, not on the ambient table. -/
theorem splice (cp:Supremum K) (c:Ridge.Hull.Chart s t X Y W)
    (f:Full t X Y W):
    ∃δ ε:K,0<δ ∧ 0<ε ∧ ∀{X' Y' Y₀:V→K}{W' W₀:Quad V→K×K}{R d:K},
      Burst.Meter.Gauge s t X' Y₀ W₀ R d Y' W'→Size s (move X Y X' Y') δ→
      ∀{s₀:List V}{t₀:List (Quad V)},s⊆s₀→t⊆t₀→
      Spike (Scalar t₀ X') (hub s t X) ε→depth s₀ t₀ X'≤depth s t X→
      Full t X' Y₀ W₀ ∧ Echoes s₀ t₀ s t X' ∧
      depth s t X'=depth s t X ∧ depth s₀ t₀ X'=depth s t X:=by
  obtain ⟨δ,p,k⟩:=return_to cp c f
  obtain ⟨ε,l,u⟩:=key_of_spike (X:=X) c.1
  refine ⟨δ,ε,p,l,?_⟩
  intro X' Y' Y₀ W' W₀ R d g z s₀ t₀ ss tt sp h
  obtain ⟨full,j,r⟩:=k g z
  obtain ⟨n,b⟩:=u ss sp
  exact ⟨full,r tt (b h) n,j,Nat.le_antisymm h n⟩
end Foyer
end
end Aperture101.Motion
