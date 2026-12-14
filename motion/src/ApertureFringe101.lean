import ApertureShadowing101
/- The finite formula exceptions remain sparse even under arbitrary bounded star-ordered parameter readings. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

variable {θ:Role→K} {α:Nat→Role→K} {roles:List Role} {i₀ j₀ k₀:Role}

open Array101.Abel Array101.Abel.Palette Array101.Hol.Physical
variable {V₀:Type}

def Halo (S:K→Prop) (J:Nat→List K) (k:Nat) : Mobile K :=
  fun r t ε a b c d => ∃ u v:K,∃ w:Role→K, Crack S J k [u,v] w ∧ Apart w ∧
    Box ε (r-u) ∧ Box ε (t-v) ∧
    Box ε (a-w .A) ∧ Box ε (b-w .B) ∧ Box ε (c-w .C) ∧ Box ε (d-w .D)

def Tether (S:K→Prop) (J:Nat→List K) (k:Nat) (r t:K) (θ:Role→K)
    (ε:K) (u v:K) (w:Role→K) :=
  Crack S J k [u,v] w ∧ Apart w ∧
  Box (ε+ε) (u-r) ∧ Box (ε+ε) (v-t) ∧
    ∀i:Role,Box (ε+ε) (w i-θ i)

theorem hint (d:Focus (localTask (Halo S J k) r t) (θ .A) (θ .B) (θ .C) (θ .D))
    (p:0<x) : ∃g:K×K×(Role→K),Tether S J k r t θ x g.1 g.2.1 g.2.2:=by
  obtain ⟨δ,h,le,j₁,j₂,j₃,j₄,⟨u,v,ξ,q,w,a,b,e⟩,m₁,m₂,m₃,m₄⟩:=d x p
  obtain ⟨u',v',l,c,s,z₁,z₂,y₁,y₂,y₃,y₄⟩:=e
  refine ⟨(u',v',l),c,s,?_,?_,?_⟩
  · change Box _ (u'-r);unfold Box at z₁ q ⊢;grind
  · change Box _ (v'-t);unfold Box at z₂ w ⊢;grind
  intro i
  change Box _ (l i-θ i)
  cases i
  · unfold Box at y₁ m₁ ⊢;grind
  · unfold Box at y₂ m₂ ⊢;grind
  · unfold Box at y₃ m₃ ⊢;grind
  · unfold Box at y₄ m₄ ⊢;grind

theorem double_tiny (cp:Supremum K)
    (h:∀n,Box (tiny K n+tiny K n) (u n-x)) : Follows free u x:=by
  intro δ p
  obtain ⟨ε,t,l⟩:=scale_down (w:=(2:K)) (by grind) p
  apply free.more (tiny_follows cp ε t)
  intro n g;have:=h n;unfold Box at *;grind

theorem halo_shut (cp:Supremum K)
    (d:Focus (localTask (Halo S J k) r t) (θ .A) (θ .B) (θ .C) (θ .D)) :
    ¬ Bright (Gen S [r,t]) θ:=by
  obtain ⟨e,p⟩:=Classical.axiomOfChoice fun n=>hint d (tiny_pos K n)
  have a:Follows free (fun n=>(e n).1) r:=double_tiny cp (fun n=>(p n).2.2.1)
  have b:Follows free (fun n=>(e n).2.1) t:=double_tiny cp (fun n=>(p n).2.2.2.1)
  exact remains_cracked (k:=k) (J:=J) (α:=fun n=>(e n).2.2) cp
    (((pilots free []).cons b).cons a) (fun i=>double_tiny cp (fun n=>(p n).2.2.2.2 i))
    (free.all fun n=>(p n).2.1) (free.all fun n=>(p n).1)

theorem halos (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K)
    (cp:Supremum K) (g:Listed S J) (k:Nat) : MobileAvoid V₀ (Halo S J k):=
  brightness law cg bar cp g fun _ _ _ h=>halo_shut cp h

end
end Aperture101.Dial
