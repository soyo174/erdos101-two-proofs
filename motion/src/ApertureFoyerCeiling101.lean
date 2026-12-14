import ApertureFoyerWitness101
import ApertureFoyerFamily101
/- A family of m evaluations that actually spans a chart forces its depth bound. This estimate does not use the quality or the scale of the basis. -/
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


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable {Z' : V→K} {g₀:V⊕V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Harp (dot dot_linear Linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

def Table (s:List V) (M:V→Fin m→K) (f:V→K):Prop:=
  ∃a:Fin m→K,∀i∈s,f i=dot (M i) a

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem Table.zero (s:List V) (M:V→Fin m→K):Table s M (fun _=>0):=
  ⟨fun _=>0,fun i _=>((dot_linear (M i)).zero).symm⟩

theorem Table.space (s:List V) (M:V→Fin m→K): Space (Table s M):=by
  constructor
  · rintro g ⟨u,v⟩ c
    refine ⟨fun i=>c*u i,?_⟩
    intro i j
    dsimp only
    rw [v i j,(dot_linear (M i)).scale]
  rintro f g ⟨a,y⟩ ⟨b,z⟩ c
  refine ⟨fun j=>a j+(-c)*b j,?_⟩
  intro i j
  dsimp only
  rw [y _ j,z _ j,dot_linear (M i)]
  grind

theorem Table.scalar (p:Table s M f) (a:Seen s t)
    (h:∀j,Scalar t X (fun i=>M i j)): Scalar t X f:=by
  obtain ⟨u,v⟩:=p
  exact switch a (of_dot (Array101.Harp.scalar t X)
    ⟨fun _=>0,fun _=>0,fun _ _ _=>by grind⟩ h u) (fun i j=>(v i j).symm)
end

theorem ceiling (a:Seen s t) (h:∀f,Scalar t X f→Table s M f): depth s t X≤m:=by
  let L:=fun (u:Fin m→K) i=>dot (M i) u
  let F:List (V⊕Fin m):=(hub s t X).map Sum.inl
  let G:List (V⊕Fin m):=(List.finRange m).map Sum.inr
  have ac:Accurate (hub s t X) (Sum.inl (β:=Fin m)):=fun _ _ _ _=>Sum.inl.inj
  have nod:F.Nodup:=ac.nodup (fun _ j=>j) (hub_nd a)
  obtain ⟨δ,w,b⟩:=stable K (depth s t X)
  have q:Spike (Graph L) F δ:=by
    intro p i
    obtain ⟨v,j,rfl⟩:=List.mem_map.mp i
    obtain ⟨v₀,_,f,sc,u,z⟩:=pivot a j
    obtain ⟨x,y⟩:=h f sc
    let k:V⊕Fin m→K:=Sum.elim (L x) x
    refine ⟨k,fun _=>rfl,?_,?_⟩
    · change Box δ (dot (M v) x-1)
      rw [←y _ v₀,u]
      unfold Box
      grind
    intro h l e
    obtain ⟨r,g,rfl⟩:=List.mem_map.mp l
    have n:r≠v:=fun k=>e (congrArg _ k)
    change Box δ (dot (M r) x)
    rw [←y _ (hub_sub a g),z _ g n]
    unfold Box
    grind
  have k:Key (Graph L) F G:=by
    intro z g d v y
    obtain ⟨i,j,rfl⟩:=List.mem_map.mp y
    have l:z ∘ Sum.inr=(fun _=>0):=by
      funext j
      exact d _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    rw [g,l]
    exact (dot_linear _).zero
  have le:=(b (List.length_map _) nod (fun _ j=>j)
    (Graph.space (fun i=>dot_linear (M i))) q k).1
  simpa [G] using le

end Foyer
end
end Aperture101.Motion
