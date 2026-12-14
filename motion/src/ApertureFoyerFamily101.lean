import ApertureFoyerTransfer101
/- Include the coefficient functionals as formal labels to count independent families. This works without a choice of nonsingular minor. -/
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

open Beacon (rename renamed)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Z₁:I→K} {W₁:Quad I→K×K} {u₀:I}
open Aperture101.Burst.Meter (Gauge)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {P:(V→K)→Prop} {G:List V} {f g:V→K}
variable {A:Ultra} {ss:Nat→List I} {tt:Nat→List (Quad I)} {ρρ:Nat→V→I}
  {XX YY YY₀:Nat→I→K} {WW WW₀:Nat→Quad I→K×K} {rR dd:Nat→K}

open Array101.Harp (Linear dot dot_linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

def Graph (L:(Fin m→K)→V→K) (z:V⊕Fin m→K):Prop:=
  ∀p,z (.inl p)=L (z ∘ Sum.inr) p

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Graph.space (h:∀p,Linear (fun a=>L a p)):Space (Graph L):=by
  constructor
  · intro z hz c p
    change c*z (.inl p)=L (fun i=>c*z (.inr i)) p
    rw [hz]
    exact ((h p).scale (z ∘ Sum.inr) c).symm
  intro z u hz hu c p
  have t: (fun i=>(z ∘ Sum.inr) i+(-c)*(u ∘ Sum.inr) i)=
      (fun i=>z (.inr i)-c*u (.inr i)):=by
    funext i
    simp only [Function.comp_apply]
    grind
  have e:=h p (z ∘ Sum.inr) (u ∘ Sum.inr) (-c)
  rw [t] at e
  dsimp only at e
  change z (.inl p)-c*u (.inl p)=L (fun i=>z (.inr i)-c*u (.inr i)) p
  rw [hz,hu,e]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Graph.key (h:∀a,P (L a))
    (r:∀a,Dark s (L a)→∀i,a i=0) (k:Key P s G):
    Key (Graph L) ((List.finRange m).map Sum.inr) (G.map Sum.inl):=by
  intro z hz dz p j
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp j
  apply r (z ∘ Sum.inr) _ i
  apply k _ (h _)
  intro p v
  rw [←hz]
  exact dz _ (List.mem_map.mpr ⟨p,v,rfl⟩)

theorem Graph.spike (L:(Fin m→K)→V→K) (u:0<δ):
    Spike (Graph L) ((List.finRange m).map Sum.inr) δ:=by
  intro p j
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp j
  let a:=Array101.Harp.unit (K:=K) i
  let z:V⊕Fin m→K:=Sum.elim (L a) a
  refine ⟨z,fun _=>rfl,?_,?_⟩
  · change Box δ (a i-1)
    simp only [a,Array101.Harp.unit,Box]
    grind
  intro q v e
  obtain ⟨k,_,rfl⟩:=List.mem_map.mp v
  have n:k≠i:=fun b=>e (congrArg _ b)
  change Box δ (a k)
  simp only [a,Array101.Harp.unit,if_neg n,Box]
  grind

theorem Enough.of_linear (a:∀p,Linear (fun c=>L c p)) (h:∀c,P (L c))
    (r:∀c,Dark s (L c)→∀i,c i=0):Enough s P m:=by
  obtain ⟨δ,u,w⟩:=stable K m
  intro G k
  have q:Accurate (List.finRange m) (Sum.inr (α:=V)):=fun _ _ _ _=>Sum.inr.inj
  have m₁:=q.nodup (show List.finRange m⊆List.finRange m from fun _ y=>y)
    (List.nodup_finRange _)
  have le:=(w (by simp) m₁ (fun _ j=>j) (Graph.space a) (Graph.spike L u)
    (Graph.key h r k)).1
  simpa using le


omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem of_dot (q:Space P) (z:P (fun _=>0)) (h:∀j,P (fun i=>M i j))
    (a:Fin m→K):P (fun i=>dot (M i) a):=by
  suffices g:∀L:List (Fin m),P (fun i=>Variation.tot L (fun j=>M i j*a j)) from g _
  intro L
  induction L with
  | nil=>exact z
  | cons j L ih=>
    have k:=q.erase ih (q.mul (h j) (a j)) (-1)
    have w:(fun i=>Variation.tot L (fun o=>M i o*a o)-(-1)*(a j*M i j))=
        (fun i=>Variation.tot (j::L) (fun o=>M i o*a o)):=by
      funext i
      rw [Variation.tc]
      grind
    exact w ▸ k

theorem Enough.family (q:Space P) (z:P (fun _=>0)) (h:∀j,P (fun i=>M i j))
    (r:∀a,(∀i∈s,dot (M i) a=0)→∀i,a i=0):Enough s P m:=
  of_linear (L:=fun a i=>dot (M i) a) (fun i=>dot_linear (M i)) (of_dot q z h) r

end Foyer
end
end Aperture101.Motion
