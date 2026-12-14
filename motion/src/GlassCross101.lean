import GlassCover101
namespace Array101.Glass
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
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
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}


def points (L:List (K×K)) (f:K×K→K×K→K×K):=
  (box L L).map (fun p=>f p.1 p.2)

def via (p q:K×K):K×K:=
  let s:=(p.2-q.2)*(p.1-q.1)⁻¹
  (s,p.2-s*p.1)

def meet (p q:K×K):K×K:=
  let u:=(q.2-p.2)*(p.1-q.1)⁻¹
  (u,p.1*u+p.2)

def knot (L:List (K×K)):=points (points L via) meet

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem knot_size (h:L.length≤2*m) : (knot L).length≤((2*m)^2)^2:=by
  simp only [knot,points,List.length_map,box_length,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.mul_le_mul h h)

def wide (P:V→Prop) (e:Quad V):= ∃i j:Role,i≠j ∧ P (name i e) ∧ P (name j e)
def multiple (P:V→Prop) (e:Quad V):=link P e ∧ wide P e

theorem wire (g:Raw s t x y w R) (h:e∈t) (z:wide (seen L x y) e):w e∈points L via:=by
  obtain ⟨i,j,k,m,n⟩:=z
  refine List.mem_map.mpr ⟨(sky x y (name i e),sky x y (name j e)),mem_box.mpr ⟨m,n⟩,?_⟩
  have a:=g.sh _ h _ (chosen i e)
  have b:=g.sh _ h _ (chosen j e)
  have p:=gap_apart g.gp h k
  have u:=Field.mul_inv_cancel (show x (name i e)-x (name j e)≠0 by grind)
  have v:(y (name i e)-y (name j e))*(x (name i e)-x (name j e))⁻¹=(w e).1:=by
    grind
  simp only [via,sky,v,Prod.ext_iff]
  grind

theorem spot (g:Raw s t x y w R)
    (h:e∈t) (z:wide (seen L x y) e) (u:attends e p)
    (j:f∈t) (b:wide (seen L x y) f) (a:attends f p) (pq:e≠f):
    seen (knot L) x y p:=by
  refine List.mem_map.mpr ⟨(w e,w f),mem_box.mpr ⟨wire g h z,wire g j b⟩,?_⟩
  have d:(w e).1≠(w f).1:=fun k=>pq (Variation.equal_gradient g.gr g.sh h j u a k)
  have c:=Field.mul_inv_cancel (show (w e).1-(w f).1≠0 by grind)
  have v:=g.sh _ h _ u
  have r:=g.sh _ j _ a
  have l:((w f).2-(w e).2)*((w e).1-(w f).1)⁻¹=x p:=by grind
  simp only [meet,l,sky,Prod.ext_iff];grind

theorem doubles (g:Raw s t x y w R) (no:¬extra x y s L (knot L)) :
    count t (multiple (seen L x y)) ≤ count s (fun i=>¬seen L x y i):=by
  let E:=Hol.select t (multiple (seen L x y))
  have part:E.Sublist t:=List.filter_sublist
  have grab (e:Quad V) :∃p:V, e∈E→¬seen L x y p ∧ attends e p:=by
    by_cases h:e∈E
    · obtain ⟨_,⟨_,j,_,b⟩,_⟩:=select_in h
      exact ⟨_,fun _=>⟨b,chosen j e⟩⟩
    exact ⟨e.a,fun u=>False.elim (h u)⟩
  let p:=fun e=>(grab e).choose
  have z (e:Quad V) (h:e∈E):¬seen L x y (p e) ∧ attends e (p e):=(grab e).choose_spec h
  refine charge (m:=Hol.select s (fun i=>¬seen L x y i)) (f:=p)
    (g.gr.nd.sublist part) (fun _ h=>selected.mpr
      ⟨incident_mem g.gr (part.subset h) (z _ h).2,(z _ h).1⟩) ?_
  intro e he f hf eq
  apply Classical.byContradiction
  intro u
  have v:attends f (p e):=eq ▸ (z _ hf).2
  exact no ⟨_,incident_mem g.gr (part.subset he) (z _ he).2,(z _ he).1,
    spot g (part.subset he) (select_in he).2.2 (z _ he).2 (part.subset hf) (select_in hf).2.2 v u⟩

end
end Array101.Glass
