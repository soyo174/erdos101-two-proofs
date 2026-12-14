import BirdSpin101
namespace Array101.Bird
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

open Array101.Glass
open Aperture101.Motion (Jet Foot Flex)
open Aperture101.Trace Aperture101.Drift
variable {J:V→Jet K} {W:Quad V→K×K} {U U₀ V₀:K→Prop} {q₀:Role}

theorem narrow (g:Raw s t x y w R) (r:Travel t x w J)
    (h:e∈t) (v:wide (still J) e) (u:attends e p) :
    (J p).dy=(w e).1*(J p).dx:=by
  obtain ⟨i,j,ij,ui,uj⟩:=v
  obtain ⟨m,b,_,_,z⟩:=r.moves _ h
  have s:=gap_apart g.gp h ij
  have h₁:=(z i).1
  have h₂:=(z j).1
  unfold still at *
  have mm:m*(x (name i e)-x (name j e))=0:=by grind
  have c:m=0 ∧ b=0:=by grind
  have y (i:Role): (J (name i e)).dy=(w e).1*(J (name i e)).dx:=by
    have:=(z i).1;grind
  rcases u with rfl|rfl|rfl|rfl
  · exact y .A
  · exact y .B
  · exact y .C
  exact y .D

theorem joint (g:Raw s t x y w R) (r:Travel t x w J)
    (h:e∈t) (z:wide (still J) e) (u:attends e p)
    (j:f∈t) (b:wide (still J) f) (a:attends f p) (pq:e≠f):still J p:=by
  have d:(w e).1≠(w f).1:=fun k=>pq (Variation.equal_gradient g.gr g.sh h j u a k)
  have he:=narrow g r h z u
  have hf:=narrow g r j b a
  have:((w e).1-(w f).1)*(J p).dx=0:=by grind
  unfold still;grind

theorem two_or_more (g:Raw s t x y w R) (r:Travel t x w J) :
    count t (multiple (still J)) ≤ count s (fun i=>¬still J i):=by
  let E:=Hol.select t (multiple (still J))
  have part:E.Sublist t:=List.filter_sublist
  have grab (e:Quad V) :∃p:V, e∈E→¬still J p ∧ attends e p:=by
    by_cases h:e∈E
    · obtain ⟨_,⟨_,j,_,b⟩,_⟩:=select_in h
      exact ⟨_,fun _=>⟨b,chosen j e⟩⟩
    exact ⟨e.a,fun u=>False.elim (h u)⟩
  let p:=fun e=>(grab e).choose
  have z (e:Quad V) (h:e∈E):¬still J (p e) ∧ attends e (p e):=(grab e).choose_spec h
  refine charge (m:=Hol.select s (fun i=>¬still J i)) (f:=p)
    (g.gr.nd.sublist part) (fun _ h=>selected.mpr
      ⟨incident_mem g.gr (part.subset h) (z _ h).2,(z _ h).1⟩) ?_
  intro e he f hf eq
  apply Classical.byContradiction
  intro u
  have v:attends f (p e):=eq ▸ (z _ hf).2
  exact (z _ he).1
    (joint g r (part.subset he) (select_in he).2.2 (z _ he).2 (part.subset hf) (select_in hf).2.2 v u)

theorem motion (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (hp:0<B):
    ∃N:Nat,∀ {s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {J:V→Jet K},
      N≤s.length→Raw s t x y w R→Strong s t d→Travel t x w J→
      s.length≤B*count s (still J)→∀i∈s,still J i:=by
  obtain ⟨n₀,h₀⟩:=rare law cg bar cp R (4*Glass.toll d B) 0
  obtain ⟨n₁,h₁⟩:=rare law cg bar cp R (4*Glass.toll d B) 1
  obtain ⟨n₂,h₂⟩:=rare law cg bar cp R (4*Glass.toll d B) 2
  obtain ⟨n₃,h₃⟩:=rare law cg bar cp R (4*Glass.toll d B) 3
  refine ⟨n₀+n₁+n₂+n₃+2*d*B,?_⟩
  intro s t x y w J n g c r mb i hi
  apply Classical.byContradiction
  intro no
  let P:=still J
  have q₀:0<count s (fun p=>¬P p):=List.length_pos_of_mem
    (selected.mpr ⟨hi,no⟩:i∈Hol.select s (fun p=>¬P p))
  have p:=Glass.height q₀ (show 2*d*B≤s.length by omega) mb
    (Nat.le_trans (c P) (Nat.mul_le_mul_left d (account t P))) (two_or_more g r) (pairs g P) hp
  have l:=plus4 t (single P) (only 0 P) (only 1 P) (only 2 P) (only 3 P) (by
    rintro e _ ⟨j,h,a⟩
    simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at h;grind)
  have v:=Nat.le_trans p (Nat.mul_le_mul_left _ l)
  have e₀:=h₀ (show s.length≥n₀ by omega) g r
  have e₁:=h₁ (show s.length≥n₁ by omega) g r
  have e₂:=h₂ (show s.length≥n₂ by omega) g r
  have e₃:=h₃ (show s.length≥n₃ by omega) g r
  simp only [P,Nat.mul_add,Nat.mul_assoc,Nat.pow_two] at v e₀ e₁ e₂ e₃
  omega

end
end Array101.Bird

#print axioms Array101.Bird.motion