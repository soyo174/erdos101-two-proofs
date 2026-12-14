import ApertureBranches101
/- A pruned patch can safely reinsert every two-hop mark at once. -/
namespace Aperture101.Horizon
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K M : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m : Nat}
variable {R T : K}

variable {A N L : Nat} {Tag : Type} {aa bb cc : V→Tag} {l : List V}

open Burst Radar
variable {B D k J G : Nat} {U : Nat→List (Quad V)} {W : List (Quad V)}

def hostile (i : V) (l : List V) (e : Quad V) :=
  ∃ j, attends e j ∧ j≠i ∧ j∉l

theorem leverage (g : FrameGraph s P (point x y))
    (sh : Shines P x y Z) (sep : Gap dots P x) (fr : FrameGraph l t (point x y))
    (subt : t.Sublist P) (lost : P.length < t.length+8*n*n)
    (hi : Branch P n i) : ∃W⊆P, W.Nodup ∧ 2*n≤W.length ∧
      ∀f∈W, attends f i ∧ (∀j, attends f j → j=i ∨ j∈l) := by
  obtain ⟨Q,q,nd,many,hit⟩ := hi
  let M := part Q (hostile i l)
  have small : M.length<n := by
    apply Classical.byContradiction
    intro excess
    let pick : Quad V→V := fun e=> if h : hostile i l e then Classical.choose h else i
    have safe {e : Quad V} (he : e∈M) : attends e (pick e) ∧ pick e≠i ∧ pick e∉l := by
      have h := (mem.mp he).2
      rw [show pick e=Classical.choose h from dif_pos h]
      exact Classical.choose_spec h
    have diff : (M.map pick).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (show M.Nodup from cell nd)
      intro e f he hf ne eq
      have he' := (mem.mp he).1
      have hf' := (mem.mp hf).1
      exact ne (two_labels g sh sep (q he') (q hf') (hit _ he').1 (hit _ hf').1
        (safe he).1 (eq ▸ (safe hf).1) (Ne.symm (safe he).2.1))
    let B := part P (fun e=>e∉t)
    have enough : ∀j∈M.map pick, 64*n≤(pencil B j).length := by
      intro j hj
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
      have deg := (hit _ (mem.mp he).1).2 (pick e) (safe he).1
      refine Nat.le_trans deg ((cell g.nd).length_le_of_subset ?_)
      intro f hf
      obtain ⟨fp,fj⟩ := mem.mp hf
      exact mem.mpr ⟨mem.mpr ⟨fp,fun h=>(safe he).2.2 (incident_mem fr h fj)⟩,fj⟩
    have many' := fan_mass diff enough (by rw [List.length_map];omega)
    have u : t.length≤(part P fun e=>e∈t).length :=
      fr.nd.length_le_of_subset fun _ h=>mem.mpr ⟨subt.subset h,h⟩
    have comb := balance P (fun e=>e∈t)
    unfold B at many'
    omega
  refine ⟨part Q fun e=>¬hostile i l e,List.Subset.trans (sub _ _) q,cell nd,?_,?_⟩
  · have eq := balance Q (hostile i l)
    unfold M at small
    omega
  intro f hf
  obtain ⟨h,b⟩ := mem.mp hf
  refine ⟨(hit f h).1,?_⟩
  intro j hj
  by_cases hji : j=i
  · exact .inl hji
  · exact .inr (Classical.byContradiction (fun a=>b ⟨j,hj,hji,a⟩))


theorem fortify (g : FrameGraph s P (point x y))
    (sh : Shines P x y Z) (sep : Gap dots P x) (ks : k≤n)
    (cheap : 2*k*s.length<8*n*n) :
    ∃ u F, u.Sublist s ∧ F.Sublist P ∧ FrameGraph u F (point x y) ∧
      (∀ i∈u,2*k≤(pencil F i).length) ∧
      ∀e∈P, (∀i,attends e i → Branch P n i) → e∈F := by
  obtain ⟨l,t,ls,tp,fr,lost,md⟩ := prune g (2*k)
  let u := part s (fun i=>i∈l ∨ Branch P n i)
  let F := part P (fun e=>∀i,attends e i→i∈u)
  have hp : P.length<t.length+8*n*n := by omega
  have ul : l⊆u := fun _ h=>mem.mpr ⟨ls.subset h,.inl h⟩
  have us : u.Sublist s := List.filter_sublist
  have fp : F.Sublist P := List.filter_sublist
  have incl : t⊆F := fun e h=>mem.mpr ⟨tp.subset h,fun _ ie=>ul (incident_mem fr h ie)⟩
  have ff := g.restrict us fp (fun e h=>by
    have v := (mem.mp h).2
    exact ⟨v _ (.inl rfl),v _ (.inr (.inl rfl)),v _ (.inr (.inr (.inl rfl))),
      v _ (.inr (.inr (.inr rfl)))⟩)
  refine ⟨u,F,us,fp,ff,?_,fun e h d=>mem.mpr ⟨h,fun i j=>mem.mpr
    ⟨incident_mem g h j,.inr (d _ j)⟩⟩⟩
  intro i hi
  rcases (mem.mp hi).2 with hi'|b
  · refine Nat.le_trans (md _ hi') ((cell fr.nd).length_le_of_subset ?_)
    intro f hf
    exact mem.mpr ⟨incl (mem.mp hf).1,(mem.mp hf).2⟩
  obtain ⟨W,w,nd,big,enter⟩ := leverage g sh sep fr tp hp b
  refine Nat.le_trans (by omega : 2*k≤W.length) (nd.length_le_of_subset ?_)
  intro f hf
  obtain ⟨fi,atf⟩ := enter _ hf
  refine mem.mpr ⟨mem.mpr ⟨w hf,?_⟩,fi⟩
  intro j hj
  rcases atf _ hj with rfl|jl
  · exact hi
  · exact ul jl

end
end Aperture101.Horizon
