import ApertureRawDefs101
/- VERIFICATION ONLY. Verbatim private input Geometry101.lean, CapAD through CapViewAD. Replace import of this file by Geometry101 in Mathlib; never import both. -/
/- CapAD101 -/
section
namespace CapAD101
open Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {α β ε ω : Type}
def mass (s : List α) (f : α → Nat) : Nat := (s.map f).sum
@[simp] theorem mass_nil (f : α → Nat) : mass [] f = 0 := rfl
@[simp] theorem mass_cons (a : α) (s : List α) (f : α → Nat) :
    mass (a::s) f = f a + mass s f := by simp [mass]
theorem mass_const (s : List α) (c : Nat) : mass s (fun _ => c) = s.length * c := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih, Nat.succ_mul, Nat.add_comm]
theorem mass_mono {s : List α} {f g : α → Nat} (h : ∀ x ∈ s, f x ≤ g x) :
    mass s f ≤ mass s g := by
  induction s with
  | nil => simp
  | cons a s ih =>
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx])) |>
      (by simpa only [mass_cons] using ·)
theorem mass_perm {s t : List α} (h : s.Perm t) (f : α → Nat) : mass s f = mass t f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b t => simp only [mass_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
theorem mass_subset {s t : List α} (nd : s.Nodup) (sub : ∀ x ∈ s, x ∈ t)
    (f : α → Nat) : mass s f ≤ mass t f := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp nd
    rw [mass_perm (List.perm_cons_erase (sub a (by simp))), mass_cons, mass_cons]
    apply Nat.add_le_add_left
    apply ih hs
    intro x hx
    have hxa : x ≠ a := by intro h; subst x; exact ha hx
    exact (List.mem_erase_of_ne hxa).mpr (sub x (by simp [hx]))
def tick (P : Prop) : Nat := if P then 1 else 0
@[simp] theorem tick_true {P : Prop} (h : P) : tick P = 1 := by simp [tick, h]
@[simp] theorem tick_false {P : Prop} (h : ¬P) : tick P = 0 := by simp [tick, h]
variable {V S : List α} {g : α → α → Nat} {L k q H D : Nat} {ind : List α → Prop}
variable {places : List ω} {G : ω → α → α → Nat}
/-- Four distinct labels on a retained mark. No choices of preferred pair are required. -/
structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α
def edges (e : Quad α) : List (α × α) :=
  [(e.a,e.b),(e.c,e.d),(e.a,e.c),(e.b,e.d),(e.a,e.d),(e.b,e.c)]
def doubleZero (z : α → Prop) (e : Quad α) := ∃ p ∈ edges e, z p.1 ∧ z p.2
variable {E : List (Quad α)} {J : List β} {Z : β → α → Prop} {A : β → ω → α → Nat} {U B : Nat}
theorem length_sub {s t : List α} (nd : s.Nodup) (sub : ∀ x ∈ s, x ∈ t) :
    s.length ≤ t.length := by simpa [mass_const] using mass_subset nd sub (fun _ => 1)
end
end CapAD101
end

/- CapADScale101 -/
section
namespace CapAD101
open Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {α β ω : Type} {V S : List α} {k D H U B : Nat} {E : List (Quad α)} {J : List β} {Z : β → α → Prop} {places : List ω} {G : ω → α → α → Nat} {A : β → ω → α → Nat}
def pop (V : List α) (P : α → Prop) := mass V (fun x => tick (P x))
def proper (e : Quad α) := [e.a,e.b,e.c,e.d].Nodup
end
end CapAD101
end

/- CapDetField101 -/
section
namespace CapVal101
open Lean.Grind Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {F α ι ω : Type} [Lean.Grind.Field F]
def fs (s : List α) (f : α → F) := (s.map f).sum
section
variable  {x y : F} {t u : Int}
end
section
def wedge (x y : ι → F) (i j : ι) := x i * y j - x j * y i
end
section
def word (x : ι → F) (s : List ι) := (s.map x).prod
structure Table (ι : Type) (d : Nat) where
  cols : List Nat
  nd : cols.Nodup
  mon : Nat → List ι
  degree : ∀ i ∈ cols, (mon i).length = d
end
end
end CapVal101
end

/- CapAtomAD101 -/
section
namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ι ω : Type} [Lean.Grind.Field F] {C : List Nat} {V : List α} {X : α → ι → F} {P : List ω}  {h : ω → α → Int} {G : ω → α → α → Nat} {H d D k : Nat}
section
end
abbrev Tower (ι : Type) := (d : Nat) → Table ι d
end
end CapVal101
end

/- CapPlaneAD101 -/
section
namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1600000
abbrev XYZ := Fin 3
/-- y,z monomials; then x,y,z monomials.  Each exponent vector occurs once. -/
def yz : Nat → List (List XYZ)
  | 0 => [[]]
  | n+1 => (yz n).map (fun s => 1::s) ++ [List.replicate (n+1) 2]
def xyz : Nat → List (List XYZ)
  | 0 => [[]]
  | n+1 => (xyz n).map (fun s => 0::s) ++ yz (n+1)
theorem yz_data (d : Nat) {s : List XYZ} (hs : s ∈ yz d) : s.length = d ∧ 0 ∉ s := by
  induction d generalizing s with
  | zero => simp [yz] at hs; simp [hs]
  | succ n ih =>
    rw [yz,List.mem_append] at hs
    rcases hs with hm|hm
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hl,hz⟩ := ih ht
      simp [hl,hz]
    · obtain rfl := List.mem_singleton.mp hm
      simp [List.mem_replicate]
theorem xyz_data (d : Nat) {s : List XYZ} (hs : s ∈ xyz d) : s.length = d := by
  induction d generalizing s with
  | zero => simp [xyz] at hs; simp [hs]
  | succ n ih =>
    rw [xyz,List.mem_append] at hs
    rcases hs with hm|hm
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      rw [List.length_cons,ih ht]
    · exact (yz_data _ hm).1
theorem yz_distinct (d : Nat) : (yz d).Pairwise (fun s t => ¬s.Perm t) := by
  induction d with
  | zero => simp [yz]
  | succ n ih =>
    rw [yz,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,by simp,?_⟩
    · simpa only [List.perm_cons] using ih
    · intro s hs t ht hp
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
      obtain rfl := List.mem_singleton.mp ht
      have h := hp.mem_iff.mp (show (1:XYZ) ∈ 1::u by simp)
      simp [List.mem_replicate] at h
theorem xyz_distinct (d : Nat) : (xyz d).Pairwise (fun s t => ¬s.Perm t) := by
  induction d with
  | zero => simp [xyz]
  | succ n ih =>
    rw [xyz,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,yz_distinct _,?_⟩
    · simpa only [List.perm_cons] using ih
    · intro s hs t ht hp
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
      exact (yz_data _ ht).2 (hp.mem_iff.mp (by simp))
def plane : Tower XYZ := fun d => {
  cols := List.range (xyz d).length
  nd := List.nodup_range
  mon := fun i => ((xyz d)[i]?).getD []
  degree := by
    intro i hi
    have h := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem h]
    exact xyz_data d (List.getElem_mem h)
}
theorem plane_unique (d : Nat) (i j : Nat) (hi : i ∈ (plane d).cols) (hj : j ∈ (plane d).cols)
    (hp : ((plane d).mon i).Perm ((plane d).mon j)) : i = j := by
  have h₁ : i < (xyz d).length := List.mem_range.mp hi
  have h₂ : j < (xyz d).length := List.mem_range.mp hj
  simp only [plane,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.getD_some] at hp
  have hr := List.pairwise_iff_getElem.mp (xyz_distinct d)
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (hr i j h₁ h₂ h hp)
  · exact h
  · exact False.elim (hr j i h₂ h₁ h hp.symm)
end
end CapVal101
end

/- CapPole101 -/
section
namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1200000
variable {F α ι ω : Type} [Lean.Grind.Field F] {V : List α} {X : α → ι → F} {P : List ω}  {h : ω → α → Int} {G : ω → α → α → Nat} {H : Nat} {e : Quad α} {E : List (Quad α)} {a b c : α} {r : F}
def inner (e : Quad α) (a b : α) := (a,b) ∈ edges e ∨ (b,a) ∈ edges e
theorem direct_data (hp : proper e)
    (hv : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V) (he : (a,b) ∈ edges e) :
    a ∈ V ∧ b ∈ V ∧ a ≠ b := by
  simp [proper] at hp
  simp [edges] at he
  grind
theorem inner_data (hp : proper e)
    (hv : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V) (he : inner e a b) :
    a ∈ V ∧ b ∈ V ∧ a ≠ b := by
  rcases he with he|he
  · exact direct_data hp hv he
  · obtain ⟨h₁,h₂,hn⟩ := direct_data hp hv he
    exact ⟨h₂,h₁,hn.symm⟩
end
end CapVal101
end

/- CapDivisor101 -/
section
namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1600000
variable {F α ω : Type} [Lean.Grind.Field F] {P : List ω}  {V : List α} {X : α → XYZ → F} {a b : α} {H : Nat}
structure DistinctPoints (V : List α) (X : α → XYZ → F) : Prop where
  nz : ∀ a ∈ V, ∃ i, X a i ≠ 0
  distinct : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ i j, wedge (X a) (X b) i j ≠ 0
end
end CapVal101
end

/- CapMeet101 -/
section
namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 2200000
variable {F α ι ω : Type} [Lean.Grind.Field F]  {V : List α} {a b c j i : α} {X : α → XYZ → F} {L H : Nat}
def orient3 (A B C : XYZ → F) :=
  A 0*wedge B C 1 2 - A 1*wedge B C 0 2 + A 2*wedge B C 0 1
end
end CapVal101
end

/- CapGauge101 -/
section
namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ω : Type} [Lean.Grind.Field F]  {V S : List α} {a b c : α} {X : α → XYZ → F} {E G : List (Quad α)} {e : Quad α} {x y z r t : F} {s u : List (Quad α)} {k j J T H : Nat}
structure GeometryGraph (V : List α) (E : List (Quad α)) (X : α → XYZ → F) : Prop where
  points : DistinctPoints V X
  properE : ∀ e ∈ E, proper e
  vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V
theorem pop_filter {β : Type} (s : List β) (P : β → Prop) :
    pop s P = (s.filter fun a => decide (P a)).length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    unfold pop at *
    by_cases hp : P a
    · simp [hp,ih,Nat.add_comm]
    · simp [hp,ih]
def attends (e : Quad α) (a : α) := a=e.a ∨ a=e.b ∨ a=e.c ∨ a=e.d
def CollinearRows (X : α → XYZ → F) (E : List (Quad α)) :=
  ∀ e ∈ E, ∀ z, attends e z → ∃ r t : F, ∀ i, X z i=r*X e.a i+t*X e.b i
theorem inner_attends (h : inner e a b) : attends e a ∧ attends e b := by
  simp [inner,edges] at h
  unfold attends
  grind
theorem inner_of_attends (ha : attends e a) (hb : attends e b) (hn : a ≠ b) :
    inner e a b := by
  unfold attends at ha hb
  simp [inner,edges]
  grind
theorem collinear_span (g : GeometryGraph V E X) (h : CollinearRows X E)
    (he : e ∈ E) (hac : inner e a c) (hb : attends e b) :
    ∃ r t, ∀ i, X b i = r*X a i+t*X c i := by
  obtain ⟨ha,hc,hne⟩ := inner_data (g.properE _ he) (g.vertices _ he) hac
  obtain ⟨p,q,hpq⟩ := g.points.distinct _ ha _ hc hne
  obtain ⟨u,w,ha'⟩ := h _ he a (inner_attends hac).1
  obtain ⟨x,y,hc'⟩ := h _ he c (inner_attends hac).2
  obtain ⟨k,l,hb'⟩ := h _ he b hb
  have hd : u*y-w*x ≠ 0 := by
    have hw : wedge (X a) (X c) p q=(u*y-w*x)*wedge (X e.a) (X e.b) p q := by
      unfold wedge
      rw [ha',ha',hc',hc']
      grind
    rw [hw] at hpq
    grind
  refine ⟨(k*y-l*x)/(u*y-w*x),(u*l-w*k)/(u*y-w*x),?_⟩
  intro i
  rw [hb',ha',hc']
  grind
def UniquePairs (E : List (Quad α)) :=
  ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f
end
end CapVal101
end

/- CapPrune101 -/
section
namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α β : Type} [Lean.Grind.Field F] {V S W : List α} {a b c : α} {X : α → XYZ → F} {E G Z : List (Quad α)} {e f : Quad α} {m k r n u : Nat}
/-- Different original marks must belong to different projective lines.
It suffices that some vertex of each first mark be off the second. -/
def ApartRows (X : α → XYZ → F) (E : List (Quad α)) :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∃ a, attends e a ∧ orient3 (X a) (X f.a) (X f.b) ≠ 0
structure FrameGraph (V : List α) (E : List (Quad α)) (X : α → XYZ → F) : Prop where
  g : GeometryGraph V E X
  col : CollinearRows X E
  nv : V.Nodup
  nd : E.Nodup
  uq : UniquePairs E
  apart : ApartRows X E
theorem FrameGraph.restrict (h : FrameGraph V E X) (hs : S.Sublist V)
    (hg : G.Sublist E) (hv : ∀ e ∈ G, e.a ∈ S ∧ e.b ∈ S ∧ e.c ∈ S ∧ e.d ∈ S) :
    FrameGraph S G X := by
  have u : DistinctPoints S X :=
    ⟨fun i hi => h.g.points.nz i (hs.subset hi),
     fun i hi j hj => h.g.points.distinct i (hs.subset hi) j (hs.subset hj)⟩
  exact ⟨⟨u,fun _ he => h.g.properE _ (hg.subset he),hv⟩,
    fun _ he => h.col _ (hg.subset he),h.nv.sublist hs,h.nd.sublist hg,
    fun _ he _ hf => h.uq _ (hg.subset he) _ (hg.subset hf),
    fun _ he _ hf => h.apart _ (hg.subset he) _ (hg.subset hf)⟩
theorem incident_mem (h : FrameGraph V E X) (he : e ∈ E) (ha : attends e a) : a ∈ V := by
  have hv := h.g.vertices _ he
  rcases ha with rfl|rfl|rfl|rfl <;> simp [hv]
theorem tick_le (P : Prop) : tick P ≤ 1 := by unfold tick; split <;> omega
theorem span_orient_zero {A B C : XYZ → F} {r t : F}
    (hr : ∀ i, A i = r*B i + t*C i) : orient3 A B C = 0 := by
  unfold orient3 wedge
  simp only [hr]
  grind
theorem orient_change_right {A B C D Y : XYZ → F} {r t p q : F}
    (h₁ : ∀ i, D i = r*B i+t*C i) (h₂ : ∀ i, Y i = p*B i+q*C i) :
    orient3 A D Y = (r*q-t*p)*orient3 A B C := by
  unfold orient3 wedge
  simp only [h₁,h₂]
  grind
theorem off_survivor (h : FrameGraph V E X) (he : e ∈ E) (hf : f ∈ E)
    (hne : e ≠ f) (ha : attends f a) {i j : α} (hij : inner f i j) :
    ∃ b, attends e b ∧ a ≠ b ∧ orient3 (X b) (X i) (X j) ≠ 0 := by
  obtain ⟨b,hb,hn⟩ := h.apart _ he _ hf hne
  have h₁ : a ≠ b := by
    intro hab
    obtain ⟨_,_,hzero⟩ := h.col _ hf _ ha
    subst b
    exact hn (span_orient_zero hzero)
  obtain ⟨r,t,hD⟩ := collinear_span h.g h.col hf hij (Or.inl rfl)
  obtain ⟨p,q,hY⟩ := collinear_span h.g h.col hf hij (Or.inr (Or.inl rfl))
  refine ⟨b,hb,h₁,?_⟩
  intro hz
  rw [orient_change_right hD hY,hz] at hn
  grind
end
end CapVal101
end

/- CapBall101 -/
section
namespace CapBall101
open CapAD101
open Classical
noncomputable section
variable {V I : Type} {s : List V} {l : List I} {A B : I → V} {g : V → V → Nat}
abbrev Four := CapRoles101.Quad
structure Family (s : List V) (l : List I) (q : I → Four V) : Prop where
  ids : l.Nodup
  member : ∀ e ∈ l, (q e).InList s
  distinct : ∀ e ∈ l, (q e).Distinct
  unique : CapRoles101.PairUnique l q
variable {q q' : I → Four V} {r : List I} {z : V} {p : Four V}
theorem Family.relabel (h : Family s l q)
    (hd : ∀ e ∈ l, (q' e).Distinct)
    (hu : ∀ e ∈ l, ∀ a, (q' e).Uses a → (q e).Uses a) : Family s l q' := by
  refine ⟨h.ids,?_,hd,?_⟩
  · intro e he
    have hm (a : V) (ha : (q' e).Uses a) : a ∈ s := by
      have hs := h.member e he
      have := hu e he a ha
      unfold CapRoles101.Quad.Uses at this
      unfold CapRoles101.Quad.InList at hs
      grind
    exact ⟨hm _ (.inl rfl),hm _ (.inr (.inl rfl)),hm _ (.inr (.inr (.inl rfl))),
      hm _ (.inr (.inr (.inr rfl)))⟩
  · intro e he f hf a b hn h₁ h₂ h₃ h₄
    exact h.unique e he f hf a b hn (hu e he _ h₁) (hu e he _ h₂)
      (hu f hf _ h₃) (hu f hf _ h₄)
def convert (e : Quad V) : Four V := ⟨e.a,e.b,e.c,e.d⟩
theorem convert_distinct {e : Quad V} (h : proper e) : (convert e).Distinct := by
  simp [proper] at h
  unfold CapRoles101.Quad.Distinct convert
  grind
def Reorder (p q : Four V) : Prop :=
  q.Distinct ∧ ∀ a, q.Uses a → p.Uses a
variable {E : List (Quad V)}
def order : CapChart101.Role → Nat
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
theorem pair_order {role : V → CapChart101.Role} {e : Quad V}
    (hr : (convert e).Aligned role) {a b : V}
    (h : (a,b) ∈ edges e) : order (role a) < order (role b) := by
  obtain ⟨hA,hB,hC,hD⟩ := hr
  simp only [convert] at hA hB hC hD
  simp [edges] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [hA,hB,hC,hD,order]
theorem unoriented {a b : V} {e : Quad V} (hne : a ≠ b)
    (ha : (convert e).Uses a) (hb : (convert e).Uses b) :
    (a,b) ∈ edges e ∨ (b,a) ∈ edges e := by
  simp [convert,CapRoles101.Quad.Uses] at ha hb
  simp [edges]
  grind
theorem directed_family (he : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) :
    ∃ r : List (Quad V), r.Sublist E ∧ E.length ≤ 256*r.length ∧ Family s r convert := by
  obtain ⟨role,r,hr,hb,hrole⟩ := CapRoles101.coherent_roles s E convert hm
    (fun e h => convert_distinct (hp e h))
  refine ⟨r,hr,hb,he.sublist hr,fun e h => hm _ (hr.subset h),
    fun e h => convert_distinct (hp _ (hr.subset h)),?_⟩
  intro e he' f hf a b hn hae hbe haf hbf
  have h := hu e (hr.subset he') f (hr.subset hf)
  rcases unoriented hn hae hbe with h₁|h₁ <;> rcases unoriented hn haf hbf with h₂|h₂
  · exact h _ h₁ h₂
  · have := pair_order (hrole e he') h₁
    have := pair_order (hrole f hf) h₂
    omega
  · have := pair_order (hrole e he') h₁
    have := pair_order (hrole f hf) h₂
    omega
  · exact h _ h₁ h₂
end
end CapBall101
end

/- CapBackedAD101 -/
section
namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ω : Type} [Lean.Grind.Field F] {V S : List α} {X Y : α → XYZ → F} {E G : List (Quad α)}  {B C J L T M N D : Nat}
def ThinLines (V : List α) (X : α → XYZ → F) :=
  ∀ a ∈ V, ∀ b ∈ V, a ≠ b → pop V (fun z => orient3 (X z) (X a) (X b) = 0) ≤ 4
def poly101 (n : Nat) (c : Nat → F) (x : XYZ → F) :=
  fs (plane n).cols (fun j => word x ((plane n).mon j) * c j)
/-- A true low-degree curve condition on a no-five graph over F.
The columns enumerate *all* ternary monomials up to permutation, without
duplicates, by plane_full and plane_unique. -/
def CurveBound (V : List α) (X : α → XYZ → F) (E : List (Quad α)) (D : Nat) :=
  ∀ n : Nat, 0<n → n≤D → ∀ c : Nat → F, (∃ j ∈ (plane n).cols, c j ≠ 0) →
    pop E (doubleZero (fun a => poly101 n c (X a)=0)) ≤ V.length^2 / D^5
variable {R₀ : Type} [Lean.Grind.Field R₀] [LE R₀] [LT R₀] [Std.IsLinearOrder R₀] [Std.LawfulOrderLT R₀] [Lean.Grind.OrderedRing R₀]
def CurveTail (F α : Type) [Lean.Grind.Field F] (D N : Nat) :=
  ∀ (S : List α) G (Y : α → XYZ → F), FrameGraph S G Y →
    ThinLines S Y → N ≤ S.length → CurveBound S Y G D
end
end CapVal101
end

/- CapViewAD101 -/
section
namespace CapViewAD101
open Lean.Grind Classical CapAD101 CapVal101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ι β : Type} [Lean.Grind.Field F] {V : List α} {l : List ι} {q : ι → CapRoles101.Quad α} {x y : α → F} {a b z : α}
def pack (q : CapRoles101.Quad α) : Quad α := ⟨q.a,q.b,q.c,q.d⟩
def records (l : List ι) (q : ι → CapRoles101.Quad α) := l.map (fun e => pack (q e))
def point (x y : α → F) (a : α) (i : XYZ) :=
  if i=0 then x a else if i=1 then y a else (1:F)
theorem coord_expr (x y : α → F) (a b z : α) :
    orient3 (point x y z) (point x y a) (point x y b) =
    x z*(y a-y b)-y z*(x a-x b)+(x a*y b-x b*y a) := by
  change x z*(y a*1-1*y b)-y z*(x a*1-1*x b)+1*(x a*y b-y a*x b) = _
  grind
theorem graph_line {m k : F}
    (ha : y a=m*x a+k) (hb : y b=m*x b+k) (hz : y z=m*x z+k) (hn : x a≠x b) :
    ∃ r t, ∀ i, point x y z i=r*point x y a i+t*point x y b i := by
  let r := (x z - x b)/(x a - x b)
  have hr : r*(x a-x b)=x z-x b := Lean.Grind.Field.div_mul_cancel (by grind)
  refine ⟨r,1-r,?_⟩
  intro i
  unfold point
  split
  · grind
  split
  · rw [ha,hb,hz]
    have := congrArg (fun t => m*t) hr
    grind
  · grind
theorem points_distinct (h : CapRecords101.Points V x y) :
    DistinctPoints V (point x y) := by
  constructor
  · intro a _
    exact ⟨2,show (1:F) ≠ 0 by grind⟩
  · intro a ha b hb hn
    by_cases hx : x a=x b
    · have hy : y a≠y b := fun he => hn (h _ ha _ hb hx he)
      exact ⟨1,2,show y a*1-1*y b ≠ 0 by grind⟩
    · exact ⟨0,2,show x a*1-1*x b ≠ 0 by grind⟩
theorem injective_map101 {f : ι → β} (nd : l.Nodup)
    (h : ∀ e ∈ l, ∀ g ∈ l, f e=f g → e=g) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))⟩
    intro hm
    obtain ⟨g,hg,hge⟩ := List.mem_map.mp hm
    exact he ((h g (by simp [hg]) e (by simp) hge) ▸ hg)
theorem packed_proper (p : CapRoles101.Quad α) (h : p.Distinct) : proper (pack p) := by
  simp [proper,pack]
  unfold CapRoles101.Quad.Distinct at h
  grind
theorem pair_unique (h : CapProjection101.Data V l q x y) :
    UniquePairs (records l q) := by
  intro e he f hf p hpe hpf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  obtain ⟨a,b⟩ := p
  have han := inner_attends (e:=pack (q i)) (a:=a) (b:=b) (Or.inl hpe)
  have hbn := inner_attends (e:=pack (q j)) (a:=a) (b:=b) (Or.inl hpf)
  have hn := (direct_data (packed_proper _ (h.dist i hi)) (V:=V) (h.members i hi) hpe).2.2
  rw [h.uniq i hi j hj a b hn han.1 han.2 hbn.1 hbn.2]
theorem pack_off (h : CapProjection101.Data V l q x y)
    {i j : ι} (hi : i∈l) (hj : j∈l) (hne : i≠j) :
    ∃ z, (q i).Uses z ∧ ¬ (q j).Uses z := by
  apply Classical.byContradiction; intro hno
  have hh (z : α) (hz : (q i).Uses z) : (q j).Uses z :=
    Classical.byContradiction fun hn => hno ⟨z,hz,hn⟩
  exact hne (h.uniq _ hi _ hj _ _ (h.dist i hi).1 (Or.inl rfl) (Or.inr (Or.inl rfl))
    (hh _ (Or.inl rfl)) (hh _ (Or.inr (Or.inl rfl))))
theorem proj_line (h : CapProjection101.Data V l q x y) {i : ι} (hi : i∈l) :
    ∃ m k, x (q i).a ≠ x (q i).b ∧ ∀ z ∈ V, y z=m*x z+k ↔ (q i).Uses z := by
  obtain ⟨m,k,he⟩ := h.inc i hi
  exact ⟨m,k,fun hn => (h.dist i hi).1 (h.inj i hi _ _ (Or.inl rfl)
    (Or.inr (Or.inl rfl)) hn),CapRecords101.exact_hits h hi (w:=(m,k)) he⟩
theorem record_distinct (h : CapProjection101.Data V l q x y) :
    (records l q).Nodup := by
  apply injective_map101 h.edges
  intro i hi j hj he
  by_cases hn : i=j
  · exact hn
  obtain ⟨a,ha,hab⟩ := pack_off h hi hj hn
  have he' : pack (q i)=pack (q j) := he
  have ha' : attends (pack (q i)) a := ha
  rw [he'] at ha'
  exact False.elim (hab ha')
theorem lines_apart (h : CapProjection101.Data V l q x y) :
    ApartRows (point x y) (records l q) := by
  intro e he f hf hne
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have hij : i≠j := fun he => hne (by rw [he])
  obtain ⟨z,hz,hnot⟩ := pack_off h hi hj hij
  obtain ⟨m,k,hx,hgraph⟩ := proj_line h hj
  have hv := h.members j hj
  have ha := (hgraph _ hv.1).mpr (Or.inl rfl)
  have hb := (hgraph _ hv.2.1).mpr (Or.inr (Or.inl rfl))
  refine ⟨z,hz,?_⟩
  change orient3 (point x y z) (point x y (q j).a) (point x y (q j).b) ≠ 0
  intro hh
  apply hnot
  apply (hgraph z (h.mem hi hz)).mp
  rw [coord_expr,ha,hb] at hh
  grind
theorem record_frame (h : CapProjection101.Data V l q x y)
    (hp : CapRecords101.Points V x y) :
    FrameGraph V (records l q) (point x y) := by
  refine ⟨⟨points_distinct hp,?_,?_⟩,?_,h.vertices,record_distinct h,
    pair_unique h,lines_apart h⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact packed_proper _ (h.dist i hi)
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact h.members i hi
  · intro e he z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨m,k,hx,hgraph⟩ := proj_line h hi
    have hv := h.members i hi
    have ha := (hgraph _ hv.1).mpr (Or.inl rfl)
    have hb := (hgraph _ hv.2.1).mpr (Or.inr (Or.inl rfl))
    have hu := (hgraph z (h.mem hi hz)).mpr hz
    exact graph_line ha hb hu hx
theorem no_five (h : CapProjection101.Data V l q x y)
    (hp : CapRecords101.Points V x y)
    (vert : ∀ a ∈ V, pop V (fun z => x z=x a) ≤ 4) :
    ThinLines V (point x y) := by
  intro a ha b hb hab
  by_cases hx : x a=x b
  · have hy : y a≠y b := fun h' => hab (hp _ ha _ hb hx h')
    apply Nat.le_trans _ (vert _ ha)
    apply mass_mono
    intro z _
    by_cases he : x z=x a
    · rw [tick_true he]; exact tick_le _
    · have hh : orient3 (point x y z) (point x y a) (point x y b)≠0 := by
        rw [coord_expr,hx]
        grind
      rw [tick_false hh]; omega
  let m := (y a-y b)/(x a-x b)
  let k := y a-m*x a
  have hm : m*(x a-x b)=y a-y b := Lean.Grind.Field.div_mul_cancel (by grind)
  obtain ⟨U,hU,hcover⟩ := h.cap m k
  rw [pop_filter]
  apply Nat.le_trans _ hU
  apply length_sub (h.vertices.filter _)
  intro z hz
  obtain ⟨hz',hzero⟩ := List.mem_filter.mp hz
  have he : orient3 (point x y z) (point x y a) (point x y b)=0 :=
    of_decide_eq_true hzero
  rw [coord_expr] at he
  apply hcover z hz'
  unfold k
  have := congrArg (fun c => c*x z) hm
  have := congrArg (fun c => c*x a) hm
  grind
end
end CapViewAD101
end
