import ApertureReserve101
/- Dispatching a scale: the paid labels seed one further round of line intersections. -/
namespace Aperture101.Radar
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V K M : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {i j : V} {e f z : Quad V} {r : Nat}
variable {W C : List V} {G J m k : Nat} {U : Nat → List (Quad V)}
open CapAD101 (mass tick mass_mono mass_const)

inductive Built (t : List (Quad V)) (l : List V) : Nat → V → Prop where
  | seed {m : Nat} {i : V} : i∈l → Built t l m i
  | step {m : Nat} {i : V} {W : List V} : Ready t W i →
      (∀j∈W, Built t l m j) → Built t l (m+1) i

theorem Built.more {l u : List V} (b : Built t l m i) (incl : l⊆u) : Built t u m i := by
  induction b with
  | seed h => exact .seed (incl h)
  | step h _ ih => exact .step h ih

theorem vertices (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) (sub : Q⊆t) (nd : Q.Nodup) (core : Core Q C)
    (many : 5*k*k≤Q.length) : k ≤ (Net.part C (fun i=>∃e∈Q,attends e i)).length := by
  let l := Net.part C (fun i=>∃e∈Q,attends e i)
  have next : Core Q l := by
    intro e he i j ie je ne
    rcases core _ he _ _ ie je ne with a|b
    · exact .inl (Net.mem.mpr ⟨a,e,he,ie⟩)
    · exact .inr (Net.mem.mpr ⟨b,e,he,je⟩)
  have cover := next.packed g sh sep sub nd
  change k ≤ l.length
  apply Nat.le_of_not_gt
  intro lt
  have lim := Nat.mul_lt_mul_of_pos_left lt (show 0<k by omega)
  have l2 := Nat.mul_le_mul_right l.length (Nat.le_of_lt lt)
  rw [Nat.mul_assoc] at many
  omega

def stock (G : Nat) := tariff (32*G)

theorem growth (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) (top : U J=t)
    (d : Descending (slot s x y Z) G J U) (w : 4≤G) (mj : m<J)
    (size : s.length < G*2^J) (live : Live s x y Z z G (2^m) (U m) W)
    {l : List V} (prior : ∀i∈W, Built t l m i) :
    ∃r⊆s, r.length≤stock G ∧ ∃H:List V, Live s x y Z z G (2^(m+1)) (U (m+1)) H ∧
      (∀i∈H,Built t (l++r) (m+1) i) ∧
      (m+1=J → ∃T:List (Quad V), T.Sublist t ∧ 5*2^J*2^J ≤ T.length ∧
        ∀e∈T, ∀i, attends e i → i∈H) := by
  obtain ⟨P,pu,nd,many,here⟩ := fan g thin sh sep top d w mj live
  have pt : P⊆t := by rw [←top];exact List.Subset.trans pu (d.list mj).subset
  have choose : ∃C⊆s, C.Nodup ∧ C.length≤32*G*2^(m+1) ∧ Core P C ∧ (m+1=J → C=s) := by
    by_cases last : m+1=J
    · refine ⟨s,List.Subset.refl _,g.nv,?_,?_,fun _=>rfl⟩
      · rw [last,Nat.mul_assoc];omega
      · intro e he i j ie _ _
        exact .inl (incident_mem g (pt he) ie)
    obtain ⟨C,a,b,q,k⟩ := barrier g sh sep pt (z:=z) (r:=4*G*2^(m+1)) (fun e h=>(here _ h).2)
    exact ⟨C,a,b,by rw [←Nat.mul_assoc,←Nat.mul_assoc] at q;exact q,k,fun e=>(last e).elim⟩
  obtain ⟨C,a,b,q,k,c⟩ := choose
  obtain ⟨r,rs,small,T,ts,full,stmt⟩ := reserve g sh sep pt nd k (fun e h=>(here _ h).1)
    b (by omega) (Nat.pow_pos (by decide)) q many
  let H := Net.part C (fun i=>∃e∈T,attends e i)
  have tp := ts.subset
  have core : Core T C := fun e he=> k _ (tp he)
  have yes := vertices g sh sep (List.Subset.trans tp pt) (nd.sublist ts) core full
  refine ⟨r,List.Subset.trans rs a,small,H,⟨List.Subset.trans (Net.sub _ _) a,Net.cell b,yes,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨e,he,ie⟩ := (Net.mem.mp hi).2
    exact ⟨e,pu (tp he),ie,(here _ (tp he)).2⟩
  · intro i hi
    obtain ⟨ic,e,he,ie⟩ := Net.mem.mp hi
    rcases stmt _ he i ic ie with seed|ready
    · exact .seed (List.mem_append.mpr (.inr seed))
    refine .step ready ?_
    intro j hj
    rcases List.mem_append.mp hj with old|new
    · exact (prior j old).more (by intro a h;exact List.mem_append.mpr (.inl h))
    · exact .seed (List.mem_append.mpr (.inr new))
  · intro last
    refine ⟨Net.part t (fun e=>e∈T),List.filter_sublist,?_,?_⟩
    · rw [←last]
      exact Nat.le_trans full ((nd.sublist ts).length_le_of_subset fun _ h=>Net.mem.mpr ⟨pt (tp h),h⟩)
    intro e he i ie
    have p := (Net.mem.mp he).2
    exact Net.mem.mpr ⟨by rw [c last];exact incident_mem g (pt (tp p)) ie,e,p,ie⟩


theorem schedule (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) (top : U J=t)
    (d : Descending (slot s x y Z) G J U) (w : 4≤G) (hz : z∈U 0) (jp : 1≤J)
    (size : s.length < G*2^J) :
    ∃ l⊆s, l.length ≤ 1+stock G*J ∧ ∃T:List (Quad V), T.Sublist t ∧
      5*2^J*2^J ≤ T.length ∧ ∀e∈T,∀i, attends e i → Built t l J i := by
  have chain (m : Nat) (mj : m≤J) :
      ∃ l⊆s, l.length ≤ 1+stock G*m ∧ ∃ H:List V, Live s x y Z z G (2^m) (U m) H ∧
        (∀i∈H,Built t l m i) ∧
        (m=J → ∃T:List (Quad V), T.Sublist t ∧ 5*2^J*2^J ≤ T.length ∧
          ∀e∈T,∀i, attends e i → i∈H) := by
    induction m with
    | zero =>
      have a := first g thin sh sep top d w hz
      exact ⟨[z.a],a.1,by simp,[z.a],a,fun _ h=>.seed h,fun eq=>by omega⟩
    | succ m ih =>
      obtain ⟨l,u,q,H,live,prior,_⟩ := ih (by omega)
      obtain ⟨r,rs,small,seg⟩ := growth g thin sh sep top d w mj size live prior
      refine ⟨l++r,List.append_subset.mpr ⟨u,rs⟩,?_,seg⟩
      rw [List.length_append,Nat.mul_succ]
      omega
  obtain ⟨l,ls,b,H,_,act,end'⟩ := chain J (Nat.le_refl _)
  obtain ⟨T,ts,full,yes⟩ := end' rfl
  exact ⟨l,ls,b,T,ts,full,fun e he i ie=>act _ (yes e he i ie)⟩

/-- A positive fraction of the actual marked lines is constructed from logarithmically many
    actual labels. Stages count simultaneous rounds of two-line intersection, not labels. -/
theorem logarithmic (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) {D : Nat} (pos : 0<D)
    (large : 256*D≤s.length) (many : s.length*s.length≤D*t.length) :
    ∃J:Nat, 1≤J ∧ s.length<256*D*2^J ∧ 256*D*2^J≤2*s.length ∧
      ∃l⊆s, l.length≤1+stock (256*D)*J ∧ ∃T:List (Quad V), T.Sublist t ∧
        5*2^J*2^J≤T.length ∧ ∀e∈T,∀i, attends e i → Built t l J i := by
  obtain ⟨J,U,z,jp,size,max',top,d,hz⟩ :=
    get_schedule g.nd (slot s x y Z) (s:=s)
      (fun _ h _ a=>incident_mem g h a) (slot_bound s x y Z) pos large many
  exact ⟨J,jp,size,max',schedule g thin sh sep top d (by omega) hz jp size⟩

end
end Aperture101.Radar
