import ApertureClean101
/- Every label in a positive-minimum-degree core is obtained by simultaneous
   logarithmic-depth straightedge constructions on logarithmically many labels. -/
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

open Trace

theorem fill (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) {d : Nat} (deg : ∀ i∈s, 2*d≤(pencil t i).length)
    (good : (Net.part s (fun i=>i∉W)).length + 2 ≤ 2*d) :
    ∀ i∈s, Ready t W i := by
  have ok i e (he : e∈pencil t i) := ends_info (g.g.properE _ (Net.mem.mp he).1) i
  have share i e (he : e∈pencil t i) f (hf : f∈pencil t i) (j : V) :=
    two_labels (j:=j) g sh sep (Net.mem.mp he).1 (Net.mem.mp hf).1
      (Net.mem.mp he).2 (Net.mem.mp hf).2
  have data : Harvest.Grid s (pencil t) nearEnd farEnd := by
    refine ⟨g.nv,fun _ _ => Net.cell g.nd,?_,?_,?_,?_⟩
    · exact fun i _ e he => incident_mem g (Net.mem.mp he).1 (ok i e he).1
    · exact fun i _ e he => incident_mem g (Net.mem.mp he).1 (ok i e he).2.1
    · intro i _ e he f hf same
      exact share i e he f hf _ (ok i e he).1 (same.symm ▸ (ok i f hf).1) (ok i e he).2.2.1
    · intro i _ e he f hf same
      exact share i e he f hf _ (ok i e he).2.1 (same.symm ▸ (ok i f hf).2.1) (ok i e he).2.2.2.1
  have enough : ∀i∈s, 2≤(sight t W i).length := by
    refine data.spread ?_ deg good
    intro i _ e he f hf same
    exact share i e he f hf _ (ok i e he).1 (same.symm ▸ (ok i f hf).2.1) (ok i e he).2.2.1
  intro i hi
  have step (h:Quad V) (hh : h∈sight t W i) :
      ∃a∈W,∃b∈W,a≠b ∧ attends h a ∧ attends h b := by
    obtain ⟨p,q,r⟩ := Net.mem.mp hh
    obtain ⟨a,b,_,_,c⟩ := ok i h p
    exact ⟨_,q,_,r,c,a,b⟩
  obtain ⟨e,he,f,hf,ne⟩ := two_mem (enough _ hi) (Net.cell (Net.cell g.nd))
  refine ⟨e,(Net.mem.mp he).1,f,(Net.mem.mp hf).1,ne,?_⟩
  rintro h (rfl|rfl)
  · exact step _ he
  · exact step _ hf

theorem few {d : Nat} (deg : ∀i∈s,2*d≤(pencil t i).length)
    (nd : t.Nodup) (sv : s.Nodup) (done : ∀e∈t,e∉Q → ∀i,attends e i → Built t W J i)
    (dp : 2≤d) (thin : 4*Q.length≤d*d) :
    (Net.part s fun i=>i∉Net.part s (Built t W J)).length+2≤2*d := by
  let l := Net.part s (fun i=>i∉Net.part s (Built t W J))
  have eq : mass l (fun _=>2*d) ≤ mass l (fun i=>mass Q fun e=>tick (attends e i)) := by
    apply mass_mono
    intro i hi
    obtain ⟨a,b⟩ := Net.mem.mp hi
    rw [Harvest.mtick]
    refine Nat.le_trans (deg _ a) ((Net.cell nd).length_le_of_subset ?_)
    intro e he
    obtain ⟨u,v⟩ := Net.mem.mp he
    exact Net.mem.mpr ⟨Classical.byContradiction (fun h=>b (Net.mem.mpr ⟨a,done _ u h _ v⟩)),v⟩
  rw [mass_const,Harvest.flip] at eq
  have up : mass Q (fun e=>mass l fun i=>tick (attends e i)) ≤ mass Q (fun _=>4) := by
    apply mass_mono
    intro e _
    rw [Harvest.mtick]; exact ends_le e (Net.cell sv)
  rw [mass_const] at up
  have cap : l.length*(2*d) ≤ Q.length*4 := Nat.le_trans eq up
  change l.length+2≤2*d
  have lo : l.length≤d := by
    apply Nat.le_of_mul_le_mul_right (c:=d) _ (show 0<d by omega)
    rw [Nat.mul_comm l.length] at cap
    rw [Nat.mul_assoc,Nat.mul_comm d l.length,Nat.mul_comm Q.length] at cap
    omega
  omega


def units (L : Nat) := 256*(4*(L*L))

theorem rulers (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x)
    {L d n : Nat} (sn : s.length≤n) (np : 0<n) (lp : 0<L) (dp : 2≤d) (ratio : n≤L*d)
    (deg : ∀i∈s, 2*d≤(pencil t i).length) :
    ∃J:Nat, 2^J≤2*n ∧ ∃l⊆s, l.length≤units L+purse (units L) J ∧
      ∀i∈s,Built t l (J+1) i := by
  by_cases large : units L≤s.length
  case neg =>
    exact ⟨0,by simp;omega,s,List.Subset.refl _,by omega,fun _ h=>.seed h⟩
  let D := 4*(L*L)
  have p : 0<D := Nat.mul_pos (by decide) (Nat.mul_pos lp lp)
  have v : 0<units L := Nat.mul_pos (by decide) p
  obtain ⟨J,jp,size,hi⟩ := ceiling v large
  obtain ⟨l,a,r,Q,_,b,q⟩ := residual g thin sh sep p jp size hi
  have thin' : 4*Q.length≤d*d := by
    have bound := Nat.le_trans b (Nat.mul_le_mul (Nat.le_trans sn ratio) (Nat.le_trans sn ratio))
    unfold D at bound
    rw [Nat.mul_comm 4,Nat.mul_assoc, Nat.mul_mul_mul_comm L d L d] at bound
    exact Nat.le_of_mul_le_mul_left bound (Nat.mul_pos lp lp)
  have f := few deg g.nd g.nv q dp thin'
  refine ⟨J,Nat.le_trans (Nat.le_mul_of_pos_left _ v) (Nat.le_trans hi (by omega)),
    l,a,Nat.le_trans r (Nat.le_add_left _ _),?_⟩
  intro i hi
  exact .step (fill g sh sep deg f _ hi) fun _ h=>(Net.mem.mp h).2

end
end Aperture101.Radar
