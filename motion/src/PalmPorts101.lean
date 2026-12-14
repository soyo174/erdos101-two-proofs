import PalmSweep101
import AbelPack101
namespace Array101.OrderCut
open Classical Aperture101 Array101.Hol
noncomputable section
set_option maxHeartbeats 1200000
variable {V E H : Type} {t : List E} {a b : E → V} {r : Row V E} {z : E → H}

def Hit (r : Row V E) (e : E) (i : V) :=
  r.A e=i ∨ r.B e=i ∨ r.C e=i ∨ r.D e=i

def bank (t : List E) (a : E → V) := Abel.tidy (t.map a)
def sees (r : Row V E) (t : List E) (z : E → H) (p : H) (i : V) :=
  ∃e∈t, z e=p ∧ Hit r e i

def block (t : List E) (z : E → H) (p : H) := select t (fun e => z e=p)

theorem picked {e : E} {p : E → Prop} : e∈select t p ↔ e∈t ∧ p e := by simp [select]

theorem sub {u : H} : (block t z u).Sublist t := List.filter_sublist
theorem bank_in {i : V} : i∈bank t a ↔ ∃e∈t, a e=i := by simp [bank]
theorem owns {e : E} (h : e∈t) (a : E → V) : a e∈bank t a := bank_in.mpr ⟨e,h,rfl⟩
theorem nodup (t : List E) (a : E → V) : (bank t a).Nodup := Abel.clean ..

def Covers (t : List E) (r : Row V E) (a : E → V) :=
  ∀e∈t, ∀i∈bank t a, Hit r e i ↔ a e=i

theorem supported (c : Covers t r a) (z : E → H) (p : H) :
    count (bank t a) (sees r t z p) = (bank (block t z p) a).length := by
  have u {i : V} : i∈select (bank t a) (sees r t z p) ↔ i∈bank (block t z p) a := by
    constructor
    · intro q
      obtain ⟨hi,e,he,hp,w⟩ := select_in q
      exact bank_in.mpr ⟨e,picked.mpr ⟨he,hp⟩,(c _ he _ hi).mp w⟩
    intro q
    obtain ⟨e,he,rfl⟩ := bank_in.mp q
    obtain ⟨ht,eq⟩ := select_in he
    exact picked.mpr ⟨owns ht _,e,ht,eq,(c e ht _ (owns ht _)).mpr rfl⟩
  exact Nat.le_antisymm ((show (select (bank t a) (sees r t z p)).Nodup from
    List.filter_sublist.nodup (nodup t a)).length_le_of_subset
    (l₂:=bank (block t z p) a) fun _ h => u.mp h)
    ((nodup _ _).length_le_of_subset (l₂:=select (bank t a) (sees r t z p)) fun _ h => u.mpr h)

def Clear (t : List E) (a b : E → V) :=
  ∀e∈t, ∀f∈t, a e=a f → b e=b f → e=f

theorem capacity (d : t.Nodup) (h : Clear t a b) :
    t.length ≤ (bank t a).length * (bank t b).length := by
  rw [← Abel.box_length]
  exact Abel.charge (f:=fun e => (a e,b e)) d
    (fun e he => Abel.mem_box.mpr ⟨owns he _,owns he _⟩)
    (fun _ he _ hf eq => h _ he _ hf (congrArg Prod.fst eq) (congrArg Prod.snd eq))

theorem opposite (l : List V) (G : V → Prop) :
    count l (fun i => ¬G i) = l.length - count l G := by
  have q : count l (fun i => ¬G i)+count l G=l.length := by
    rw [count_total,count_total,← total_plus]
    refine Eq.trans (eq_total (G:=fun _ => 1) ?_) (by rw [total_flat,Nat.mul_one])
    intro i _
    unfold yes
    grind
  omega

theorem omitted (d : t.Nodup) (h : Clear t a b) (G : V → Prop) :
    count t (fun e => ¬G (a e) ∧ ¬G (b e)) ≤
    ((bank t a).length-count (bank t a) G)*((bank t b).length-count (bank t b) G) := by
  rw [← opposite, ← opposite]
  let u := select t (fun e => ¬G (a e) ∧ ¬G (b e))
  let L := select (bank t a) (fun i => ¬G i)
  let R := select (bank t b) (fun i => ¬G i)
  change u.length≤L.length*R.length
  rw [← Abel.box_length]
  have ok : u.Nodup := List.filter_sublist.nodup d
  refine Abel.charge (f:=fun e => (a e,b e)) ok ?_ ?_
  · intro i hi
    obtain ⟨u₀,u₁,u₂⟩ := select_in hi
    exact Abel.mem_box.mpr ⟨picked.mpr ⟨owns u₀ _,u₁⟩,picked.mpr ⟨owns u₀ _,u₂⟩⟩
  intro i hi j hj e
  exact h i (select_in hi).1 j (select_in hj).1 (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem beyond (d : t.Nodup) (h : Clear t r.A r.C) (g : Clear t r.B r.D)
    {s : List H} (sz : ∀e∈t, z e∈s)
    (u : Four (Simple s (sees r t z)) (bank t r.A) (bank t r.B) (bank t r.C) (bank t r.D))
    {p : H} (hp : p∈s) :
    t.length - (block t z p).length ≤
      ledger ((bank t r.A).length-count (bank t r.A) (sees r t z p))
        ((bank t r.B).length-count (bank t r.B) (sees r t z p))
        ((bank t r.C).length-count (bank t r.C) (sees r t z p))
        ((bank t r.D).length-count (bank t r.D) (sees r t z p)) := by
  let G := sees r t z p
  have v : count t (fun e => ¬z e=p) ≤
      count t (fun e => ¬G (r.A e) ∧ ¬G (r.C e)) +
      count t (fun e => ¬G (r.B e) ∧ ¬G (r.D e)) := by
    rw [count_total,count_total,count_total,← total_plus]
    refine total_mono _ fun e he => ?_
    have impossible {a b : E → V}
        (s₁ : Simple s (sees r t z) (bank t a) (bank t b))
        (s₂ : Hit r e (a e)) (s₃ : Hit r e (b e)) :
        G (a e) → G (b e) → z e=p :=
      fun i j => s₁ _ (owns he a) _ (owns he b) _ (sz e he) p hp
        ⟨e,he,rfl,s₂⟩ ⟨e,he,rfl,s₃⟩ i j
    have α : Hit r e (r.A e) := Or.inl rfl
    have β : Hit r e (r.B e) := Or.inr (Or.inl rfl)
    have γ : Hit r e (r.C e) := Or.inr (Or.inr (Or.inl rfl))
    have δ : Hit r e (r.D e) := Or.inr (Or.inr (Or.inr rfl))
    have e₁ := impossible u.ab α β
    have e₂ := impossible u.ad α δ
    have e₃ := impossible u.bc β γ
    have e₄ := impossible u.cd γ δ
    unfold yes
    grind
  rw [opposite] at v
  have z₁ := Nat.le_trans v (Nat.add_le_add (omitted d h G) (omitted d g G))
  change t.length-count t (fun e => z e=p) ≤ _
  unfold G at z₁
  unfold ledger
  omega

end
end Array101.OrderCut
#print axioms Array101.OrderCut.beyond
