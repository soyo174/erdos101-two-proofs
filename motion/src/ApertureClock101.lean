import ApertureUtensil101
/- Finite reversible rank clocks on arbitrary star families. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [LT K]
    {W : List I} {i : V} {j : I→V} {e f : I} {x : I→K} {k n : Nat}

def star (W : List I) (j : I→V) (i : V) := part W (fun e=>j e=i)

def index (W : List I) (j : I→V) (x : I→K) (e : I) :=
  (part (star W j (j e)) (fun f=>x f<x e)).length

def depth (W : List I) (j : I→V) (e : I) := (star W j (j e)).length

structure Clear (W : List I) (j : I→V) (x : I→K) : Prop where
  uniq : W.Nodup
  sep : ∀e∈W,∀f∈W,j e=j f→x e=x f→e=f

theorem cover {J:Type} {u v:List J} (h:u⊆v) (e:v.length≤u.length)
    (nd:u.Nodup) : v⊆u := by
  intro i hi
  apply Classical.byContradiction
  intro miss
  have a := List.nodup_cons.mpr ⟨miss,nd⟩
  have b : i::u⊆v := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hi
    exact h ht
  have l := a.length_le_of_subset b
  rw [List.length_cons] at l;omega

theorem member : e∈star W j i ↔ e∈W ∧ j e=i := mem

theorem on_star (h : e∈W) (j:I→V) : e∈star W j (j e) := member.mpr ⟨h,rfl⟩

theorem strict {p:I→Prop} {l:List I} (h : l.Nodup) (m : e∈l) (a : ¬p e) :
    (part l p).length<l.length := by
  apply Nat.lt_of_not_ge
  intro d
  exact a (mem.mp (cover (Net.sub _ _) d (cell h) m)).2

variable [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]

omit [Std.IsLinearOrder K] in
theorem Clear.under (h : Clear W j x) (m : e∈W) : index W j x e<depth W j e := by
  exact strict (cell h.uniq) (on_star m j) (fun v=>Std.lt_irrefl v)

theorem Clear.rise (h : Clear W j x) (m : e∈W) (p : j e=j f) (v : x e<x f) :
    index W j x e<index W j x f := by
  let T := star W j (j f)
  let a := part T (fun i=>x i<x e)
  let b := part T (fun i=>x i<x f)
  have n : T.Nodup := cell h.uniq
  have sub : a⊆b := by
    intro i hi
    obtain ⟨r,s⟩ := mem.mp hi
    exact mem.mpr ⟨r,by grind⟩
  have q : e∈b := mem.mpr ⟨member.mpr ⟨m,p⟩,v⟩
  have lt : a.length < b.length := by
    apply Nat.lt_of_not_ge
    intro d
    have z : e∈a := cover sub d (cell n) q
    have := (mem.mp z).2
    grind
  unfold index;rw [p];exact lt

theorem Clear.recover (h : Clear W j x) (m : e∈W) (n : f∈W) (p : j e=j f)
    (q : index W j x e=index W j x f) : e=f := by
  have := h.rise m p
  have := h.rise n p.symm
  exact h.sep e m f n p (by grind)

theorem Clear.dial (h : Clear W j x) (i:V) :
    ((star W j i).map (index W j x)).Perm (List.range (star W j i).length) := by
  have n : (star W j i).Nodup := cell h.uniq
  have d : ((star W j i).map (index W j x)).Nodup := by
    apply injective_map101 n
    intro e m f g q
    obtain ⟨m,t⟩ := member.mp m
    obtain ⟨g,v⟩ := member.mp g
    exact h.recover m g (t.trans v.symm) q
  have b : (star W j i).map (index W j x)⊆List.range (star W j i).length := by
    intro u hu
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hu
    obtain ⟨p,z⟩ := member.mp m
    exact List.mem_range.mpr (by rw [←z];exact h.under p)
  exact (List.perm_ext_iff_of_nodup d List.nodup_range).mpr
    (fun _=>⟨fun v=>b v,fun v=> cover b (by simp) d v⟩)


theorem Clear.tick (h : Clear W j x) (m : e∈W) (k:Nat) :
    ∃f∈W,j f=j e ∧ index W j x f=(index W j x e+k)%depth W j e := by
  have p := Nat.lt_of_le_of_lt (Nat.zero_le _) (h.under m)
  have q : (index W j x e+k)%depth W j e∈List.range (star W j (j e)).length :=
    List.mem_range.mpr (Nat.mod_lt _ p)
  obtain ⟨f,r,u⟩ := List.mem_map.mp ((h.dial (j e)).mem_iff.mpr q)
  exact ⟨f,(member.mp r).1,(member.mp r).2,u⟩

theorem mod_cancel {a b n:Nat} (k:Nat) (ha:a<n) (hb:b<n)
    (eq:(a+k)%n=(b+k)%n) : a=b := by
  induction k with
  | zero => simpa only [Nat.add_zero,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using eq
  | succ k ih =>
    apply ih
    rw [←Nat.add_assoc,←Nat.add_assoc,←Nat.mod_add_mod,←Nat.mod_add_mod (b+k)] at eq
    have pd : 0<n := by omega
    have m (x:Nat) : (x%n+1)%n=if x%n+1=n then 0 else x%n+1 := by
      have := Nat.mod_lt x pd
      split
      · rename_i h
        rw [h,Nat.mod_self]
      exact Nat.mod_eq_of_lt (by omega)
    rw [m,m] at eq
    split at eq <;> split at eq <;> omega

end
end Aperture101.Meridian
