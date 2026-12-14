import ApertureSlots101
/- The cost of all descending dyadic threshold cuts on one star is at most
   the tariff of the top interval, not one tariff per scale. -/
namespace Aperture101.Radar
open Classical CapVal101 CapAD101
open Net hiding Quad
noncomputable section
set_option maxHeartbeats 950000
variable {V : Type} {p : V → Quad V → Nat} {U : Nat → List (Quad V)}
  {t : List (Quad V)} {e : Quad V} {s : List V} {i : V} {h k j J G b : Nat}

def boxID (p : V → Quad V → Nat) (G j : Nat) (i : V) (e : Quad V) :=
  p i e / (G*2^j)

def pocket (p : V → Quad V → Nat) (G j : Nat) (i : V) (b : Nat) (t : List (Quad V)) :=
  part t (fun e => attends e i ∧ boxID p G j i e = b)

def enters (p : V → Quad V → Nat) (G j : Nat) (t : List (Quad V)) (e : Quad V) :=
  ∀ i, attends e i → 64*2^j ≤ (pocket p G j i (boxID p G j i e) t).length

def Descending (p : V → Quad V → Nat) (G J : Nat) (U : Nat → List (Quad V)) :=
  ∀ j, j<J → U j = part (U (j+1)) (enters p G (j+1) (U (j+1)))

theorem dyad (t : List (Quad V)) (p : V → Quad V → Nat) (G J : Nat) :
    ∃ U, U J = t ∧ Descending p G J U := by
  induction J generalizing t with
  | zero => exact ⟨fun _ => t,rfl,fun j h => by omega⟩
  | succ J ih =>
    obtain ⟨T,eq,d⟩ := ih (part t (enters p G (J+1) t))
    refine ⟨fun i => if i ≤ J then T i else t,by simp [show ¬J+1≤J by omega],?_⟩
    intro j hj
    by_cases q : j=J
    · subst j;simpa [show ¬J+1≤J by omega] using eq
    · simpa only [if_pos (show j≤J by omega),if_pos (show j+1≤J by omega)] using d j (by omega)

theorem Descending.lower (d : Descending p G J U) (h : k≤J) : Descending p G k U :=
  fun j hj => d j (by omega)

theorem Descending.subs (d : Descending p G J U) (a : j≤k) (b : k≤J) : U j ⊆ U k := by
  induction k with
  | zero => rw [show j=0 by omega];exact List.Subset.refl _
  | succ k ih =>
    by_cases m : j=k+1
    · subst j;exact List.Subset.refl _
    have g : U k⊆U (k+1) := by rw [d k (by omega)];exact sub _ _
    exact List.Subset.trans (ih (by omega) (by omega)) g

def fired (p : V → Quad V → Nat) (G : Nat) (U : Nat → List (Quad V))
    (j : Nat) (i : V) (e : Quad V) :=
  e∈U (j+1) ∧ attends e i ∧
    (pocket p G (j+1) i (boxID p G (j+1) i e) (U (j+1))).length < 64*2^(j+1)

def charged (p : V → Quad V → Nat) (G : Nat) (U : Nat → List (Quad V))
    (J : Nat) (i : V) (b : Nat) (e : Quad V) :=
  boxID p G J i e=b ∧ ∃j, j<J ∧ fired p G U j i e

theorem first_cut (d : Descending p G J U) (top : e∈U J) (lost : e∉U 0) :
    ∃ i, ∃j, j<J ∧ fired p G U j i e := by
  induction J with
  | zero => exact (lost top).elim
  | succ J ih =>
    by_cases a : e∈U J
    · obtain ⟨i,j,h,f⟩ := ih (d.lower (by omega)) a
      exact ⟨i,j,by omega,f⟩
    have h : ¬enters p G (J+1) (U (J+1)) e := fun r =>
      a (by rw [d J (by omega)];exact mem.mpr ⟨top,r⟩)
    unfold enters at h
    apply Classical.byContradiction
    intro miss
    apply h
    intro i m
    exact Nat.le_of_not_gt fun l=>miss ⟨i,J,by omega,top,m,l⟩

theorem charges (t : List (Quad V)) (n : t.Nodup) (d : Descending p G J U)
    (i : V) (b : Nat) :
    (part t (charged p G U J i b)).length ≤ 64*2^J := by
  induction J generalizing b with
  | zero =>
    have z : part t (charged p G U 0 i b) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨j,h,_⟩ := (mem.mp he).2.2
      omega
    rw [z];simp
  | succ J ih =>
    by_cases l : (pocket p G (J+1) i b (U (J+1))).length < 64*2^(J+1)
    · refine Nat.le_trans ((cell n).length_le_of_subset ?_) (Nat.le_of_lt l)
      intro e he
      obtain ⟨box,j,h,hj,att,_⟩ := (mem.mp he).2
      exact mem.mpr ⟨d.subs (by omega) (Nat.le_refl _) hj,att,box⟩
    have cut : ∀e∈t,charged p G U (J+1) i b e →
        charged p G U J i (2*b) e ∨ charged p G U J i (2*b+1) e := by
      rintro e _ ⟨box,j,h,f⟩
      have ne : j≠J := by
        rintro rfl
        exact l (by rw [←box];exact f.2.2)
      have split : boxID p G J i e / 2 = b := by
        unfold boxID at *
        rw [Nat.div_div_eq_div_mul,Nat.mul_assoc,←Nat.pow_succ]
        exact box
      by_cases h0 : boxID p G J i e = 2*b
      · exact .inl ⟨h0,j,by omega,f⟩
      · exact .inr ⟨by omega,j,by omega,f⟩
    have l0 := ih (d.lower (by omega)) (2*b)
    have l1 := ih (d.lower (by omega)) (2*b+1)
    refine Nat.le_trans (count_union t cut) ?_
    rw [Nat.pow_succ]
    omega


theorem survives (nd : t.Nodup) (top : U J=t) (d : Descending p G J U)
    (incl : ∀e∈t, ∀i, attends e i → i∈s) (width : ∀ i e, p i e < G*2^J)
    (massive : s.length*(64*2^J)<t.length) : ∃ e,e∈U 0 := by
  apply Classical.byContradiction
  intro dead
  have all : mass t (fun _=>1) ≤ mass t (fun e=>mass s (fun i=>tick (charged p G U J i 0 e))) := by
    apply mass_mono
    intro e he
    obtain ⟨i,j,m,r⟩ := first_cut (e:=e) d (by rwa [top]) (fun v=>dead ⟨e,v⟩)
    rw [Harvest.mtick]
    exact List.length_pos_of_mem (mem.mpr ⟨incl _ he _ r.2.1,Nat.div_eq_of_lt (width i e),j,m,r⟩ :
      i∈part s (fun i=>charged p G U J i 0 e))
  rw [mass_const,Nat.mul_one,Harvest.flip] at all
  have cost : (mass s fun i=>mass t fun e=>tick (charged p G U J i 0 e)) ≤
      mass s (fun _=>64*2^J) := by
    apply mass_mono
    intro i _
    rw [Harvest.mtick]
    exact charges t nd d i 0
  rw [mass_const] at cost
  exact Nat.not_lt_of_ge (Nat.le_trans all cost) massive

theorem ceiling {n G : Nat} (pos : 0<G) (large : G≤n) :
    ∃J : Nat, 1≤J ∧ n<G*2^J ∧ G*2^J≤2*n := by
  have finder (m : Nat) (h : n<G*2^m) : ∃J, 1≤J ∧ n<G*2^J ∧ G*2^J≤2*n := by
    induction m with
    | zero => simp at h;omega
    | succ m ih =>
      by_cases b : n<G*2^m
      · exact ih b
      · refine ⟨m+1,by omega,h,?_⟩
        rw [Nat.pow_succ,←Nat.mul_assoc];omega
  exact finder n (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ pos))

theorem get_schedule {D : Nat} (nd : t.Nodup) (p : V→Quad V→Nat)
    (incl : ∀e∈t, ∀i, attends e i → i∈s) (bnd : ∀i e, p i e≤s.length)
    (pos : 0<D) (large : 256*D≤s.length) (many : s.length*s.length≤D*t.length) :
    ∃ (J:Nat) (U:Nat→List (Quad V)) (z:Quad V), 1≤J ∧
      s.length<256*D*2^J ∧ 256*D*2^J≤2*s.length ∧ U J=t ∧
      Descending p (256*D) J U ∧ z∈U 0 := by
  obtain ⟨J,q,a,b⟩ := ceiling (by omega) large
  obtain ⟨U,top,d⟩ := dyad t p (256*D) J
  have massive : s.length*(64*2^J)<t.length := by
    have n : D*(64*2^J)<s.length := by
      rw [Nat.mul_assoc] at b
      rw [←Nat.mul_assoc, Nat.mul_comm D, Nat.mul_assoc]
      omega
    have u := Nat.mul_lt_mul_of_pos_left n (show 0<s.length by omega)
    rw [←Nat.mul_assoc,Nat.mul_comm s.length D,Nat.mul_assoc] at u
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le u many)
  obtain ⟨z,hz⟩ := survives nd top d incl (fun i e=>Nat.lt_of_le_of_lt (bnd i e) a) massive
  exact ⟨J,U,z,q,a,b,top,d,hz⟩

end
end Aperture101.Radar
