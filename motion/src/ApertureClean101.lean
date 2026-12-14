import ApertureGrowth101
/- Constantly many parallel rounds leave arbitrarily few uncovered marks. -/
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

theorem Ready.monotone (h : Ready P W i) (sub : P⊆t) : Ready t W i := by
  obtain ⟨e,a,f,b,u,h⟩ := h
  have k : pencil P i⊆pencil t i := fun _ p =>
    Net.mem.mpr ⟨sub (Net.mem.mp p).1,(Net.mem.mp p).2⟩
  exact ⟨e,k a,f,k b,u,h⟩

theorem Built.monotone (h : Built P W m i) (sub : P⊆t) : Built t W m i := by
  induction h with
  | seed u => exact .seed u
  | step h _ ih => exact .step (h.monotone sub) ih

theorem clean_step (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x)
    {D : Nat} (pos : 0<D) (jp : 1≤J) (size : s.length<256*D*2^J) (hi : 256*D*2^J≤2*s.length)
    (inside : P.Sublist t) (many : s.length*s.length≤D*P.length) :
    ∃l⊆s,l.length ≤ 1+stock (256*D)*J ∧ ∃Q:List (Quad V), Q.Sublist P ∧
      Q.length+2^J*2^J≤P.length ∧ ∀e∈P,e∉Q → ∀i, attends e i → Built t l J i := by
  have gp := g.restrict (List.Sublist.refl _) inside (fun _ h=>g.g.vertices _ (inside.subset h))
  let U0 := slot s x y Z
  obtain ⟨U,top,d⟩ := dyad P U0 (256*D) J
  have massive : s.length*(64*2^J)<P.length := by
    have b := hi
    have n : D*(64*2^J)<s.length := by
      rw [Nat.mul_assoc] at b
      rw [←Nat.mul_assoc, Nat.mul_comm D, Nat.mul_assoc]
      have v := Nat.mul_pos pos (Nat.pow_pos (a:=2) (n:=J) (by decide))
      omega
    have u := Nat.mul_lt_mul_of_pos_left n (show 0<s.length by omega)
    rw [←Nat.mul_assoc,Nat.mul_comm s.length D,Nat.mul_assoc] at u
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le u many)
  obtain ⟨z,hz⟩ := survives gp.nd top d (s:=s) (fun _ h _ a=>incident_mem gp h a)
    (fun i e=>Nat.lt_of_le_of_lt (slot_bound s x y Z i e) size) massive
  obtain ⟨l,h,u,T,ts,full,all⟩ := schedule gp thin (Z:=Z)
    (fun _ v=>sh _ (inside.subset v)) (fun _ v _ w=>sep _ (inside.subset v) _ (inside.subset w))
    top d (by omega) hz jp size
  refine ⟨l,h,u,Net.part P (fun e=>e∉T),List.filter_sublist,?_,?_⟩
  · have b : T.length≤(Net.part P (fun e=>e∈T)).length :=
      (gp.nd.sublist ts).length_le_of_subset fun _ h=>Net.mem.mpr ⟨ts.subset h,h⟩
    have a := Net.balance P (fun e=>e∈T)
    rw [Nat.mul_assoc] at full
    omega
  · intro e he out i hi
    have v : e∈T := Classical.byContradiction fun n=>out (Net.mem.mpr ⟨he,n⟩)
    exact (all _ v _ hi).monotone inside.subset

theorem cleaned (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x)
    {D : Nat} (pos : 0<D) (jp : 1≤J) (size : s.length<256*D*2^J) (hi : 256*D*2^J≤2*s.length)
    (h : Nat) (inside : P.Sublist t) (small : P.length≤h*(2^J*2^J)) :
    ∃l⊆s,l.length ≤ h*(1+stock (256*D)*J) ∧ ∃Q:List (Quad V), Q.Sublist P ∧
      D*Q.length≤s.length*s.length ∧ ∀e∈P,e∉Q → ∀i, attends e i → Built t l J i := by
  induction h generalizing P with
  | zero =>
    rw [Nat.zero_mul] at small
    exact ⟨[],by simp,by simp,P,List.Sublist.refl _,by rw [show P.length=0 by omega];simp,
      fun _ a b=> (b a).elim⟩
  | succ h ih =>
    by_cases many : s.length*s.length≤D*P.length
    case neg =>
      exact ⟨[],by simp,by simp,P,List.Sublist.refl _,by omega,fun _ a b=>(b a).elim⟩
    obtain ⟨l,a,b,T,c,q,f⟩ := clean_step g thin sh sep pos jp size hi inside many
    rw [Nat.succ_mul] at small
    obtain ⟨r,u,w,R,v,K,z⟩ := ih (c.trans inside) (by omega)
    refine ⟨l++r,List.append_subset.mpr ⟨a,u⟩,?_,R,v.trans c,K,?_⟩
    · rw [Nat.succ_mul,List.length_append];omega
    · intro e he lost i ie
      by_cases p : e∈T
      · exact (z e p lost i ie).more fun _ w=>List.mem_append.mpr (.inr w)
      · exact (f e he p i ie).more fun _ w=>List.mem_append.mpr (.inl w)

def purse (G J : Nat) := (G*G)*(1+stock G*J)

theorem residual (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x)
    {D : Nat} (pos : 0<D) (jp : 1≤J) (size : s.length<256*D*2^J) (hi : 256*D*2^J≤2*s.length) :
    ∃l⊆s,l.length ≤ purse (256*D) J ∧ ∃Q:List (Quad V), Q.Sublist t ∧
      D*Q.length≤s.length*s.length ∧ ∀e∈t,e∉Q → ∀i, attends e i → Built t l J i := by
  have c : Core t s := fun _ h _ _ a _ _ => .inl (incident_mem g h a)
  have lim := Nat.le_trans (c.packed g sh sep (List.Subset.refl _) g.nd)
    (Nat.mul_le_mul (Nat.le_of_lt size) (Nat.le_of_lt size))
  rw [Nat.mul_mul_mul_comm (256*D) (2^J)] at lim
  exact cleaned g thin sh sep pos jp size hi _ (List.Sublist.refl _) lim

end
end Aperture101.Radar
