import ApertureEcho101
/- Joint test for simultaneous returns and the initial segment of any countable table. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

def lookup (r:Sheet V K B D) (L:List K) (δ:K) (e:Quad V) :=
  ∃c∈L, Box δ (tau r e-c)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lookup_bound (r:Sheet V K B D) (L:List K) (Q:Nat) (δ:K)
    (h:∀x:K,Q * count r.W (fun e=> Box δ (tau r e-x)) ≤ r.W.length) :
    Q * count r.W (lookup r L δ) ≤ L.length*r.W.length := by
  induction L with
  | nil =>
    have v : part r.W (lookup r [] δ)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨_,_,no,_⟩ := mem.mp hi
      simp at no
    change Q*(part r.W (lookup r [] δ)).length≤_
    rw [v,List.length_nil,Nat.mul_zero]; exact Nat.zero_le _
  | cons x l ih =>
    have t := Radar.count_union (p:=lookup r (x::l) δ)
      (q:=fun e=>Box δ (tau r e-x)) (w:=lookup r l δ) r.W (by
        rintro e _ ⟨c,w,b⟩
        rcases List.mem_cons.mp w with rfl|d
        · exact .inl b
        exact .inr ⟨_,d,b⟩)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Nat.le_trans (Nat.mul_le_mul_left _ t) ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (h x) ih

def test (r:Sheet V K B D) (L:List K) (δ ε:K) (k Q:Nat) (e:Quad V) :=
  lookup r L δ e ∨ returns r.W r.Z r.x ε k Q e

structure Rule (K:Type) where
  δ:K
  ε:K
  k:Nat

def testAt (p:Nat) (R:Nat→Sheet V K B D) (g:Nat→K) (s:Nat→Rule K)
    (n j:Nat) :=
  test (R n) ((List.range (j+1)).map g) (s j).δ (s j).ε (s j).k (quota p j)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tested (r:Sheet V K B D) (g:Nat→K) (s:Rule K) (j Q:Nat)
    (h:∀x:K,(2*Q*(j+1)) * count r.W (fun e=> Box s.δ (tau r e-x)) ≤ r.W.length)
    (b:2*Q*count r.W (returns r.W r.Z r.x s.ε s.k Q) ≤ r.W.length) :
    Q*(part r.W (test r ((List.range (j+1)).map g) s.δ s.ε s.k Q)).length ≤ r.W.length := by
  let L := (List.range (j+1)).map g
  have t := Radar.count_union (p:=test r L s.δ s.ε s.k Q)
    (q:=lookup r L s.δ) (w:=returns r.W r.Z r.x s.ε s.k Q) r.W (fun _ _ d=>d)
  have v := lookup_bound r L _ _ h
  rw [show L.length=j+1 by simp [L],Nat.mul_comm (2*Q),Nat.mul_assoc] at v
  have z := Nat.le_of_mul_le_mul_left v (Nat.succ_pos j)
  have w := Nat.mul_le_mul_left (2*Q) t
  rw [Nat.mul_add] at w
  have b2 := Nat.le_trans w (Nat.add_le_add z b)
  rw [Nat.mul_assoc] at b2
  unfold L at b2
  omega

theorem book_tests (c:Cages V K) (bar:Barrier V K) (cp:Supremum K) (g:Nat→K)
    (l:Ready R) (hp:0<p) (hd:0<D) (hb:0<B) :
    ∃s:Nat→Rule K, (∀j,0<(s j).δ ∧ 0<(s j).ε ∧ j≤(s j).k) ∧
    ∀j,Tail (fun n=>quota p j*(part (R n).W (testAt p R g s n j)).length≤(R n).W.length) := by
  have posB : (0:K)<(B:K) := by
    cases B
    · omega
    rw [Semiring.natCast_succ];grind
  have prep (j:Nat) :
      ∃s:Rule K, (0<s.δ ∧ 0<s.ε ∧ j≤s.k) ∧
        Tail (fun n=>quota p j*(part (R n).W
        (test (R n) ((List.range (j+1)).map g) s.δ s.ε s.k (quota p j))).length ≤
        (R n).W.length) := by
    have d : 0<4*D := Nat.mul_pos (by decide) hd
    have q : 0<quota p j := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      hp) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    obtain ⟨a,_,u⟩ := c.recurrent bar cp _ _ d q
    obtain ⟨ε,ep,t⟩ := u _ posB
    obtain ⟨b,_,v⟩ := c.diffuse bar cp _ _ d
      (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) q) (Nat.succ_pos j))
    obtain ⟨δ,dp,x⟩ := v _ posB
    refine ⟨⟨δ,ε,a+j⟩,⟨dp,ep,by simp⟩,a+b,?_⟩
    intro n h
    have m := l n
    have f := (R n).all
    have gr := f.arena.graph
    have sub := gr.restrict (List.Sublist.refl _) f.sub
      (fun _ i=>gr.g.vertices _ (f.sub.subset i))
    have sh : Shines (R n).W (R n).x (R n).y (R n).Z :=
      fun _ i=>f.arena.shines _ (f.sub.subset i)
    have gp : Gap dots (R n).W (R n).x :=
      fun _ i _ v=>f.arena.gap _ (f.sub.subset i) _ (f.sub.subset v)
    exact tested _ _ ⟨δ,ε,a+j⟩ _ _
      (x (by omega) f.dense sub f.thin sh gp f.arena.box)
      (t (by simp) (by omega) f.dense sub f.thin sh gp f.arena.box)
  obtain ⟨s,u⟩ := Classical.axiomOfChoice prep
  exact ⟨s,fun j=>(u j).1,fun j=>(u j).2⟩

end
end Aperture101.Meridian
