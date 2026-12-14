import ApertureHalo101
/- Uniform-density, bounded-diameter windows at **every prescribed scale**.
   This construction uses no planar cutting theorem, randomness, or Mathlib. -/
namespace Aperture101.Burst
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

variable {A N L : Nat} {G : Type} {aa bb cc : V→G} {l : List V}

variable {B D J k g' : Nat} {U : Nat→List (Quad V)}

theorem prefix_live (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Shines t x y Z) (sep : Gap dots t x) (top : U J=t)
    (d : Radar.Descending (Radar.slot s x y Z) g' J U) (w : 4≤g') (hz : z∈U 0)
    (size : s.length<g'*2^J) (mj : m≤J) :
    ∃W:List V, Radar.Live s x y Z z g' (2^m) (U m) W := by
  induction m with
  | zero => exact ⟨_,Radar.first g thin sh sep top d w hz⟩
  | succ m ih =>
    obtain ⟨W,h⟩ := ih (by omega)
    obtain ⟨_,_,_,l,q,_⟩ := Radar.growth g thin sh sep top d w mj size h
      (l:=W) (fun _ i=>.seed i)
    exact ⟨l,q⟩

def reach (B k : Nat) := 8*(256*B)*(k+1)

theorem thick (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Shines t x y Z) (sep : Gap dots t x) (hd : 0<B)
    (large : 256*B*(k+1)≤s.length) (many : s.length*s.length≤B*t.length) :
    ∃z∈t, ∃Q⊆t, Q.Nodup ∧ 5*(k+1)*(k+1)≤Q.length ∧
      ∀e∈Q, Radar.dist s x y Z z e≤reach B k := by
  obtain ⟨J,U,z,jp,sz,_,top,d,hz⟩ :=
    Radar.get_schedule g.nd (Radar.slot s x y Z) (s:=s)
      (fun _ h _ a=>incident_mem g h a) (Radar.slot_bound s x y Z) hd
      (by rw [Nat.mul_succ] at large;omega) many
  obtain ⟨u,up,a,b⟩ := Radar.ceiling (by decide : 0<1) (show 1≤k+1 by omega)
  rw [Nat.one_mul] at a b
  obtain ⟨m,rfl⟩ : ∃m,u=m+1 := ⟨u-1,by omega⟩
  have mj : m<J := by
    apply Nat.lt_of_not_ge
    intro q
    have z := Nat.pow_le_pow_right (by decide : 0<2) q
    rw [Nat.pow_succ] at b
    have c := Nat.mul_le_mul_left (256*B) (show 2^J≤k+1 by omega)
    omega
  obtain ⟨W,live⟩ := prefix_live g thin sh sep top d (by omega) hz sz (Nat.le_of_lt mj)
  obtain ⟨Q,sub,nd,p,r⟩ := Radar.fan g thin sh sep top d (by omega) mj live
  have k2 : k+1≤2^(m+1) := Nat.le_of_lt a
  refine ⟨z,?_,Q,?_,nd,Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (by decide : 5≤8) k2) k2) p,?_⟩
  · rw [←top];exact (d.list (by omega : 0≤J)).subset hz
  · rw [←top];exact List.Subset.trans sub (d.list mj).subset
  · intro e he
    refine Nat.le_trans (r _ he).2 ?_
    have := Nat.mul_le_mul_left (4*(256*B)) b
    unfold reach;grind


def postage (A H B : Nat) := toll A H*(8*(256*B))
def tax (A H B : Nat) := 1+postage A H B+postage A H B*postage A H B

theorem localize (ar : Arena s t x y Z A H) (thin : ThinLines s (point x y))
    (pt : P.Sublist t) (gd : ∀e∈P,good s t x y Z H e) (hd : 0<B)
    (large : 256*B*(k+1)≤s.length) (many : s.length*s.length≤B*P.length) :
    ∃ (l : List V) (F : List (Quad V)), l.Sublist s ∧ F.Sublist P ∧
      FrameGraph l F (point x y) ∧ ThinLines l (point x y) ∧
      k≤l.length ∧ l.length*l.length≤tax A H B*F.length ∧ l.length≤tax A H B*(k+1) ∧
      ∀e∈F,∀f∈F, Radar.dist s x y Z e f≤2*reach B k := by
  have p := ar.graph.restrict (List.Sublist.refl s) pt
    (fun _ i=>ar.graph.g.vertices _ (pt.subset i))
  obtain ⟨z,zp,Q,qp,n,sz,d⟩ := thick p thin
    (fun _ h=>ar.shines _ (pt.subset h))
    (fun _ h _ i=>ar.gap _ (pt.subset h) _ (pt.subset i)) hd large many
  obtain ⟨l,F,ls,fp,g,b,lo,hi,q,a⟩ :=
    (ar.top (pt.subset zp) (gd _ zp)).capture ar.size thin pt qp n d sz
  have le : l.length ≤ postage A H B*(k+1) := by
    unfold reach at hi;unfold postage;rw [Nat.mul_assoc];exact hi
  refine ⟨l,F,ls,fp,g,b,by omega,?_,Nat.le_trans le
    (Nat.mul_le_mul_right _ (by unfold tax; omega)),a⟩
  have z := Nat.mul_le_mul le le
  rw [Nat.mul_mul_mul_comm] at z
  refine Nat.le_trans z (Nat.mul_le_mul (by unfold tax;omega) ?_)
  rw [Nat.mul_assoc] at q;omega

end
end Aperture101.Burst
