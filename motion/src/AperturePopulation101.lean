import ApertureWindow101
/- One fixed family of centers survives in all crossing radii at once. -/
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


theorem population {p : V→Quad V→Nat}
    (nd : t.Nodup) (top : U J=t) (d : Descending p G J U)
    (incl : ∀e∈t, ∀i, attends e i → i∈s) (width : ∀ i e, p i e < G*2^J) :
    t.length ≤ (U 0).length+s.length*(64*2^J) := by
  have lost : (part t fun e=>e∉U 0).length ≤
      mass t (fun e=>mass s (fun i=>tick (charged p G U J i 0 e))) := by
    rw [←Harvest.mtick]
    apply mass_mono
    intro e he
    rw [Harvest.mtick]
    unfold tick; split
    · rename_i miss
      obtain ⟨i,j,m,r⟩ := first_cut (e:=e) d (by rwa [top]) miss
      exact List.length_pos_of_mem (mem.mpr ⟨incl _ he _ r.2.1,
        Nat.div_eq_of_lt (width i e),j,m,r⟩ : i∈part s (fun i=>charged p G U J i 0 e))
    · omega
  rw [Harvest.flip] at lost
  have cost : (mass s fun i=>mass t fun e=>tick (charged p G U J i 0 e)) ≤
      mass s (fun _=>64*2^J) := by
    apply mass_mono
    intro i _
    rw [Harvest.mtick]
    exact charges t nd d i 0
  rw [mass_const] at cost
  rw [←balance t (fun e=>e∈U 0)]
  exact Nat.add_le_add ((cell nd).length_le_of_subset fun _ e=>(mem.mp e).2)
    (Nat.le_trans lost cost)

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem populated (g : FrameGraph s t (point x y))
    (Z : Quad V→K×K) (pos : 0<B) (large : 256*B≤s.length)
    (many : s.length*s.length≤B*t.length) :
    ∃(J:Nat) (U:Nat→List (Quad V)), U J=t ∧ Descending (slot s x y Z) (256*B) J U ∧
      s.length<256*B*2^J ∧ s.length*s.length≤2*B*(U 0).length := by
  obtain ⟨J,_,a,b⟩ := ceiling (by omega : 0<256*B) large
  obtain ⟨U,top,d⟩ := dyad t (slot s x y Z) (256*B) J
  have cost := population g.nd top d
    (fun _ h _ i=>incident_mem g h i)
    (fun i e=>Nat.lt_of_le_of_lt (slot_bound s x y Z i e) a)
  refine ⟨J,U,top,d,a,?_⟩
  have cut : 2*B*(64*2^J)≤s.length := by
    rw [Nat.mul_assoc] at b
    rw [show 2*B*(64*2^J)=128*(B*2^J) by grind]
    omega
  have upper := Nat.mul_le_mul_left s.length cut
  have lower := Nat.mul_le_mul_left (2*B) cost
  rw [Nat.mul_add,show 2*B*(s.length*(64*2^J))=s.length*(2*B*(64*2^J)) by grind,
    Nat.mul_assoc 2 B t.length] at lower
  omega

def origin (D : Nat) := 256*(2*D)

structure Board (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (A D J : Nat) (U : Nat→List (Quad V)) : Prop where
  arena : Arena s t x y Z A (8*D)
  thin : ThinLines s (point x y)
  pos : 0<D
  inside : (U J).Sublist t
  centers : ∀e∈U J, good s t x y Z (8*D) e
  track : Descending (slot s x y Z) (origin D) J U
  width : s.length<origin D*2^J
  dense : s.length*s.length≤4*D*(U 0).length

theorem prepare (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Shines t x y Z) (sep : Gap dots t x) (cover : ∀i∈s,Box (A:K) (x i))
    (hd : 0<D) (ha : 0<A) (large : origin D≤s.length)
    (dense : s.length*s.length≤D*t.length) :
    ∃J U, Board s t x y Z A D J U := by
  obtain ⟨P,p,rate⟩ := Burst.restrict hd ha (by decide : 0<1)
    g sh sep cover dense [] (L:=0) (by simp)
  have fr := g.restrict (List.Sublist.refl s) p.1 (fun _ h=>g.g.vertices _ (p.1.subset h))
  obtain ⟨J,U,eq,d,w,v⟩ := populated fr Z (by omega : 0<2*D) large rate
  subst P
  rw [show 2*(2*D)=4*D by omega] at v
  exact ⟨J,U,⟨g,sh,sep,cover,ha,by omega⟩,thin,hd,p.1,p.2.1,d,w,v⟩

end
end Aperture101.Horizon
