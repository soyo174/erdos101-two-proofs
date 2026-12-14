import GlassCross101
namespace Array101.Glass
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}


def rotations:= [0,1,2,3]
def single (P:V→Prop) (e:Quad V):=∃k∈rotations,only k P e

theorem first (i:Role): ∃k∈rotations,spinRole k .D=i:=by
  cases i
  · exact ⟨1,by simp [rotations],rfl⟩
  · exact ⟨2,by simp [rotations],rfl⟩
  · exact ⟨3,by simp [rotations],rfl⟩
  · exact ⟨0,by simp [rotations],rfl⟩

theorem account (t:List (Quad V)) (P:V→Prop):
    count t (link P) ≤ count t (multiple P) + count t (single P):=by
  simp only [count_total,←total_plus]
  refine total_mono _ ?_
  intro e _
  have q:link P e → multiple P e ∨ single P e:=by
    intro h
    by_cases a:wide P e
    · exact .inl ⟨h,a⟩
    obtain ⟨i,_,hi,_⟩:=h
    obtain ⟨k,g,rfl⟩:=first i
    exact .inr ⟨k,g,hi,fun j n b=>a ⟨_,_,spin_ne k n,b,hi⟩⟩
  unfold yes;grind

theorem pairs (g:Raw s t x y w R) (P:V→Prop) :
    count t (single P) ≤ (count s (fun i=>¬P i))^2:=by
  let U:=Hol.select s (fun i=>¬P i)
  let E:=Hol.select t (single P)
  have cut:E.Sublist t:=List.filter_sublist
  have w (e:Quad V):∃u:V×V,e∈E→ u∈box U U∧attends e u.1∧attends e u.2∧u.1≠u.2:=by
    by_cases a:e∈E
    · obtain ⟨h,k,_,_,j⟩:=select_in a
      refine ⟨(pick k .A e,pick k .B e),fun _=>⟨mem_box.mpr
        ⟨selected.mpr ⟨designate g.gr _ _ h,j .A (by simp)⟩,
          selected.mpr ⟨designate g.gr _ _ h,j .B (by simp)⟩⟩,chosen _ _,chosen _ _,?_⟩⟩
      exact role_distinct (g.gr.g.properE _ h) (spin_ne k (by simp:Role.A≠.B))
    exact ⟨(e.a,e.b),fun b=>False.elim (a b)⟩
  let F:=fun e=>(w e).choose
  have u (e) (he:e∈E):=(w e).choose_spec he
  change E.length ≤ U.length^2
  rw [Nat.pow_two,←box_length]
  refine charge (f:=F) (g.gr.nd.sublist cut) (fun _ h=>(u _ h).1) ?_
  intro e he f hf eq
  have i:attends f (F e).1:=eq ▸ (show attends f (F f).1 from (u f hf).2.1)
  have j:attends f (F e).2:=eq ▸ (show attends f (F f).2 from (u f hf).2.2.1)
  exact Variation.two_labels g.gr g.sh g.gp (cut.subset he) (cut.subset hf) (u _ he).2.1 i
    (u _ he).2.2.1 j (u _ he).2.2.2

def toll (d B:Nat):=4*d*d*B*B

theorem height {a b i j:Nat} (hp:0<b) (m₀:2*d*B≤m) (m₁:m≤B*a)
    (c:a*b≤d*(i+j)) (u:i≤b) (z:j≤b^2) (p:0<B):
    m*m≤toll d B*j:=by
  have a₀:2*d≤a:=Nat.le_of_mul_le_mul_right (Nat.le_trans m₀
    (Nat.le_trans m₁ (Nat.le_of_eq (Nat.mul_comm ..)))) p
  have y:=Nat.mul_le_mul_right b a₀
  have v:=Nat.mul_le_mul_left d u
  have h:a*b≤2*d*j:=by grind
  have k:=Nat.mul_le_mul_left (2*d) z
  have w:a≤2*d*b:=Nat.le_of_mul_le_mul_right (show a*b≤2*d*b*b by grind) hp
  have g:=Nat.mul_le_mul_left a w
  have t:=Nat.mul_le_mul_left (2*d) h
  have q:a*a≤4*d*d*j:=by grind
  have r:=Nat.mul_le_mul_left (B*B) q
  unfold toll
  have:=Nat.mul_le_mul m₁ m₁
  grind

theorem choose_spoke (g:Kit s t x y w R C B m L)
    (bp:0<B) (m₀:2*d*B≤m) (str:Strong s t d)
    (unknown:∃p∈s,¬seen L x y p) (no:¬extra x y s L (knot L)):
    ∃k∈rotations,m*m≤4*toll d B*count t (only k (seen L x y)):=by
  let P:=seen L x y
  obtain ⟨i,h,u⟩:=unknown
  have b:0<count s (fun j=>¬P j):=List.length_pos_of_mem
    (selected.mpr ⟨h,u⟩:i∈Hol.select s (fun j=>¬P j))
  have m₁:m≤B*count s P:=g.len ▸ g.mass
  have q:=height b m₀ m₁ (Nat.le_trans (str P) (Nat.mul_le_mul_left _ (account t P)))
    (doubles g.raw no) (pairs g.raw P) bp
  have l:=plus4 t (single P) (only 0 P) (only 1 P) (only 2 P) (only 3 P) (by
    rintro e _ ⟨j,h,a⟩
    simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at h;grind)
  have w:=Nat.le_trans q (Nat.mul_le_mul_left _ l)
  apply Classical.byContradiction
  intro c
  have f (k:Nat) (h:k∈rotations):4*toll d B*count t (only k P)<m*m:=
    Nat.lt_of_not_ge (fun v=>c ⟨k,h,v⟩)
  have w₁:=f 0 (by simp [rotations])
  have w₂:=f 1 (by simp [rotations])
  have w₃:=f 2 (by simp [rotations])
  have w₄:=f 3 (by simp [rotations])
  simp only [Nat.mul_add,Nat.mul_assoc] at w₁ w₂ w₃ w₄ w
  omega

end
end Array101.Glass
