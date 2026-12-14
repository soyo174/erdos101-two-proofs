import GlassCover101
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


theorem council (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R C:K) (B k d:Nat) (hd:0<d):
    ∃N:Nat,∀m:Nat,N≤m→∃q:Nat,∃F:List (K×K)→List (K×K),
      (∀L,(F L).length≤q) ∧ Council V R C B m k d F:=by
  obtain ⟨N,t⟩:=Motion.catalogue law cg bar cp (8*R+3) (4*d) k
  refine ⟨N,?_⟩
  intro m hn
  obtain ⟨q,F,h,y⟩:=t m hn
  refine ⟨(4*q)^2,fun L=>decoded (sample4 F L (pickScale C L)),fun _=>sample_length h _ _,?_⟩
  intro s t x Y W L g r
  let a:=pickScale C L
  let E:=fun b=>fun e:Quad V=> seen L x Y (pick k .D e) ∧ flaw k F L x Y b e
  have rare (b:K) (u:b=0 ∨ b=a ∨ b=2*a ∨ b=3*a): 4*d*count t (E b)<m*m:=by
    obtain ⟨W₁,a⟩:=g.sheared _ u
    have h₁:s.length≤4*d*m:=by rw [g.len]; exact Nat.le_mul_of_pos_left _ (by omega)
    have h₂:(ray b L).length≤4*d*m:=by
      rw [ray,List.length_map]
      exact Nat.le_trans g.list (Nat.mul_le_mul_right _ (by omega))
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_sub t ?_)) (y a h₁ h₂)
    intro e v
    refine ⟨List.mem_map.mpr ⟨sky x Y (pick k .D e),v.1,rfl⟩,v.2⟩
  apply Classical.byContradiction
  intro no
  have h₁:=plus4 t (only k (seen L x Y)) (E 0) (E a) (E (2*a)) (E (3*a)) (by
    intro e he i
    by_cases y₁:flaw k F L x Y 0 e
    · exact .inl ⟨i.1,y₁⟩
    by_cases y₂:flaw k F L x Y a e
    · exact .inr (.inl ⟨i.1,y₂⟩)
    by_cases y₃:flaw k F L x Y (2*a) e
    · exact .inr (.inr (.inl ⟨i.1,y₃⟩))
    by_cases y₄:flaw k F L x Y (3*a) e
    · exact .inr (.inr (.inr ⟨i.1,y₄⟩))
    obtain ⟨j,v,z⟩:=found g.above.1 y₁ y₂ y₃ y₄
    exact False.elim (no ⟨_,designate g.raw.gr (spinRole k j) _ he,i.2 j v,z⟩))
  have p:=Nat.mul_le_mul_left d h₁
  have w₁:=rare 0 (by simp)
  have w₂:=rare a (by simp)
  have w₃:=rare (2*a) (by simp)
  have w₄:=rare (3*a) (by simp)
  simp only [Nat.mul_add,Nat.mul_assoc] at p w₁ w₂ w₃ w₄
  omega


theorem many (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R C:K) (B d:Nat) (hd:0<d) (l:List Nat):
    ∃N:Nat,∀m:Nat,N≤m→∃q:Nat,∃F:List (K×K)→List (K×K),
      (∀L,(F L).length≤q) ∧ ∀k∈l,Council V R C B m k d F:=by
  induction l with
  | nil=>exact ⟨0,fun _ _=>⟨0,fun _=>[],by simp⟩⟩
  | cons k l ih=>
    obtain ⟨N,v⟩:=ih
    obtain ⟨M,w⟩:=council law cg bar cp R C B k d hd
    refine ⟨M+N,?_⟩
    intro m h
    obtain ⟨q,F,a,b⟩:=v m (by omega)
    obtain ⟨r,G,c,f⟩:=w m (by omega)
    refine ⟨q+r,fun L=>F L++G L,fun L=>by simpa using Nat.add_le_add (a L) (c L),?_⟩
    intro i hi s t x y W L g z
    rcases List.mem_cons.mp hi with rfl|a'
    · obtain ⟨p,hp,n,u⟩:=f g z
      exact ⟨p,hp,n,List.mem_append.mpr (.inr u)⟩
    obtain ⟨p,hp,n,u⟩:=b _ a' g z
    exact ⟨p,hp,n,List.mem_append.mpr (.inl u)⟩

end
end Array101.Glass
