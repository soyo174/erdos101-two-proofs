import GlassShear101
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

def ray (a:K) (L:List (K×K)):=L.map (fun p=>(8*p.1+a*p.2,p.2))

def samples (F:List (K×K)→List K) (L:List (K×K)) (a:K):=
  (F (ray a L)).map (fun q=>(a,q))

def sample4 (F:List (K×K)→List K) (L:List (K×K)) (a:K):=
  samples F L 0++samples F L a++samples F L (2*a)++samples F L (3*a)

def twice (u v:K×K) :K×K:=
  let y:=(u.2-v.2)*(u.1-v.1)⁻¹
  ((u.2-u.1*y)*(8:K)⁻¹,y)

def decoded (T:List (K×K)) := (box T T).map (fun n=>twice n.1 n.2)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sample_length {F:List (K×K)→List K} (h:∀L,(F L).length≤n)
    (L:List (K×K)) (a:K): (decoded (sample4 F L a)).length ≤ (4*n)^2:=by
  have u:(sample4 F L a).length≤4*n:=by
    simp only [sample4,samples,List.length_append,List.length_map]
    have:=h (ray a L)
    have:=h (ray 0 L)
    have:=h (ray (2*a) L)
    have:=h (ray (3*a) L)
    omega
  rw [decoded,List.length_map,box_length,Nat.pow_two]
  exact Nat.mul_le_mul u u

theorem recovered {a b:K} (ne:a≠b) (u:(a,tilt a x y p)∈L) (v:(b,tilt b x y p)∈L) :
    sky x y p ∈ decoded L:=by
  refine List.mem_map.mpr ⟨((a,tilt a x y p),(b,tilt b x y p)),mem_box.mpr ⟨u,v⟩,?_⟩
  have c:=Field.mul_inv_cancel (show a-b≠0 by grind)
  have k:=Field.mul_inv_cancel (show (8:K)≠0 by grind)
  have z:(8*x p+a*y p-(8*x p+b*y p))*(a-b)⁻¹ = y p:=by grind
  simp only [sky,twice,tilt,z,Prod.mk.injEq]
  grind

theorem triple {j l r q:Role} (a:j≠.D) (b:l≠.D) (c:r≠.D) (d:q≠.D):
    j=l ∨ j=r ∨ j=q ∨ l=r ∨ l=q ∨ r=q := by
  cases j<;>cases l<;>cases r<;>cases q<;>simp_all

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reads {F:List (K×K)→List K} {a:K}
    (h:¬Rill.spare k (tilt a x y) (F (ray a L)) e):
    ∃i:Role,i≠.D∧(a,tilt a x y (pick k i e)) ∈ samples F L a:=by
  have u:∃i:Role,i≠.D ∧ tilt a x y (pick k i e)∈F (ray a L):=by
    apply Classical.byContradiction
    intro no
    exact h ⟨fun v=>no ⟨.A,by simp,v⟩,fun v=>no ⟨.B,by simp,v⟩,fun v=>no ⟨.C,by simp,v⟩⟩
  obtain ⟨i,p,b⟩:=u
  exact ⟨i,p,List.mem_map.mpr ⟨_,b,rfl⟩⟩

def flaw (k:Nat) (F:List (K×K)→List K) (L:List (K×K)) (x y:V→K) (a:K) (e:Quad V):=
  Rill.spare k (tilt a x y) (F (ray a L)) e

theorem found {F:List (K×K)→List K} {a:K} (p:0<a)
    (j₁:¬flaw k F L x y 0 e) (j₂:¬flaw k F L x y a e)
    (j₃:¬flaw k F L x y (2*a) e) (j₄:¬flaw k F L x y (3*a) e):
    ∃i:Role,i≠.D∧sky x y (pick k i e) ∈ decoded (sample4 F L a):=by
  obtain ⟨i,h₁,p₁⟩:=reads j₁
  obtain ⟨j,h₂,p₂⟩:=reads j₂
  obtain ⟨r,h₃,p₃⟩:=reads j₃
  obtain ⟨q,h₄,p₄⟩:=reads j₄
  have v₁:(0,tilt 0 x y (pick k i e)) ∈ sample4 F L a:=by simp [sample4,p₁]
  have v₂:(a,tilt a x y (pick k j e)) ∈ sample4 F L a:=by simp [sample4,p₂]
  have v₃:(2*a,tilt (2*a) x y (pick k r e)) ∈ sample4 F L a:=by simp [sample4,p₃]
  have v₄:(3*a,tilt (3*a) x y (pick k q e)) ∈ sample4 F L a:=by simp [sample4,p₄]
  rcases triple h₁ h₂ h₃ h₄ with f|f|f|f|f|f
  · rw [←f] at v₂
    exact ⟨_,h₁,recovered (by grind) v₁ v₂⟩
  · rw [←f] at v₃
    exact ⟨_,h₁,recovered (by grind) v₁ v₃⟩
  · rw [←f] at v₄
    exact ⟨_,h₁,recovered (by grind) v₁ v₄⟩
  · rw [←f] at v₃
    exact ⟨_,h₂,recovered (by grind) v₂ v₃⟩
  · rw [←f] at v₄
    exact ⟨_,h₂,recovered (by grind) v₂ v₄⟩
  rw [←f] at v₄
  exact ⟨_,h₃,recovered (by grind) v₃ v₄⟩

end
end Array101.Glass
