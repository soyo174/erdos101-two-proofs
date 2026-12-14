import WaveForce101
namespace Array101.Chime

open Array101.Wave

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
variable {V K : Type} [Field K] [LE K]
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
variable {F G : List V} {L U : List (V→K)} {h₁ h₂ f g :V→K}
  {a₁ a₂ : (V→K)→K} {P:(V→K)→Prop}

variable {r₀ r₁ s₀ s₁:List V} {W W₀ W₁:List (Quad V)} 
  {ρ₀ ρ₁ :K} {𝔞 𝔟 D₀ D₁ D H₀ k₀ k₁ h₀ h₁ J₀ Q g₀ g₁ b₀ : Nat}

def meets (u:List V) (e:Quad V):=∃i:Role,name i e∈u

def threat (u:List V) (F:List (Quad V)) (e:Quad V):=meets u e ∧ e∉F

theorem cBend {I:Type} (l:List I) (P Q R:I→Prop)
    (h:∀i∈l,R i→P i∨Q i):
    count l R≤count l P+count (Hol.select l Q) R:=by
  induction l with
  | nil=>simp [count,Hol.select]
  | cons x l ih=>
    have a:=h _ List.mem_cons_self
    have b:=ih (fun i j=>h _ (List.mem_cons_of_mem _ j))
    unfold count Hol.select at *
    simp only [List.filter_cons] at *
    grind

theorem descend {P:V→Prop} (u:s₀⊆Hol.select s P)
    (z:count s P+count s (fun i=>¬P i)=s.length)
    (k:H₀*count t (link P)<count s P*count s (fun i=>¬P i))
    (h:H₀*count (Hol.select t (full P)) (threat s₀ l)≤(count s P)^2):
    H₀*count t (threat s₀ l)≤s.length^2:=by
  have w:=cBend t (link P) (full P) (threat s₀ l) (by
    rintro e _ ⟨⟨i,v⟩,_⟩
    by_cases b:full P e
    · exact .inr b
    obtain ⟨j,p⟩:=Classical.not_forall.mp b
    exact .inl ⟨i,j,(select_in (u v)).2,p⟩)
  have:=Nat.mul_le_mul_left H₀ w
  rw [Nat.mul_add] at this
  rw [← z]
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  rw [Nat.pow_two] at h
  omega

theorem part_sum (P:V→Prop) (t:List (Quad V)):
    t.length≤count t (full P)+count t (full (fun i=>¬P i))+count t (link P):=
  sumParts t (full P) (full (fun i=>¬P i)) (link P) (by
    intro e _
    by_cases m:full P e
    · exact .inl m
    by_cases n:full (fun i=>¬P i) e
    · exact .inr (.inl n)
    obtain ⟨i,h⟩:=Classical.not_forall.mp m
    obtain ⟨j,g⟩:=Classical.not_forall.mp n
    exact .inr (.inr ⟨j,i,Classical.byContradiction g,h⟩))

theorem rev_charge (s:List V) (t:List (Quad V)) {P:V→Prop}
    (k:H₀*count t (link P)<count s P*count s (fun i=>¬P i)):
    H₀*count t (link (fun i=>¬P i))<count s (fun i=>¬P i)*count s (fun i=>¬¬P i):=by
  have e:count t (link (fun i=>¬P i))≤count t (link P):=count_sub _ (by
    rintro _ ⟨i,j,u,v⟩;exact ⟨j,i,Classical.byContradiction v,u⟩)
  rw [show (fun i=>¬¬P i)=P by funext i;simp,Nat.mul_comm (count s (fun i=>¬P i))]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left H₀ e) k

def Pruned (s:List V) (t:List (Quad V)) (x y:V→K) (w:Quad V→K×K)
    (R:K) (d N H:Nat):=
    ∃u:List V,u.Sublist s ∧ ∃F:List (Quad V),F.Sublist t ∧ Raw u F x y w R ∧
      0<u.length ∧ u.length*(u.length+N)≤2*d*F.length ∧ Strong u F H ∧
      H*count t (threat u F)≤s.length^2

theorem crop {s:List V} {t:List (Quad V)} (r:Raw s t x y w R) (p:0<s.length)
    (b:s.length*(s.length+N)≤2*d*t.length) (j:d≤H₀):
    Pruned s t x y w R d N H₀:=by
  by_cases a:Strong s t H₀
  · refine ⟨s,List.Sublist.refl _,t,List.Sublist.refl _,r,p,b,a,?_⟩
    have h:Hol.select t (threat s t)=[]:=by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i h
      exact (select_in h).2.2 (select_in h).1
    unfold Hol.select at h;unfold count;rw [h];simp
  unfold Strong at a
  obtain ⟨P,hn⟩:=Classical.not_forall.mp a
  have cut:=Nat.lt_of_not_ge hn
  let Q:=fun i=>¬P i
  have parts:=Abel.cntSplit s P
  have cut':=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ j) cut
  obtain ⟨g₁,h₁,g₂,h₂⟩:=loss parts cut
  rcases gains _ _ _ _ _ _ _ _ _ parts (part_sum P t) b cut' with y₁|y₂
  · obtain ⟨u,m,F,l,v,w,c,strong,q⟩:=crop (slice r P) g₁ y₁ j
    exact ⟨u,m.trans List.filter_sublist,F,l.trans List.filter_sublist,v,w,c,strong,
      descend m.subset parts cut q⟩
  obtain ⟨u,m,F,l,v,w,c,strong,q⟩:=crop (slice r Q) g₂ y₂ j
  exact ⟨u,m.trans List.filter_sublist,F,l.trans List.filter_sublist,v,w,c,strong,
    descend m.subset (Abel.cntSplit s Q) (rev_charge s t cut) q⟩
termination_by s.length
decreasing_by
  · exact h₁
  · exact h₂

end
end Array101.Chime

#print axioms Array101.Chime.crop