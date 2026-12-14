import LarkIdle101
namespace Array101.Lark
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

open Array101.Glass

variable {E:Type} {A₀:E→V→K×K} {F:E→Prop} {q₀:Role} {s₁ s₂:List V}
 {W₀ W₁:List (Quad V)} {d₀ d₁ k₀ k₁ b₀ b₁ c₀ c₁ g₀ q₁ D:Nat}

variable {𝔬:List E} {h₀:E} {X₀ Y₀:E→V→K} {W:E→Quad V→K×K} {𝔨:Nat→Nat}
variable {𝔣:List E} {z₀ z₁:E} {t₀ t₁:Nat}

def priced (T:List E) (X Y:E→V→K) (z:E) (M:Nat) (e:Quad V):=
  ∃p q,p≠q ∧ attends e p ∧ attends e q ∧ ¬thin T X Y M z p ∧ loss T X Y z p q

def missing (P:V→Prop) (e:Quad V):=∃i:Role,P (name i e)

theorem split (g:Gallery 𝔬 s t X₀ Y₀ W R) (m:z₀∈𝔬) (M:Nat):
    count t (link (frozen 𝔬 X₀ Y₀)) ≤
      s.length + count s (thin 𝔬 X₀ Y₀ M z₀)*s.length + count t (priced 𝔬 X₀ Y₀ z₀ M):=by
  let P:=frozen 𝔬 X₀ Y₀
  let H:=thin 𝔬 X₀ Y₀ M z₀
  let l:=Hol.select t (link P)
  have sl:l.Sublist t:=List.filter_sublist
  have x:=sumParts l (weak 𝔬 X₀ Y₀ W z₀) (missing H) (priced 𝔬 X₀ Y₀ z₀ M) (by
    intro e he
    by_cases h:missing H e
    · exact .inr (.inl h)
    by_cases a:priced 𝔬 X₀ Y₀ z₀ M e
    · exact .inr (.inr a)
    obtain ⟨i,j,u,v⟩:=(select_in he).2
    
    obtain ⟨o,oi,oj⟩:∃o:Role,o≠i∧o≠j:=by
      have ab:Role.A≠.B:=by simp
      have ac:Role.A≠.C:=by simp
      have bc:Role.B≠.C:=by simp
      by_cases b:i=.A ∨ j=.A
      · by_cases c:i=.B ∨ j=.B
        · exact ⟨.C,by grind⟩
        exact ⟨.B,by grind⟩
      exact ⟨.A,by grind⟩
    have p:¬loss 𝔬 X₀ Y₀ z₀ (name o e) (name j e):=fun v=>a
      ⟨_,_,role_distinct ((g _ m).gr.g.properE _ (sl.subset he)) oj,
        chosen o _,chosen j _,fun q=>h ⟨o,q⟩,v⟩
    refine .inl ⟨_,chosen j e,v,?_⟩
    intro u₁ h₁
    obtain ⟨z,hz,c,q⟩:=remains p h₁
    have a:=exact_line g m hz (sl.subset he) ⟨o,i,oi,c,u _ hz _ m⟩
    have j₀:=(g _ hz).sh _ (sl.subset he) _ (chosen j e)
    simp only [seenBy,sky,Prod.ext_iff] at q
    rwa [q.1,q.2,a] at j₀)
  have n:=(g.sub sl)
  have p:=n.sub (show (Hol.select l (missing H)).Sublist l from List.filter_sublist)
  have q:=narrow (p _ m) H (fun _ h=>(select_in h).2)
  have z:count l (priced 𝔬 X₀ Y₀ z₀ M)≤count t (priced 𝔬 X₀ Y₀ z₀ M):=
    (sl.filter _).length_le
  exact Nat.le_trans x (Nat.add_le_add (Nat.add_le_add (slender n m) q) z)

theorem paid (g:Gallery 𝔬 s t X₀ Y₀ W R) (m:z₀∈𝔬)
    (z:∀p∈s,¬thin 𝔬 X₀ Y₀ M z₀ p→N*count s (loss 𝔬 X₀ Y₀ z₀ p)≤s.length):
    N*count t (priced 𝔬 X₀ Y₀ z₀ M)≤s.length*s.length:=by
  let l:=Hol.select t (priced 𝔬 X₀ Y₀ z₀ M)
  have sub:l.Sublist t:=List.filter_sublist
  have r:=g _ m
  have pin(e:Quad V):∃p:V×V,e∈l→p.1≠p.2 ∧ attends e p.1 ∧ attends e p.2 ∧
      ¬thin 𝔬 X₀ Y₀ M z₀ p.1 ∧ loss 𝔬 X₀ Y₀ z₀ p.1 p.2:=by
    by_cases j:e∈l
    · obtain ⟨p,q,y⟩:=(select_in j).2
      exact ⟨(p,q),fun _=>y⟩
    exact ⟨(e.a,e.b),fun q=>False.elim (j q)⟩
  let a:=fun e=>(pin e).choose.1
  let b:=fun e=>(pin e).choose.2
  have c(e)(h:e∈l):a e≠b e ∧ attends e (a e) ∧ attends e (b e) ∧
      ¬thin 𝔬 X₀ Y₀ M z₀ (a e) ∧ loss 𝔬 X₀ Y₀ z₀ (a e) (b e):=(pin e).choose_spec h
  have t₀:=OrderCut.complete (s:=s) (z:=a) l (fun _ h=>incident_mem r.gr (sub.subset h) (c _ h).2.1)
  apply Nat.le_trans (Nat.mul_le_mul_left N t₀)
  rw [←total_const]
  apply total_le
  intro p hp
  let F:=OrderCut.block l a p
  have sl:F.Sublist t:=OrderCut.sub.trans sub
  by_cases fs:0<F.length
  · obtain ⟨e,he⟩:=List.exists_mem_of_length_pos fs
    have nt:¬thin 𝔬 X₀ Y₀ M z₀ p:=(select_in he).2 ▸ (c _ (select_in he).1).2.2.2.1
    refine Nat.le_trans (Nat.mul_le_mul_left _ (charge (m:=Hol.select s (loss 𝔬 X₀ Y₀ z₀ p))
      (f:=b) (r.gr.nd.sublist sl) ?_ ?_)) (z _ hp nt)
    · intro e u
      have v:=c _ (select_in u).1
      exact selected.mpr ⟨incident_mem r.gr (sl.subset u) v.2.2.1,
        (select_in u).2 ▸ v.2.2.2.2⟩
    intro e u f w eq
    have x:=c _ (select_in u).1
    have y:=c _ (select_in w).1
    have e0:a e=a f:=(select_in u).2.trans (select_in w).2.symm
    exact Variation.two_labels r.gr r.sh r.gp (sl.subset u) (sl.subset w)
      x.2.1 (e0.symm ▸ y.2.1) x.2.2.1 (eq.symm ▸ y.2.2.1) x.1
  change N*F.length≤s.length
  rw [show F.length=0 by omega,Nat.mul_zero]
  omega

end
end Array101.Lark

#print axioms Array101.Lark.paid