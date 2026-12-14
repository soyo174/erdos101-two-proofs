import BandCodec101
import PalmFlat101
import ApertureCoil101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}


variable [Field K] {F : V → Map K} {j : E → V}
def Guard (t : List E) (a b c j : E → V) (u v : V → K) (F : V → Map K) :=
  ∀e∈t,∀f∈t,j e=j f → (v (b e)=v (b f) ∨ F (c e)=F (c f)) → u (a e)=u (a f)

open CapAD101 (Quad)
open Aperture101.Meridian (roll)
open Abel.Chase (Close)
def View (k : Nat) (a b c j : Quad V → V) :=
  (∀e,a e=(roll k e).a) ∧ (∀e,j e=(roll k e).d) ∧
    ((∀e,b e=(roll k e).b) ∧ (∀e,c e=(roll k e).c) ∨
     (∀e,b e=(roll k e).c) ∧ (∀e,c e=(roll k e).b))

section
variable {t : List (Quad V)} {a b c j : Quad V → V} {e f : Quad V}
  {L : Nat → Nat} {x y z : V → K}

theorem chase (h : Guard t a b c j u v F) (r : View k a b c j)
    (g : possible t a b c u v F) (he : e∈t) (hf : f∈t)
    (path : Close (t.map (roll k)) L m (roll k e) (roll k f)) :
    u (a e)=u (a f) ∧ v (b e)=v (b f) := by
  obtain ⟨G,_,x,y,z,vote⟩ := g
  suffices x (a e)=x (a f) ∧ y (b e)=y (b f) by
    exact ⟨(vote.first _ he _ hf).mp this.1,vote.snd _ he _ hf this.2⟩
  all_goals
    obtain ⟨aa,dd,bc⟩ := r
    rcases bc with ⟨bb,cc⟩|⟨bb,cc⟩
    · have sum : ∀p∈t.map (roll k), x p.a+ -y p.b= -z p.c := by
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        rw [←aa,←bb,←cc]
        have := vote.add _ hq; grind
      have face : ∀p∈t.map (roll k),∀q∈t.map (roll k), p.d=q.d → -z p.c= -z q.c →
          x p.a=x q.a := by
        intro p hp q hq
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
        obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hq
        rw [←dd,←dd,←cc,←cc,←aa,←aa]
        intro same eq
        apply (vote.first i hi o ho).mpr
        rcases vote.line i hi o ho (by grind) with a|a
        · exact h i hi o ho same (.inr a)
        exact a
      obtain ⟨left,right,_⟩ := path.exactly (a:=x) (b:=fun i => -y i)
        (c:=fun i => -z i) sum face
      rw [aa,aa,bb,bb]; exact ⟨left,by grind⟩
    have sum : ∀p∈t.map (roll k), x p.a+z p.b=y p.c := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      rw [←aa,←bb,←cc]
      exact vote.add _ hq
    have face : ∀p∈t.map (roll k),∀q∈t.map (roll k), p.d=q.d → y p.c=y q.c →
        x p.a=x q.a := by
      intro p hp q hq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hq
      rw [←dd,←dd,←bb,←bb,←aa,←aa]
      intro same eq
      exact (vote.first i hi o ho).mpr (h i hi o ho same (.inl (vote.snd i hi o ho eq)))
    obtain ⟨left,_,right⟩ := path.exactly sum face
    rw [aa,aa,bb,bb];exact ⟨left,right⟩
end

end
end Array101.Band
#print axioms Array101.Band.chase