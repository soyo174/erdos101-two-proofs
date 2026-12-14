import SailCrew101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}

variable [Field K] {q:List (Figure K)} {A B C G L:List K} {R S T U:K}

omit [Field K] in
theorem Figure.ext {e f:Figure K} (a:e.A=f.A) (b:e.B=f.B) (c:e.C=f.C)
    (g:e.G=f.G) (h:e.H=f.H) : e=f := by cases e;cases f;grind

omit [Field K] in
theorem room {Z:List K} {f:E→K} (ca:Z.length≤n) (i:∀e∈t,f e∈Z) :
    (bank t f).length≤n := by
  refine Nat.le_trans ((OrderCut.nodup t f).length_le_of_subset ?_) ca
  intro h u
  obtain ⟨e,he,rfl⟩ := bank_in.mp u
  exact i _ he

theorem Crew.finish_eq (g:Crew q A B C G L R S T U N)
    (e:Figure K) (he:e∈q) (f:Figure K) (hf:f∈q) (a:e.A=f.A)
    (h:e.H=f.H ∨ e.G=f.G) (j:e.B=f.B ∨ e.C=f.C) : e=f := by
  have pa:=g.start _ he
  have pb:=g.start _ hf
  have ns:=g.ns
  have b:e.B=f.B:=by grind
  have c:e.C=f.C:=by grind
  have ra:=g.finish _ he
  have rb:=g.finish _ hf
  have nu:=g.nu
  have nt:=g.nt
  exact Figure.ext a b c (by grind) (by grind)

theorem Crew.forward (g:Crew q A B C G L R S T U N)
    (e:Figure K) (he:e∈q) (f:Figure K) (hf:f∈q) (h:e.H=f.H) :
    e.G-T⁻¹*e.C=f.G-T⁻¹*f.C := by
  have := g.finish _ he
  have := g.finish _ hf
  have := Field.mul_inv_cancel g.nt
  grind

theorem Crew.courseA (g:Crew q A B C G L R S T U N) :
    Course q Figure.A Figure.B Figure.H Figure.G A G (R*T⁻¹) N := by
  have := Field.mul_inv_cancel g.nt
  have := g.nr
  refine ⟨g.clean,g.one,g.goal,g.ca,room g.cb g.two,room g.ch g.aux,by grind,
   fun e i f j a b h=>g.finish_eq _ i _ j a (.inl h) (.inl b),
   fun e i f j a b h=>g.finish_eq _ i _ j a (.inr h) (.inl b),?_⟩
  intro e i f j b h
  have o:=g.forward _ i _ j h
  rw [g.start _ i,g.start _ j,b] at o
  grind

theorem Crew.courseB (g:Crew q A B C G L R S T U N) :
    Course q Figure.B Figure.A Figure.H Figure.G B G (S*T⁻¹) N := by
  have := Field.mul_inv_cancel g.nt
  have := g.ns
  refine ⟨g.clean,g.two,g.goal,g.cb,room g.ca g.one,room g.ch g.aux,by grind,
   fun e i f j b a h=>g.finish_eq _ i _ j a (.inl h) (.inl b),
   fun e i f j b a h=>g.finish_eq _ i _ j a (.inr h) (.inl b),?_⟩
  intro e i f j a h
  have o:=g.forward _ i _ j h
  rw [g.start _ i,g.start _ j,a] at o
  grind

theorem Crew.courseC (g:Crew q A B C G L R S T U N) :
    Course q Figure.C Figure.A Figure.H Figure.G C G (T⁻¹) N := by
  have := Field.mul_inv_cancel g.nt
  exact ⟨g.clean,g.three,g.goal,g.cc,room g.ca g.one,room g.ch g.aux,by grind,
   fun e i f j c a h=>g.finish_eq _ i _ j a (.inl h) (.inr c),
   fun e i f j c a h=>g.finish_eq _ i _ j a (.inr h) (.inr c),
   fun e i f j _ h=>g.forward _ i _ j h⟩

end
end Array101.Sail
#print axioms Array101.Sail.Crew.courseA
#print axioms Array101.Sail.Crew.courseB
#print axioms Array101.Sail.Crew.courseC