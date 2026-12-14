import ApertureInventory101
/- An algebraic cross ratio plus escape and pair freeness force all four triples free. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}

variable {U:K→Prop} {v:Role→K} {i j' k':Role}

theorem two_basis (s:Base S) (d:Base U) (l:FiniteOver (Gen S [x,y]) U)
    (i:Free S [a,b]) (ha:U a) (hb:U b) (v:U z) :
    Dep (Gen S [a,b]) z := by
  cases i with
  | cons wa next =>
    cases next with
    | cons wb _ =>
      obtain ⟨r,e,t⟩:=Drift.replace s d (Gen.sub S [a]) l (Gen.has S (by simp:a∈[a])) ha wa
      have u:=Gen.into (Gen.base S [a,b]) (Gen.sub S [a,b]) (fun p h=>by
        rw [List.mem_singleton.mp (show p∈[a] from h)]
        exact Gen.has _ (by simp))
      obtain ⟨p,f,w⟩:=Drift.replace (Gen.base S [a]) d u t (Gen.has S (by simp:b∈[a,b])) hb wb
      have r₀:p.length=0:=by simp only [List.length_cons,List.length_nil] at e;omega
      have h:Below (Gen (Gen S [a,b]) p) (Gen S [a,b]):=
        Gen.into (Gen.base _ _) (Below.self _) (by rw [List.eq_nil_of_length_eq_zero r₀];simp)
      exact (w.lift h).dep (Gen.base S [a,b]) d v

theorem recover (h:CrossValue a b c d t) (s:Base U)
    (ca:U a) (cb:U b) (cc:U c) (ct:U t) : U d := by
  have den:t*(b-a)-(c-a)≠0:=by
    intro no
    have f:=h.rel
    have e:=h.ac
    have k:=h.bc
    have :(c-a)*(b-c)=0:=by grind
    grind
  have num:=s.sub (s.mul (s.mul ct (s.sub cb ca)) cc) (s.mul (s.sub cc ca) cb)
  have p: t*(b-a)*c-(c-a)*b=(t*(b-a)-(c-a))*d:=by have:=h.rel;grind
  have m:=s.mul (s.inv (s.sub (s.mul ct (s.sub cb ca)) (s.sub cc ca)) den) num
  rw [p,←Semiring.mul_assoc,Field.inv_mul_cancel den,Semiring.one_mul] at m
  exact m

theorem missing (h:CrossValue (v .A) (v .B) (v .C) (v .D) t) (s:Base U) (ct:U t)
    (r:Role) (others:∀q:Role,q≠r→U (v q)) : U (v r) := by
  have t₁:=s.mul ct (s.inv (s.sub ct s.one) h.away)
  have t₂:=s.mul t₁ (s.inv (s.sub t₁ s.one) h.rotate.away)
  have t₃:=s.mul t₂ (s.inv (s.sub t₂ s.one) h.rotate.rotate.away)
  cases r with
  | A=>
    exact recover h.rotate s (others _ (by intro e;cases e))
      (others _ (by intro e;cases e)) (others _ (by intro e;cases e)) t₁
  | B=>
    exact recover h.rotate.rotate s (others _ (by intro e;cases e))
      (others _ (by intro e;cases e)) (others _ (by intro e;cases e)) t₂
  | C=>
    exact recover h.rotate.rotate.rotate s (others _ (by intro e;cases e))
      (others _ (by intro e;cases e)) (others _ (by intro e;cases e)) t₃
  | D=>
    exact recover h s (others _ (by intro e;cases e))
      (others _ (by intro e;cases e)) (others _ (by intro e;cases e)) ct

theorem complete_three (h:CrossValue (v .A) (v .B) (v .C) (v .D) t) (s:Base U) (ct:U t)
    (ij:i≠j') (ik:i≠k') (jk:j'≠k') (a:U (v i)) (b:U (v j')) (c:U (v k')) :
    ∀q:Role,U (v q) := by
  intro q
  apply Classical.byContradiction
  intro no
  apply no
  apply missing h s ct
  intro p ne
  apply Classical.byContradiction
  intro no'
  have sm:[i,j',k',q,p].Nodup:=by simp;grind
  have sub:[i,j',k',q,p]⊆[Role.A,Role.B,Role.C,Role.D]:=fun i _=>by cases i <;> simp
  have d:=sm.length_le_of_subset sub
  simp at d

def Triples (S:K→Prop) (v:Role→K) :=
  ∀i j k:Role,i≠j→i≠k→j≠k→Free S [v i,v j,v k]

def Pairs (S:K→Prop) (v:Role→K) := ∀i j:Role,i≠j→Free S [v i,v j]

theorem escape.above (h:escape S v) (b:Base S) (d:Base U)
    (pairs:Pairs S v) (f:FiniteOver (Gen S [x,y]) U)
    (all:∀i,U (v i)) : False := by
  have ab:=pairs .A .B (by intro e;cases e)
  have bc:=pairs .B .C (by intro e;cases e)
  have ca:=pairs .C .A (by intro e;cases e)
  have cd:=pairs .C .D (by intro e;cases e)
  exact h ab bc ca cd (two_basis b d f ab (all _) (all _) (all _))
    (two_basis b d f cd (all _) (all _) (all _))

theorem escape.three (h:escape S v) (b:Base S) (pairs:Pairs S v)
    (rel:CrossValue (v .A) (v .B) (v .C) (v .D) t) (ct:S t) :
    Triples S v := by
  intro i j k ij ik jk
  have p:=pairs i j ij
  cases p with
  | cons ai o=>
    cases o with
    | cons aj _=>
      refine .cons ai (.cons aj (.cons ?_ .nil))
      intro dep
      have u:Below (Gen (Gen S [v i]) [v j]) (Gen S [v i,v j]):=by
        apply Gen.into (Gen.base S [v i,v j]) (Gen.down (Below.self _) (by simp))
        intro x r
        rw [List.mem_singleton.mp r];exact Gen.has _ (by simp)
      have fin:=(dep.lift u).single (Gen.base _ _)
      have up:=Gen.sub (Gen S [v i,v j]) [v k]
      apply h.above b (Gen.base _ _) pairs fin
      exact complete_three rel (Gen.base _ _) (up (Gen.sub _ _ ct))
        ij ik jk (up (Gen.has _ (by simp))) (up (Gen.has _ (by simp))) (Gen.has _ (by simp))
end
end Aperture101.Sundial
