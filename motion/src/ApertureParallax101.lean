import ApertureEyepiece101
/- Two free role lifts on one line force the line itself to have two free coefficients. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}

variable {u w:K} {v:Role→K} {i j':Role}

theorem squeeze_line
    (b:Base S) (e:Dep (Gen S [x]) y)
    (r:Free S [a,c,d,t]) (h:∀z∈[a,c,d,t],Gen S [x,y,a,d] z) : False := by
  let T:=Gen S [x,a,d]
  have o:=Gen.base S [x,a,d]
  have f:= (e.lift (Gen.down (Below.self S) (show [x]⊆[x,a,d] by simp))).single o
  have u:Below (Gen S [x,y,a,d]) (Gen T [y]):=by
    apply Gen.into (Gen.base _ _) ((Gen.sub S _).trans (Gen.sub _ _))
    intro z m
    simp at m
    rcases m with rfl|rfl|rfl|rfl
    · exact Gen.sub _ _ (Gen.has _ (by simp))
    · exact Gen.has _ (by simp)
    · exact Gen.sub _ _ (Gen.has _ (by simp))
    · exact Gen.sub _ _ (Gen.has _ (by simp))
  have n:=arity r b (Gen.base T [y]) f (fun _ i=>u (h _ i))
  simp at n

theorem freely_ruling (b:Base S) (r:Free S [a,u*a+w,d,u*d+w]) : Free S [u,w] := by
  have refs (x y:K) (s:Gen S [x,y,a,d] u) (t:Gen S [x,y,a,d] w) :
      ∀z∈[a,u*a+w,d,u*d+w],Gen S [x,y,a,d] z:=by
    have b:=Gen.base S [x,y,a,d]
    intro z m
    simp at m
    rcases m with rfl|rfl|rfl|rfl
    · exact Gen.has _ (by simp)
    · exact b.add (b.mul s (Gen.has _ (by simp))) t
    · exact Gen.has _ (by simp)
    · exact b.add (b.mul s (Gen.has _ (by simp))) t
  exact .cons (fun e=>squeeze_line b (e.lift (Gen.sub S [w])) r
    (refs w u (Gen.has _ (by simp)) (Gen.has _ (by simp))))
    (.cons (fun e=>squeeze_line b e r (refs u w (Gen.has _ (by simp)) (Gen.has _ (by simp)))) .nil)

theorem Diverse.ruling (b:Base S) (f:Diverse S u w v)
    (h:∀q j,q≠j→FlatPoint S u w v q→FlatPoint S u w v j→False) :
    Free S [u,w] := by
  obtain ⟨i,k,e⟩:(∃i, Free S [v i,u*v i+w] ∧ i≠Role.B) := by
    by_cases g:Free S [v .A,u*v .A+w]
    · exact ⟨.A,g,by intro e;cases e⟩
    exact ⟨.C,Classical.byContradiction (h .A .C (by intro e;cases e) g),by intro e;cases e⟩
  by_cases g:Free S [v .B,u*v .B+w]
  · exact freely_ruling b (f _ _ e k g)
  obtain ⟨p,a,c,_⟩:=fourth i .B .B
  exact freely_ruling b (f i p a k (Classical.byContradiction (h .B p c g)))

theorem squeeze_plane (b:Base S)
    (m:¬Free S [u,w])
    (a:Dep (Gen S [u,w]) x) (d:Dep (Gen S [u,w]) y) : ¬Free S [x,y] := by
  intro f
  have aux (p q:K) (k:Dep (Gen S [p]) q) (g:Below (Gen S [u,w]) (Gen (Gen S [p]) [q])) :
      False:=by
    have t:=Gen.base (Gen S [p]) [q]
    have r:=finite_gen t (l:=[x,y]) (fun z e=>by
      simp at e;rcases e with rfl|rfl
      · exact a.lift g
      · exact d.lift g)
    have n:=arity f b (Gen.base _ _) ((k.single (Gen.base _ _)).trans t r) (fun _ h=>Gen.has _ h)
    simp at n
  by_cases d:Dep S u
  · refine aux w u (d.lift (Gen.sub _ _)) (Gen.into (Gen.base _ _)
      ((Gen.sub _ _).trans (Gen.sub _ _)) ?_)
    intro z e;simp at e;rcases e with rfl|rfl
    · exact Gen.has _ (by simp)
    exact Gen.sub _ _ (Gen.has _ (by simp))
  refine aux u w (Classical.byContradiction fun e=>m (.cons d (.cons e .nil))) (Gen.into
    (Gen.base _ _) ((Gen.sub _ _).trans (Gen.sub _ _)) ?_)
  intro z e;simp at e;rcases e with rfl|rfl
  · exact Gen.sub _ _ (Gen.has _ (by simp))
  exact Gen.has _ (by simp)

theorem second_height (a:Dep (Gen S [u,w]) x) : Dep (Gen S [u,w]) (u*x+w) := by
  let T:=Gen S [u,w]
  have t:=Gen.base S [u,w]
  have b:=Gen.base T [x]
  exact (a.single t).dep t b (b.add (b.mul (Gen.sub _ _ (Gen.has _ (by simp)))
    (Gen.has _ (by simp))) (Gen.sub _ _ (Gen.has _ (by simp))))

theorem two_free_points (b:Base S) (f:Diverse S u w v)
    (h:∀q j l,q≠j→q≠l→j≠l→FlatPoint S u w v q→FlatPoint S u w v j→
      FlatPoint S u w v l→¬Free S [u,w]→False) :
    Free S [u,w] := by
  apply Classical.byContradiction
  intro no
  apply no
  apply f.ruling b
  intro i j ij a c
  obtain ⟨k,o,p,_⟩:=fourth i j j
  obtain ⟨l,s,t,y⟩:=fourth i j k
  have r (q:Role) (m:i≠q) (n:j≠q) : Free S [v q,u*v q+w]:=Classical.byContradiction
    (fun g=>h i j q ij m n a c g no)
  exact no (freely_ruling b (f k l y (r k o p) (r l s t)))
end
end Aperture101.Sundial
