import ApertureFissure101
/- A countable exhaustion of the angular-rank exceptions by conditions stable under bounded-parameter limits. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

variable {θ:Role→K} {α:Nat→Role→K} {roles:List Role} {i₀ j₀ k₀:Role}

def Crack (S:K→Prop) (J:Nat→List K) (k:Nat) (s:List K) (θ:Role→K) :=
  (∀i j:Role,i≠j→Fissure S J k s [θ i,θ j]) ∨
  (Rooted S J k s (crossRatio θ) ∧
    ∃i j l:Role,i≠j ∧ i≠l ∧ j≠l ∧ Fissure S J k s [θ i,θ j,θ l])

theorem cracking (cp:Supremum K) (p:Listed S J) (h:¬Bright (Gen S s) θ):
    ∃n,Crack S J n s θ:=by
  by_cases b:∃i j:Role,i≠j ∧ Free (Gen S s) [θ i,θ j]
  · have w:∃ i j l:Role,Dep (Gen S s) (crossRatio θ) ∧ i≠j ∧ i≠l ∧ j≠l ∧
        ¬Free (Gen S s) [θ i,θ j,θ l]:=by
      apply Classical.byContradiction
      intro no
      exact h ⟨b,fun d i j l e f g=>Classical.byContradiction fun a=>no ⟨i,j,l,d,e,f,g,a⟩⟩
    obtain ⟨i,j,l,d,e,f,g,a⟩:=w
    obtain ⟨n,r⟩:=exists_rooted cp p d
    obtain ⟨m,t⟩:=exists_fissure cp p a
    exact ⟨n+m,.inr ⟨r.grow (by omega),i,j,l,e,f,g,t.grow (by omega)⟩⟩
  have one (i j:Role):∃n,i≠j→Fissure S J n s [θ i,θ j]:=by
    by_cases d:i=j
    · exact ⟨0,fun f=>(f d).elim⟩
    obtain ⟨n,r⟩:=exists_fissure cp p (s:=s) (l:=[θ i,θ j]) (fun w=>b ⟨i,j,d,w⟩)
    exact ⟨n,fun _=>r⟩
  obtain ⟨n,q⟩:=uniform roster (fun n i=>∀j∈roster,i≠j→Fissure S J n s [θ i,θ j])
    (fun _ _ _ z w _ g a=>(w _ g a).grow z) (fun i _=>uniform roster
      (fun n j=>i≠j→Fissure S J n s [θ i,θ j])
      (fun _ _ _ z w d=>(w d).grow z) (fun j _=>one i j))
  exact ⟨n,.inl (fun i j=>q i (all_names _) j (all_names _))⟩

theorem scalar_limit (h:∀ i,Follows A (fun n=>α n i) (θ i))
    (a:1≤θ .B-θ .A) (b:1≤θ .D-θ .C):
    Follows A (fun n=>crossRatio (α n)) (crossRatio θ):=by
  have d:(θ .B-θ .A)*(θ .D-θ .C)≠0:=by
    have p:=OrderedRing.mul_pos (show 0<θ .B-θ .A by grind) (show 0<θ .D-θ .C by grind)
    grind
  simp only [crossRatio,Field.div_eq_mul_inv]
  exact (((h .C).sub (h .A)).prod ((h .D).sub (h .B))).prod
    ((((h .B).sub (h .A)).prod ((h .D).sub (h .C))).inv d)

def Apart (θ:Role→K) := 1≤θ .B-θ .A ∧ 1≤θ .D-θ .C

theorem remains_cracked (cp:Supremum K) (j:Pilots A L s)
    (h:∀i,Follows A (fun n=>α n i) (θ i))
    (sep:A.p (fun n=>Apart (α n)))
    (b:A.p (fun n=>Crack S J k (L n) (α n))) : ¬ Bright (Gen S s) θ:=by
  intro br
  rcases Ultra.either b with f|f
  · obtain ⟨i,l,t,r⟩:=br.two
    exact (remains_fissure (roles:=[i,l]) cp j h
      (A.more f (fun _ g=>g i l t))).bad r
  have a:=compare (Follows.fixed A 1) ((h .B).sub (h .A)) (A.more sep (fun _ v=>v.1))
  have c:=compare (Follows.fixed A 1) ((h .D).sub (h .C)) (A.more sep (fun _ v=>v.2))
  have d:=remains_rooted cp j (scalar_limit h a c) (A.more f (fun _ v=>v.1))
  let Q:=fun n i l r=>i≠l ∧ i≠r ∧ l≠r ∧ Fissure S J k (L n) [α n i,α n l,α n r]
  obtain ⟨i,_,e⟩:=A.some roster (fun n i=>∃l r:Role,Q n i l r) (A.more f fun n g=>by
    obtain ⟨i,t⟩:=g.2
    exact ⟨i,all_names i,t⟩)
  obtain ⟨l,_,r⟩:=A.some roster (fun n l=>∃r:Role,Q n i l r) (A.more e fun n g=>by
    obtain ⟨l,t⟩:=g
    exact ⟨l,all_names l,t⟩)
  obtain ⟨m,_,w⟩:=A.some roster (fun n m=>Q n i l m) (A.more r fun n g=>by
    obtain ⟨m,t⟩:=g
    exact ⟨m,all_names m,t⟩)
  obtain ⟨_,v,y,x,_⟩:=Ultra.exists_at w
  exact (remains_fissure (roles:=[i,l,m]) cp j h
    (A.more w (fun _ g=>g.2.2.2))).bad (br.three d.dep i l m v y x)

end
end Aperture101.Dial
