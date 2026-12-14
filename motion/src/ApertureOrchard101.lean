import AperturePrelude101
import SailLens101
/- Countably saturate every cyclic triple of angles by regular single-sheet tests. -/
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

open Array101.Abel Array101.Abel.Palette Array101.Hol.Physical
variable {V₀:Type}

open CapVal101 CapViewAD101 Variation Array101.Hol
open CapAD101 (Quad)
open Net (part mem cell dots Shines)
variable {B D p:Nat} {R:Nat→Sheet V₀ K B D} {z₀:Nat→Quad V₀}

open Array101.Bend
variable {P : Form K}

def plants (L:Nat→List K) (n:Nat) : List (Relation K) :=
  let M:=collected L n
  let T:=equations L n
  (List.range (n+1)).flatMap fun k=>T.flatMap fun P=>
    M.flatMap fun a=>M.flatMap fun b=>M.flatMap fun c=>
      M.map (Array101.Sail.realBox k P a b c)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem plant_mem (l:Listed S L) (h:Defined S P) (k:Nat)
    (sa:S a) (sb:S b) (sc:S c) (sr:S r) :
    ∃n,Array101.Sail.realBox k P a b c r∈plants L n:=by
  obtain ⟨i,u⟩:=inventory_form l h
  obtain ⟨a₁,a₂⟩:=inventory l sa
  obtain ⟨b₁,b₂⟩:=inventory l sb
  obtain ⟨c₁,c₂⟩:=inventory l sc
  obtain ⟨r₁,r₂⟩:=inventory l sr
  let n:=i+k+a₁+b₁+c₁+r₁
  refine ⟨n,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by unfold n; omega),?_⟩⟩
  refine List.mem_flatMap.mpr ⟨_,u n (by unfold n; omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,a₂ n (by unfold n; omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,b₂ n (by unfold n; omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,c₂ n (by unfold n; omega),?_⟩
  exact List.mem_map.mpr ⟨_,r₂ n (by unfold n; omega),rfl⟩

theorem spin_clean (cp:Supremum K) (law:NoCode V₀ K) (bar:Barrier V₀ K) (cg:Cages V₀ K)
    (s:Base S) (l:Listed S L) (h:avoidsEvery V₀ (plants L) θ) (k:Nat)
    (i:Free S [θ (spinRole k .A),θ (spinRole k .B)])
    (j:Free S [θ (spinRole k .B),θ (spinRole k .C)])
    (q:Free S [θ (spinRole k .C),θ (spinRole k .A)]) :
    ¬ Dep (Gen S [θ (spinRole k .A),θ (spinRole k .B)]) (θ (spinRole k .C)):=by
  intro p
  obtain ⟨P,u,a,b,c,r,sa,sb,sc,sr,v,w⟩:=Array101.Sail.lens cp law bar cg s k i j q p
  obtain ⟨n,m⟩:=plant_mem l u k sa sb sc sr
  exact h n _ m w v

theorem rotate_tripod (d:i₀≠j₀) (e:i₀≠k₀) (f:j₀≠k₀) :
    ∃m:Nat,spinRole m .A∈[i₀,j₀,k₀] ∧ spinRole m .B∈[i₀,j₀,k₀] ∧
      spinRole m .C∈[i₀,j₀,k₀]:=by
  have i:∃q:Role,q∉[i₀,j₀,k₀]:=by
    apply Classical.byContradiction
    intro no
    have sub:[Role.A,Role.B,Role.C,Role.D]⊆[i₀,j₀,k₀]:=fun i _=>
      Classical.byContradiction fun n=>no ⟨i,n⟩
    have ok:[Role.A,Role.B,Role.C,Role.D].Nodup:=by simp
    have p:=ok.length_le_of_subset sub
    simp at p
  obtain ⟨q,w⟩:=i
  have r:∃m:Nat,spinRole m .D=q:=by
    cases q
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨0,rfl⟩
  obtain ⟨m,rfl⟩:=r
  have pull (t:Role) (ne:t≠.D):spinRole m t∈[i₀,j₀,k₀]:=by
    apply Classical.byContradiction
    intro no
    have a:=spin_ne m ne
    have nd:[i₀,j₀,k₀,spinRole m .D,spinRole m t].Nodup:=by
      simp at no w ⊢;grind
    have sub:[i₀,j₀,k₀,spinRole m .D,spinRole m t]⊆[Role.A,Role.B,Role.C,Role.D]:=
      fun i _=>by cases i <;> simp
    have p:=nd.length_le_of_subset sub
    simp at p
  exact ⟨m,pull _ (by intro a;cases a),pull _ (by intro a;cases a),pull _ (by intro a;cases a)⟩

def Sovereign (S:K→Prop) (θ:Role→K) :=
  ∀i j k:Role,i≠j→i≠k→j≠k→¬Dep S (θ i)→¬Dep S (θ j)→¬Dep S (θ k)→Free S [θ i,θ j,θ k]

def Constellation (S:K→Prop) (θ:Role→K) :=
  ∃p:Role,∀i j k:Role,i≠j→i≠k→j≠k→i≠p→j≠p→k≠p→Free S [θ i,θ j,θ k]

theorem sovereign (cp:Supremum K) (law:NoCode V₀ K) (bar:Barrier V₀ K) (cg:Cages V₀ K)
    {seed:Nat→List (Meter V₀ K)} (st:Station cp seed A S R z₀ θ t)
    (l:Listed (permanent cp seed A) L) (h:avoidsEvery V₀ (plants L) θ) :
    Sovereign (permanent cp seed A) θ:=by
  let T:=permanent cp seed A
  have b:Base T:=permanent_base cp seed A
  intro i j k ij ik jk a d e
  have free (q r:Role) (m:q∈[i,j,k]) (n:r∈[i,j,k]) (ne:q≠r): Free T [θ q,θ r]:=by
    have nonde (u:Role) (v:u∈[i,j,k]):¬T (θ u):=by
      intro yes
      have g:Dep T (θ u):=(FiniteOver.self T).dep b b yes
      rcases List.mem_cons.mp v with rfl|v
      · exact a g
      rcases List.mem_cons.mp v with rfl|v
      · exact d g
      rw [List.mem_singleton.mp v] at g;exact e g
    exact st.freePair ne (nonde q m) (nonde r n)
  have p:=free i j (by simp) (by simp) ij
  cases p with
  | cons ai o=>
    cases o with
    | cons aj _=>
      refine .cons ai (.cons aj (.cons ?_ .nil))
      intro dep
      have sub:Below (Gen (Gen T [θ i]) [θ j]) (Gen T [θ i,θ j]):=by
        apply Gen.into (Gen.base T [θ i,θ j]) (Gen.down (Below.self _) (by simp))
        intro x r
        rw [List.mem_singleton.mp r];exact Gen.has _ (by simp)
      have fin:=(dep.lift sub).single (Gen.base _ _)
      let U:=Gen (Gen T [θ i,θ j]) [θ k]
      have up:=Gen.sub (Gen T [θ i,θ j]) [θ k]
      have all (q:Role) (s:q∈[i,j,k]): U (θ q):=by
        simp at s
        rcases s with rfl|rfl|rfl
        · exact up (Gen.has _ (by simp))
        · exact up (Gen.has _ (by simp))
        · exact Gen.has _ (by simp)
      obtain ⟨r,m,n,w⟩:=rotate_tripod ij ik jk
      have ab:=free _ _ m n (spin_ne r (by intro x;cases x))
      have bc:=free _ _ n w (spin_ne r (by intro x;cases x))
      have ca:=free _ _ w m (spin_ne r (by intro x;cases x))
      exact spin_clean cp law bar cg b l h r ab bc ca
        (two_basis b (Gen.base _ _) fin ab (all _ m) (all _ n) (all _ w))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Sovereign.sky (e:Sovereign S θ) (a:Alive S θ) : Constellation S θ:=by
  by_cases haveOne:∃p,Dep S (θ p)
  · obtain ⟨p,h⟩:=haveOne
    exact ⟨p,fun i j k ij ik jk u v w=>e i j k ij ik jk
      (fun f=>a _ _ u f h) (fun f=>a _ _ v f h) (fun f=>a _ _ w f h)⟩
  exact ⟨.D,fun i j k ij ik jk _ _ _=>e i j k ij ik jk
    (fun f=>haveOne ⟨_,f⟩) (fun f=>haveOne ⟨_,f⟩) (fun f=>haveOne ⟨_,f⟩)⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem free_below (h:Below S T) (b:Free T s) : Free S s:=by
  induction b generalizing S with
  | nil=>exact .nil
  | cons a _ ih=>exact .cons (fun d=>a (d.lift h)) (ih (Gen.down h (List.Subset.refl _)))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Constellation.below (h:Constellation T θ) (i:Below S T) : Constellation S θ:=by
  obtain ⟨p,d⟩:=h
  exact ⟨p,fun a b c u v w x y z=>free_below i (d a b c u v w x y z)⟩

end
end Aperture101.Dial
