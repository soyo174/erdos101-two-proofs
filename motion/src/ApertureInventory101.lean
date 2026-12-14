import ApertureLens101
/- A single list-valued enumeration of all legal two-equation boxes. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}

def collected (L:Nat→List K) (n:Nat) : List K := (List.range (n+1)).flatMap L

variable {L:Nat→List K}

omit [Field K] in
theorem inventory (l:Listed S L) (h:S x) : ∃m,∀n:Nat,m≤n→x∈collected L n := by
  obtain ⟨m,p⟩:=l h
  exact ⟨m,fun n t=>List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),p⟩⟩

def doubleForms (f:Form K→Form K→Form K) (U:List (Form K)) :=
  U.flatMap fun p=>U.map (f p)

def equations (L:Nat→List K) : Nat→List (Form K)
  | 0=>[]
  | n+1=>
    let T:=equations L n
    (collected L n).map Form.lit ++ [.var .x,.var .y,.var .z] ++
      doubleForms Form.sub T ++ doubleForms Form.mul T

omit [Field K] in
theorem inventory_form (l:Listed S L) (h:Defined S P) :
    ∃m,∀n:Nat,m≤n→P∈equations L n := by
  induction P with
  | lit c=>
    obtain ⟨m,d⟩:=inventory l (x:=c) h
    refine ⟨m+1,?_⟩
    rintro (_|n) hm
    · omega
    rw [equations]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨_,d n (by omega),rfl⟩
  | var i=>
    refine ⟨1,?_⟩
    rintro (_|n) hm
    · omega
    rw [equations]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    cases i <;> simp
  | sub p q ih jh=>
    have s:Defined S p ∧ Defined S q:=h
    obtain ⟨a,t⟩:=ih s.1
    obtain ⟨b,w⟩:=jh s.2
    refine ⟨a+b+1,?_⟩
    rintro (_|n) hm
    · omega
    rw [equations]
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨_,t n (by omega),List.mem_map.mpr ⟨_,w n (by omega),rfl⟩⟩
  | mul p q ih jh=>
    have s:Defined S p ∧ Defined S q:=h
    obtain ⟨a,t⟩:=ih s.1
    obtain ⟨b,w⟩:=jh s.2
    refine ⟨a+b+1,?_⟩
    rintro (_|n) hm
    · omega
    rw [equations]
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨_,t n (by omega),List.mem_map.mpr ⟨_,w n (by omega),rfl⟩⟩

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {A:Ultra}
variable {r:K} {V:Type} {v:Role→K}
open Array101.Abel.Palette Array101.Hol.Physical Array101.Abel

def catalog (L:Nat→List K) (n:Nat) : List (Relation K) :=
  let M:=collected L n
  let T:=equations L n
  T.flatMap fun P=>T.flatMap fun Q=>
    M.flatMap fun a=>M.flatMap fun b=>M.flatMap fun c=>M.flatMap fun d=>
      M.map (realBox P Q a b c d)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem catalog_mem (l:Listed S L) (h:Defined S P) (w:Defined S Q)
    (sa:S a) (sb:S b) (sc:S c) (sd:S d) (sr:S r) :
    ∃n,realBox P Q a b c d r∈catalog L n := by
  obtain ⟨i,u⟩:=inventory_form l h
  obtain ⟨j,v⟩:=inventory_form l w
  obtain ⟨a₁,a₂⟩:=inventory l sa
  obtain ⟨b₁,b₂⟩:=inventory l sb
  obtain ⟨c₁,c₂⟩:=inventory l sc
  obtain ⟨d₁,d₂⟩:=inventory l sd
  obtain ⟨r₁,r₂⟩:=inventory l sr
  let n:=i+j+a₁+b₁+c₁+d₁+r₁
  refine ⟨n,List.mem_flatMap.mpr ⟨_,u n (by unfold n;omega),?_⟩⟩
  refine List.mem_flatMap.mpr ⟨_,v n (by unfold n;omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,a₂ n (by unfold n;omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,b₂ n (by unfold n;omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,c₂ n (by unfold n;omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,d₂ n (by unfold n;omega),?_⟩
  exact List.mem_map.mpr ⟨_,r₂ n (by unfold n;omega),rfl⟩

def escape (S:K→Prop) (v:Role→K) :=
  Free S [v .A,v .B] → Free S [v .B,v .C] → Free S [v .C,v .A] → Free S [v .C,v .D] →
    Dep (Gen S [v .A,v .B]) (v .C) → ¬ Dep (Gen S [v .C,v .D]) (v .A)

theorem escape_of_avoid (cp:Supremum K) (law:NoCode V K) (bar:Barrier V K) (cg:Cages V K)
    (s:Base S) (l:Listed S L) (a:avoidsEvery V (catalog L) v) : escape S v := by
  intro i j k w p q
  obtain ⟨P,Q,h,u,A,B,C,D,r,sa,sb,sc,sd,sr,m,n⟩:=lens cp law bar cg s i j k w p q
  obtain ⟨t,e⟩:=catalog_mem l h u sa sb sc sd sr
  exact a t _ e n m
end
end Aperture101.Sundial
