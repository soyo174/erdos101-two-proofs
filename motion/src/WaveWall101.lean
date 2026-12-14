import WaveRoute101
namespace Array101.Wave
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

def full (p:V→Prop) (e:Quad V):=∀i:Role,p (name i e)
def link (p:V→Prop) (e:Quad V):=∃i j:Role,p (name i e) ∧ ¬p (name j e)

def Strong (s:List V) (t:List (Quad V)) (d:Nat):=
  ∀p:V→Prop,count s p*count s (fun i=>¬p i) ≤ d*count t (link p)

theorem sumParts {A:Type} (l:List A) (f g h:A→Prop) (test:∀e∈l,f e ∨ g e ∨ h e):
    l.length≤count l f+count l g+count l h:=by
  induction l with
  | nil=>simp
  | cons x xs ih=>
    have cov:=test x (by simp)
    have m:=ih (fun _ a=>test _ (List.mem_cons_of_mem x a))
    unfold count at m ⊢
    simp only [List.filter_cons,List.length_cons]
    grind

theorem gains (a b m n i j d k N:Nat) (l:a+b=n) (h:m≤i+j+k)
    (w:n*(n+N)≤2*d*m) (cut:d*k<a*b):
    a*(a+N)≤2*d*i ∨ b*(b+N)≤2*d*j:=by
  subst n
  have u:=Nat.mul_le_mul_left (2*d) h
  grind

theorem loss {a b n z:Nat} (l:a+b=n) (h:z<a*b) : 0<a ∧ a<n ∧ 0<b ∧ b<n:=by
  have p:0<a*b:=by omega
  have:=Nat.pos_of_mul_pos_left p
  have:=Nat.pos_of_mul_pos_right p
  omega

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem slice (r:Raw s t x y w R) (P:V→Prop):
    Raw (Hol.select s P) (Hol.select t (full P)) x y w R:=by
  have cut:(Hol.select s P).Sublist s:=List.filter_sublist
  have u:Safe s x y x:=⟨fun _ _ _ _ a=>a,fun _ _ _ _ _ _ a=>a⟩
  refine ⟨r.gr.restrict cut List.filter_sublist ?_,u.thin r.th r.gr.nv cut,
    fun _ h=>r.sh _ (select_in h).1,fun _ h _ g=>r.gp _ (select_in h).1 _ (select_in g).1,
    fun _ h=>r.bx _ (select_in h).1⟩
  intro e he
  obtain ⟨a,b,c,j⟩:=r.gr.g.vertices _ (select_in he).1
  have h:full P e:=(select_in he).2
  exact ⟨Abel.selected.mpr ⟨a,h .A⟩,Abel.selected.mpr ⟨b,h .B⟩,
    Abel.selected.mpr ⟨c,h .C⟩,Abel.selected.mpr ⟨j,h .D⟩⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem thick {s:List V} {t:List (Quad V)} (r:Raw s t x y w R) (p:0<s.length)
    (b:s.length*(s.length+N)≤2*d*t.length):
    ∃u:List V,u.Sublist s ∧ ∃F:List (Quad V),F.Sublist t ∧ Raw u F x y w R ∧
      0<u.length ∧ u.length*(u.length+N)≤2*d*F.length ∧ Strong u F d:=by
  by_cases a:Strong s t d
  · exact ⟨s,List.Sublist.refl _,t,List.Sublist.refl _,r,p,b,a⟩
  unfold Strong at a
  obtain ⟨P,hn⟩:=Classical.not_forall.mp a
  have cut:=Nat.lt_of_not_ge hn
  let Q:=fun i=>¬P i
  have out:=sumParts t (full P) (full Q) (link P) (by
    intro e _
    by_cases m:full P e
    · exact .inl m
    by_cases n:full Q e
    · exact .inr (.inl n)
    obtain ⟨i,h⟩:=Classical.not_forall.mp m
    obtain ⟨j,g⟩:=Classical.not_forall.mp n
    exact .inr (.inr ⟨j,i,Classical.byContradiction g,h⟩))
  obtain ⟨g₁,h₁,g₂,h₂⟩:=loss (Abel.cntSplit s P) cut
  rcases gains _ _ _ _ _ _ _ _ _ (Abel.cntSplit s P) out b cut with y₁|y₂
  · obtain ⟨u,m,F,l,v⟩:=thick (slice r P) g₁ y₁
    exact ⟨u,m.trans List.filter_sublist,F,l.trans List.filter_sublist,v⟩
  obtain ⟨u,m,F,l,v⟩:=thick (slice r Q) g₂ y₂
  exact ⟨u,m.trans List.filter_sublist,F,l.trans List.filter_sublist,v⟩
termination_by s.length
decreasing_by
  · exact h₁
  · exact h₂

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem strong (r:Raw s t x y w R) (p:0<s.length)
    (b:s.length^2≤d*t.length):
    ∃u:List V,u.Sublist s ∧ ∃F:List (Quad V),F.Sublist t ∧ Raw u F x y w R ∧
      s.length≤2*d*u.length ∧ u.length^2≤2*d*F.length ∧ Strong u F d:=by
  obtain ⟨u,su,F,sF,g,a,j,h⟩:=thick (N:=s.length) r p (d:=d) (by grind)
  refine ⟨u,su,F,sF,g,?_,?_,h⟩
  · have l:=Nat.le_trans j (Nat.mul_le_mul_left (2*d) (sides g.gr).2.2)
    exact Nat.le_of_mul_le_mul_left (show u.length*s.length≤u.length*(2*d*u.length) by grind) a
  grind

end
end Array101.Wave
#print axioms Array101.Wave.strong
