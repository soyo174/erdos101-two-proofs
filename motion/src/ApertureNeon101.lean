import ApertureHood101
/- Crossing a coefficient field: an exceptional rational line, or a strict extension-degree drop. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Bird (Travel still)
open Array101.Wave (Strong)
variable {t₁:List (Quad V)} {D₀:Diff T} {J₀:Nat} {M:Motor K}

open Array101.Wave (link)
open Array101.Glass (wide)
open Array101.Abel (charge)
open Array101.Lark (rent)
variable {p q:V} {f':Quad V} {o:Role}

def registered (T:K→Prop) (Z:Quad V→K×K) (e:Quad V):= T (Z e).1 ∧ T (Z e).2

theorem registered_of (r:Raw s t g h w' R) (b:Base T) (he:e'∈t)
    (w:wide (Fasten T g h) e'):registered T w' e':=by
  obtain ⟨i,j,ne,u,v⟩:=w
  have d:=gap_apart r.gp he ne
  exact decoded b (x:=g (name i e')) (y:=g (name j e')) (by grind) u.1 v.1
    ((r.sh _ he _ (chosen i _)) ▸ u.2) ((r.sh _ he _ (chosen j _)) ▸ v.2)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem intersect_of (r:Raw s t g h w' R) (b:Base T) (he:e'∈t) (hf:f'∈t)
    (p₁:attends e' p) (p₂:attends f' p) (q:registered T w' e') (v:registered T w' f')
    (ne:e'≠f'):Fasten T g h p:=by
  have z: (w' e').1-(w' f').1≠0 :=by
    intro a
    exact ne (Variation.equal_gradient r.gr r.sh he hf p₁ p₂ (by grind))
  have a:=r.sh _ he _ p₁
  have c:=r.sh _ hf _ p₂
  have x:T (g p):=by
    have e:=Field.inv_mul_cancel z
    have k:(w' e').1*g p-(w' f').1*g p=(w' f').2-(w' e').2:=by grind
    have m:g p=((w' e').1-(w' f').1)⁻¹*((w' f').2-(w' e').2):=by grind
    rw [m]
    exact b.mul (b.inv (b.sub q.1 v.1) z) (b.sub v.2 q.2)
  exact ⟨x,by rw [a];exact b.add (b.mul q.1 x) q.2⟩

theorem outsiders (r:Raw s t g h w' R) (b:Base T) (a:Strong s t D)
    (n:2≤s.length) (m:p∈s) (j:¬Fasten T g h p):
    s.length≤4*D*count s (fun i=>¬Fasten T g h i):=by
  apply Nat.le_of_not_lt
  intro v
  obtain ⟨e,l,h₁,y,f,o,h₂,z,ne⟩:=Array101.Lark.twice r a n m j v
  exact j (intersect_of r b l o h₁ h₂ (registered_of r b l y) (registered_of r b o z) ne)

def fall (T:K→Prop) (g h:V→K) (k:Nat) (p q:V):=
  tariff (Gen T [g p,h p]) [g q,h q] k < tariff T [g q,h q] k

def stepDown (T:K→Prop) (g h:V→K) (k:Nat) (e:Quad V):=
  ∃p q:V,p≠q ∧ attends e p ∧ attends e q ∧ fall T g h k p q

theorem decode_wide (r:Raw s t g h w' R) (he:e'∈t)
    (w:Fasten T g h (name i' e')) (j:o≠i') :
    registered (Gen T [g (name o e'),h (name o e')]) w' e':=by
  apply registered_of r (Gen.base _ _) he
  exact ⟨o,i',j,⟨Gen.has _ (by simp),Gen.has _ (by simp)⟩,
    Gen.sub _ _ w.1,Gen.sub _ _ w.2⟩

theorem unpaid (r:Raw s t g h w' R) (b:Base T) (he:e'∈t)
    (m:link (Fasten T g h) e') (d₀:¬registered T w' e')
    (paid:∀p∈s,Budget T (Gen T [g p,h p]) k):stepDown T g h k e':=by
  obtain ⟨i,j,u,v⟩:=m
  have ij:j≠i:=fun h=>v (h.symm ▸ u)
  obtain ⟨o,oi,oj⟩:∃o:Role,o≠i∧o≠j:=by
    have ab:Role.A≠.B:=by simp
    have ac:Role.A≠.C:=by simp
    have bc:Role.B≠.C:=by simp
    by_cases a:i=.A ∨ j=.A
    · by_cases c:i=.B ∨ j=.B
      · exact ⟨.C,by grind⟩
      exact ⟨.B,by grind⟩
    exact ⟨.A,by grind⟩
  have x:=decode_wide r he u oi
  have y:=decode_wide r he u ij
  refine ⟨_,_,role_distinct (r.gr.g.properE _ he) oj,chosen o _,chosen j _,?_⟩
  have p:=paid _ (designate r.gr j _ he)
  by_cases a:T (w' e').1
  · exact tariff_cut b (Gen.base _ _) (Gen.sub _ _) p y.2 x.2 (fun z=>d₀ ⟨a,z⟩)
  exact tariff_cut b (Gen.base _ _) (Gen.sub _ _) p y.1 x.1 a

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rational_loss (r:Raw s t g h w' R) (b:Base T) (sl:t₁.Sublist t)
    (h₀:∀e∈t₁,link (Fasten T g h) e):
    count t₁ (registered T w') ≤ s.length:=by
  let l:=Array101.Hol.select t₁ (registered T w')
  have a(e:Quad V):∃p:V,e∈l→attends e p ∧ ¬Fasten T g h p:=by
    by_cases z:e∈l
    · obtain ⟨_,i,_,f⟩:=h₀ e (select_in z).1
      exact ⟨_,fun _=>⟨chosen i _,f⟩⟩
    exact ⟨e.a,fun i=>(z i).elim⟩
  let F:=fun e=>(a e).choose
  have c(e)(he:e∈l):attends e (F e) ∧ ¬Fasten T g h (F e):=(a e).choose_spec he
  have j:l.Sublist t:=List.filter_sublist.trans sl
  change l.length≤_
  refine charge (f:=F) (r.gr.nd.sublist j)
    (fun _ h=>incident_mem r.gr (j.subset h) (c _ h).1) ?_
  intro e he f hf eq
  exact Classical.byContradiction (fun n=>(c _ he).2 (intersect_of r b (j.subset he)
    (j.subset hf) (c _ he).1 (eq.symm ▸ (c _ hf).1) (select_in he).2 (select_in hf).2 n))

theorem cheaper_rows (r:Raw s t g h w' R)
    (v:∀p∈s,N*count s (fall T g h k p)≤s.length):
    N*count t (stepDown T g h k)≤s.length*s.length:=by
  let l:=Array101.Hol.select t (stepDown T g h k)
  have l₀:l.Sublist t:=List.filter_sublist
  have a(e:Quad V):∃w:V×V,e∈l→w.1≠w.2 ∧ attends e w.1 ∧ attends e w.2 ∧
      fall T g h k w.1 w.2:=by
    by_cases z:e∈l
    · obtain ⟨p,q,u⟩:=(select_in z).2
      exact ⟨(p,q),fun _=>u⟩
    exact ⟨(e.a,e.b),fun i=>(z i).elim⟩
  let f:=fun e=>(a e).choose.1
  let j:=fun e=>(a e).choose.2
  have c(e)(he:e∈l):f e≠j e ∧ attends e (f e) ∧ attends e (j e) ∧ fall T g h k (f e) (j e):=
    (a e).choose_spec he
  have z:=Array101.OrderCut.complete (s:=s) (z:=f) l
    (fun _ h=>incident_mem r.gr (l₀.subset h) (c _ h).2.1)
  apply Nat.le_trans (Nat.mul_le_mul_left N z)
  rw [←total_const]
  apply total_le
  intro p hp
  let L:=Array101.OrderCut.block l f p
  have sl:L.Sublist t:=Array101.OrderCut.sub.trans l₀
  refine Nat.le_trans (Nat.mul_le_mul_left _ (charge (m:=Array101.Hol.select s (fall T g h k p))
    (f:=j) (r.gr.nd.sublist sl) ?_ ?_)) (v p hp)
  · intro e u
    have t₀:=c _ (select_in u).1
    exact Array101.Abel.selected.mpr ⟨incident_mem r.gr (sl.subset u) t₀.2.2.1,
      (select_in u).2 ▸ t₀.2.2.2⟩
  intro e u z w eq
  have x:=c _ (select_in u).1
  have y:=c _ (select_in w).1
  have e0:f e=f z:=(select_in u).2.trans (select_in w).2.symm
  exact Variation.two_labels r.gr r.sh r.gp (sl.subset u) (sl.subset w)
    x.2.1 (e0.symm ▸ y.2.1) x.2.2.1 (eq.symm ▸ y.2.2.1) x.1

theorem enough_fall (r:Raw s t g h w' R) (b:Base T) (a:Strong s t D)
    (n:2≤s.length) (big:rent D B≤s.length)
    (many:s.length≤B*count s (Fasten T g h))
    (paid:∀p∈s,Budget T (Gen T [g p,h p]) k)
    (unk:∃p∈s,¬Fasten T g h p):
    ∃p∈s,s.length≤rent D B*count s (fall T g h k p):=by
  obtain ⟨q,hq,u⟩:=unk
  let P:=Fasten T g h
  have e:s.length*s.length≤4*D*D*B*count t (link P):=by
    have x:=Nat.mul_le_mul many (outsiders r b a n hq u)
    have j:=Nat.mul_le_mul_left (4*D*B) (a P)
    change s.length*s.length≤B*count s P*(4*D*count s (fun p=>¬P p)) at x
    grind
  apply Classical.byContradiction
  intro no
  have z:=cheaper_rows (N:=rent D B) (k:=k) (T:=T) r
    (fun p hp=>Nat.le_of_not_lt (fun t=>no ⟨p,hp,Nat.le_of_lt t⟩))
  let l:=Array101.Hol.select t (link P)
  have sl:l.Sublist t:=List.filter_sublist
  have y:=rational_loss r b sl (fun _ h=>(select_in h).2)
  have d:=Array101.Abel.cntSplit l (registered T w')
  have g₀ : count l (fun e=>¬registered T w' e) ≤ count t (stepDown T g h k):=
    Nat.le_trans (count_mono l (q:=stepDown T g h k)
      (fun e h m=>unpaid r b (sl.subset h) (select_in h).2 m paid)) (sl.filter _).length_le
  apply Array101.Lark.any_drop (y:=0) big (by omega) e _ (by omega) z
  change l.length≤_
  omega

end
end Aperture101.Motion
