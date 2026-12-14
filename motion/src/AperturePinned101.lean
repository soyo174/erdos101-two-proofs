import ApertureMixed101
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]

open CapVal101 CapViewAD101 Variation Cofactor
open CapAD101 (Quad)
variable {s F : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {S : K → Prop} {e : Quad V}

def coeff (S : K→Prop) (t : List (Quad V)) (F : List V)
    (x : V → K) (Z : Quad V → K×K) (j : V×Bool) : Quad V ⊕ (V×Bool) → Bi S
| .inl e => if e ∈ pencil t j.1 then
    if j.2 then (Bi.r S).m (weight x j.1 e)
    else (Bi.l S).m (-(Z e).1) * (Bi.r S).m (weight x j.1 e)
  else 0
| .inr p => if p.1 ∈ F ∧ j=p then 1 else 0

theorem selected (S : K→Prop) (t : List (Quad V)) (F : List V)
    (x : V → K) (Z : Quad V → K×K) :
    (fun j i => (Bi.diagonal S).m (coeff S t F x Z j i)) = slopeRow t F x Z := by
  funext j i
  rcases i with e|p
  · simp only [coeff,slopeRow]
    by_cases h : e ∈ pencil t j.1
    · simp only [if_pos h,Cofactor.coord,normal]
      by_cases b : j.2=true
      · simp only [if_pos b,Bi.dr]
      · simp only [if_neg b,(Bi.diagonal S).mul,Bi.dl,Bi.dr]
    · simp only [if_neg h,(Bi.diagonal S).zero]
  · simp only [coeff,slopeRow]
    by_cases h : p.1 ∈ F ∧ j=p
    · simp only [if_pos h,(Bi.diagonal S).one]
    · simp only [if_neg h,(Bi.diagonal S).zero]

theorem written (g : FrameGraph s t (point x y)) (j : V×Bool)
    (u : Quad V ⊕ (V×Bool)) : Pack S (1::s.map x) (coeff S t F x Z j u) := by
  rcases u with e|p
  · simp only [coeff]
    by_cases h : e∈pencil t j.1
    · have atx i (hi : attends e i) : Pack S (1::s.map x) ((Bi.r S).m (x i)) :=
        .atom (List.mem_cons.mpr (.inr
          (List.mem_map.mpr ⟨i,incident_mem g (Net.mem.mp h).1 hi,rfl⟩)))
      have a := atx e.a (by simp [attends])
      have b := atx e.b (by simp [attends])
      have c := atx e.c (by simp [attends])
      have d := atx e.d (by simp [attends])
      have w : Pack S (1::s.map x) ((Bi.r S).m (weight x j.1 e)) := by
        by_cases ha : j.1=e.a
        · simp only [weight,if_pos ha,(Bi.r S).sub];exact c.sub b
        by_cases hb : j.1=e.b
        · simp only [weight,if_neg ha,if_pos hb,(Bi.r S).sub];exact a.sub d
        by_cases hc : j.1=e.c
        · simp only [weight,if_neg ha,if_neg hb,if_pos hc,(Bi.r S).sub];exact d.sub a
        · simp only [weight,if_neg ha,if_neg hb,if_neg hc,(Bi.r S).sub];exact b.sub c
      simp only [if_pos h]
      split
      · exact w
      · exact w.smul _
    · simp only [if_neg h];exact .zero
  · simp only [coeff]
    split
    · rw [←(Bi.r S).one]
      exact .atom (by simp)
    · exact .zero

def arg (x y : V → K) (j : V×Bool) := Cofactor.coord (x j.1,y j.1) j.2

def del (S : K→Prop) (a : K) := (Bi.r S).m a-(Bi.l S).m a

def innerTerm (S : K→Prop) (x y : V → K) (Z : Quad V → K×K) (e : Quad V) (i : V) :=
  (Bi.r S).m (weight x i e) * (del S (y i) - (Bi.l S).m ((Z e).1)*del S (x i))

theorem contract (s : List V) (e : Quad V) :
    (Mix.tot (columns s) fun j => del S (arg x y j)*coeff S t F x Z j (.inl e)) =
    Mix.tot (ends s (pencil t) e) (innerTerm S x y Z e) := by
  induction s with
  | nil => rfl
  | cons i s h =>
    simp only [columns,Mix.tc,h]
    by_cases he : e ∈ pencil t i
    · rw [show ends (i::s) (pencil t) e=i::ends s (pencil t) e by
        simp [ends,Net.part,he],Mix.tc]
      have z (d : K) : (Bi.l S).m (-d)= -(Bi.l S).m d := by
        rw [show -d=0-d by grind,(Bi.l S).sub,(Bi.l S).zero];grind
      simp only [coeff,if_pos he,arg,Cofactor.coord,innerTerm]
      rw [z];grind
    · rw [show ends (i::s) (pencil t) e=ends s (pencil t) e by
        simp [ends,Net.part,he]]
      simp only [coeff,if_neg he];grind

theorem interchange {r : List V} (p : s.Perm r) (f : V → Bi S) :
    Mix.tot s f = Mix.tot r f := by
  induction p with
  | nil => rfl
  | cons _ _ h => rw [Mix.tc,Mix.tc,h]
  | swap => simp only [Mix.tc];grind
  | trans _ _ h h' => rw [h,h']


theorem kr (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (fix : ∀ i∈F, S (x i) ∧ S (y i)) (u : Quad V ⊕ (V×Bool)) :
    (Mix.tot (columns s) fun j => del S (arg x y j)*coeff S t F x Z j u) = 0 := by
  rcases u with e|p
  · rw [contract]
    by_cases he : e∈t
    · rw [interchange (line_perm g he)]
      have dv i (hi : attends e i) :
          innerTerm S x y Z e i = (Bi.r S).m (weight x i e) *
            (del S (Z e).1 * (Bi.r S).m (x i) + del S (Z e).2) := by
        unfold innerTerm del
        rw [sh e he i hi,(Bi.r S).add,(Bi.l S).add,(Bi.l S).mul,(Bi.r S).mul];grind
      have nd := g.g.properE e he
      simp only [CapAD101.proper,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
        _root_.not_or,List.nodup_nil,and_true] at nd
      simp only [Mix.tc,Mix.tn]
      rw [dv _ (show attends e e.a by simp [attends]),dv _ (show attends e e.b by simp [attends]),
        dv _ (show attends e e.c by simp [attends]),dv _ (show attends e e.d by simp [attends])]
      unfold weight
      rw [if_pos (Eq.refl e.a),if_pos (Eq.refl e.b),if_pos (Eq.refl e.c)]
      simp only [if_neg (show e.b ≠ e.a by grind),if_neg (show e.c ≠ e.a by grind),
        if_neg (show e.c ≠ e.b by grind),if_neg (show e.d ≠ e.a by grind),
        if_neg (show e.d ≠ e.b by grind),if_neg (show e.d ≠ e.c by grind),(Bi.r S).sub]
      grind
    · rw [no_line _ he,Mix.tn]
  · rw [Mix.same (s:=columns s) (g:=fun _ => 0) ?_,Mix.const,Semiring.mul_zero]
    intro j _
    simp only [coeff]
    split
    · rename_i h
      have b : S (arg x y j) := by
        rw [h.2]
        unfold arg Cofactor.coord
        split
        · exact (fix _ h.1).2
        · exact (fix _ h.1).1
      have w : (Bi.l S).m (arg x y j)=(Bi.r S).m (arg x y j) := Bi.cross _ b
      unfold del;rw [w];grind
    · exact Semiring.mul_zero _

/-- A single realization, not a finite roster of candidate embeddings. The field
of all coordinates over any subfield containing the anchor coordinates is in
a linear span of the stated cardinality. In particular, this forbids even
a single transcendental-coordinate deformation fixing those anchors. -/
theorem pinned (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sub : F ⊆ s) (pi : Pins s (pencil t) (normal x Z) F)
    (B : Base S) (fix : ∀ i∈F, S (x i) ∧ S (y i)) :
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (x j) ∧ U (y j)) ∧
    ∃ b : List K, b.length=(s.length+1)^(2*s.length) ∧ ∀ z, U z → Span S b z := by
  have d : Resolves (columns s) (fun j i => (Bi.diagonal S).m (coeff S t F x Z j i)) := by
    rw [selected]
    exact matrix g.nv sub pi
  obtain ⟨U,u,v,w,b,h,k⟩ := Mix.bounded _ B (column_nd g.nv) (arg x y) d
    (fun j _ => written g j) (kr g sh fix)
  refine ⟨U,u,v,fun i m => ⟨w (i,false) ((column_mem _).mpr m),w (i,true) ((column_mem _).mpr m)⟩,
    b,?_,k⟩
  simpa only [column_len,List.length_cons,List.length_map] using h


def Anchored (s : List V) (t : List (Quad V)) (x y : V → K) (Z : Quad V → K×K)
    (F : List V) :=
  ∀ S : K → Prop, Base S → (∀ i∈F, S (x i) ∧ S (y i)) →
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (x j) ∧ U (y j)) ∧
      (∀ e∈t, U (Z e).1 ∧ U (Z e).2) ∧
      ∃ b : List K, b.length=(s.length+1)^(2*s.length) ∧ ∀ z, U z → Span S b z

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem anchored (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sub : F ⊆ s) (pi : Pins s (pencil t) (normal x Z) F) (sep : Gap Net.dots t x) :
    Anchored s t x y Z F := by
  intro S B fix
  obtain ⟨U,u,b,p,k⟩ := pinned g sh sub pi B fix
  refine ⟨U,u,b,p,?_,k⟩
  intro e he
  have a : attends e e.a := by simp [attends]
  have c : attends e e.b := by simp [attends]
  obtain ⟨x₁,y₁⟩ := p _ (incident_mem g he a)
  obtain ⟨x₂,y₂⟩ := p _ (incident_mem g he c)
  have m := (order sep he).1
  have nz : x e.b - x e.a ≠ 0 := by grind
  have k₁ := sh e he e.a a
  have k₂ := sh e he e.b c
  have slope : U (Z e).1 := by
    have sym := u.mul (u.sub y₂ y₁) (u.inv (u.sub x₂ x₁) nz)
    rwa [show (y e.b-y e.a)*(x e.b-x e.a)⁻¹=(Z e).1 by grind] at sym
  have res := u.sub y₁ (u.mul slope x₁)
  rw [show y e.a-(Z e).1*x e.a=(Z e).2 by grind] at res
  exact ⟨slope,res⟩

/-- The actual separated finite model, including marked coordinates, after
pruning and taking at most 4096B anchors. No auxiliary realization required. -/
theorem arithmetic_core {B : Nat} (cp : Supremum K) (p : 0 < B) (large : 4*B ≤ s.length)
    (big : s.length^2 ≤ B*t.length) (g : FrameGraph s t (point x y))
    (thin : ThinLines s (point x y)) (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) :
    ∃ r : List V, ∃ m : List (Quad V), ∃ F : List V, r.Sublist s ∧ m.Sublist t ∧
      FrameGraph r m (point x y) ∧ ThinLines r (point x y) ∧
      Net.Shines m x y Z ∧ Gap Net.dots m x ∧ s.length^2 ≤ 2*B*m.length ∧
      (∀ i ∈ r, 2*(s.length/(4*B)) ≤ (pencil m i).length) ∧
      F ⊆ r ∧ F.length ≤ 4096*B ∧ Pins r (pencil m) (normal x Z) F ∧ Anchored r m x y Z F := by
  obtain ⟨r,m,hr,hm,k,d,f,gap,pos,fit,size,deg⟩ := cut p large big g thin sh sep
  obtain ⟨F,sub,lim,pin⟩ := (mesh_of k f gap deg).pins pos cp (Nat.le_trans hr.length_le fit)
  exact ⟨r,m,F,hr,hm,k,d,f,gap,size,deg,sub,lim,pin,anchored k f sub pin gap⟩


/-- Combined original-input implication. The count parameter n is the size
before the last pruning; it bounds the number of labels from above, and
controls both retained mark count and incidence multiplicity from below. -/
theorem from_inputs {E : Type} (cp : Supremum K) (h : Net.Inputs V E K) :
    ∃ B A : Nat, 0<B ∧ 0<A ∧ ∀ m:Nat, ∃ n:Nat, ∃ r : List V, ∃ u : List (Quad V),
    ∃ F:List V, ∃ x y:V→K, ∃ Z : Quad V→K×K,
      m ≤ n ∧ r.length ≤ n ∧ n^2 ≤ 2*B*u.length ∧
      FrameGraph r u (point x y) ∧ ThinLines r (point x y) ∧
      Net.Shines u x y Z ∧ Gap Net.dots u x ∧ (∀ i∈r, Box (A:K) (x i)) ∧
      (∀ i ∈ r, 2*(n/(4*B)) ≤ (pencil u i).length) ∧
      F ⊆ r ∧ F.length ≤ 4096*B ∧ Pins r (pencil u) (normal x Z) F ∧ Anchored r u x y Z F := by
  obtain ⟨B,A,b,a,step⟩ := Net.infinitely_many h
  refine ⟨B,A,b,a,?_⟩
  intro m
  obtain ⟨s,t,x,y,Z,ms,big,g,thin,sh,sep,box⟩ := step (m+4*B)
  obtain ⟨r,u,F,hr,_,g',thin',sh',sep',size,dep,sub,lim,pin,anc⟩ :=
    arithmetic_core cp b (by omega) big g thin sh sep
  exact ⟨s.length,r,u,F,x,y,Z,by omega,hr.length_le,size,g',thin',sh',sep',
    fun i mi => box i (hr.subset mi),dep,sub,lim,pin,anc⟩

end
end Aperture101.Trace
