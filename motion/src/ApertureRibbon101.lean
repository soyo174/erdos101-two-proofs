import ApertureSparks101
/- A finite list of common decisions; different cuts may realize it along each of the two stars. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

def Informs (t:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K)
    (h:Nat) (L:List (Quad V→Prop)):=
  ∃N:List (Quad V→Prop), N.length≤h ∧
    (∀P∈N,∀e∈t,∀f∈t,q e=q f→P e→¬P f→(w e).1<(w f).1) ∧
    ∀e∈t,∀f∈t,q e=q f→together N e f→together L e f

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Informs.sub (p:Informs t q w h L) (g:v⊆t) : Informs v q w h L:=by
  obtain ⟨N,m,r,s⟩:=p
  exact ⟨N,m,fun _ z _ a _ b=>r _ z _ (g a) _ (g b),fun _ a _ b=>s _ (g a) _ (g b)⟩

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Informs.empty (t:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K) :
    Informs t q w 0 []:=by
  exact ⟨[],Nat.le_refl _,by simp,fun _ _ _ _ _ h=>h⟩

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Informs.secondary (p:Informs t q w h L₁) (o:Informs t q w k L₂)
    (g:∀e∈t,∀f∈t,q e=q f→together L₁ e f→together L₂ e f→together L e f):
    Informs t q w (h+k) L:=by
  obtain ⟨N,m,r,s⟩:=p
  obtain ⟨J,n,a,b⟩:=o
  refine ⟨N++J,by rw [List.length_append];omega,?_,?_⟩
  · intro P j
    rcases List.mem_append.mp j with i|i
    · exact r _ i
    · exact a _ i
  intro e i f j z d
  exact g _ i _ j z (s _ i _ j z (fun _ t=>d _ (List.mem_append_left _ t)))
    (b _ i _ j z (fun _ t=>d _ (List.mem_append_right _ t)))

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Informs.append (p:Informs t q w h L₁) (o:Informs t q w k L₂):
    Informs t q w (h+k) (L₁++L₂):=by
  apply p.secondary o
  intro _ _ _ _ _ a b P h
  exact (List.mem_append.mp h).elim (a P) (b P)

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inform_all (p:∀P∈L,Informs t q w h [P]):Informs t q w (h*L.length) L:=by
  induction L with
  | nil=>rw [List.length_nil,Nat.mul_zero];exact Informs.empty _ _ _
  | cons P L ih=>
    have a:=p P (by simp)
    have b:=ih (fun _ i=>p _ (List.mem_cons_of_mem _ i))
    simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm h,
      List.cons_append,List.nil_append] using a.append b

theorem classified (p:Informs t q w h L) (o:serial t w Z):
    ∃N:List (Quad V→Prop),N.length≤h ∧
      (∀P∈N,Ordered t q (ordinal t Z q) P) ∧
      ∀e∈t,∀f∈t,q e=q f→together N e f→together L e f:=by
  obtain ⟨N,m,r,s⟩:=p
  refine ⟨N,m,?_,s⟩
  intro P f i
  rcases o with a|a
  · left
    intro e he j hj l k p q
    exact Nat.le_of_lt (before he (l.trans k.symm)
      (a _ he _ hj (r _ f _ he _ hj (l.trans k.symm) p q)))
  right
  intro e he j hj l k p q
  exact Nat.le_of_lt (before he (l.trans k.symm)
    (a _ hj _ he (r _ f _ hj _ he (k.trans l.symm) (by grind) p)))

def keeper (t:List (Quad V)) (Z:Quad V→K×K)
    (m:Nat) (P Q:List (Quad V→Prop)) (e:Quad V) :=
  ¬damaged t Quad.a (ordinal t Z Quad.a) m P e ∧
  ¬damaged t Quad.b (ordinal t Z Quad.b) m Q e

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sheltered (g:FrameGraph s t (point x y)) (k:Nat)
    (c:Array101.Hol.Local.Clear t Quad.a (ordinal t Z Quad.a))
    (c':Array101.Hol.Local.Clear t Quad.b (ordinal t Z Quad.b))
    (p:∀P∈L₁,Ordered t Quad.a (ordinal t Z Quad.a) P)
    (p':∀P∈L₂,Ordered t Quad.b (ordinal t Z Quad.b) P)
    (u:L₁.length≤h) (v:L₂.length≤h)
    (d:s.length^2≤D*t.length) (n:4*D*h*(2*k+1)≤s.length) :
    s.length^2 ≤ (2*D)*(part t (keeper t Z k L₁ L₂)).length :=by
  let a:=damaged t Quad.a (ordinal t Z Quad.a) k L₁
  let b:=damaged t Quad.b (ordinal t Z Quad.b) k L₂
  have h₁:count t a ≤ h*(s.length*(2*k+1)) :=
    Nat.le_trans (damage_bill s k g.nd (fun e f=>(g.g.vertices e f).1) c p)
      (Nat.mul_le_mul_right _ u)
  have h₂:count t b ≤ h*(s.length*(2*k+1)) :=
    Nat.le_trans (damage_bill s k g.nd (fun e f=>(g.g.vertices e f).2.1) c' p')
      (Nat.mul_le_mul_right _ v)
  have h₃:t.length≤count t a+count t b+count t (keeper t Z k L₁ L₂):=by
    rw [count_total,count_total,count_total,←total_plus,←total_plus,← Nat.mul_one t.length,← total_flat]
    apply total_mono
    intro e _
    unfold yes keeper a b
    split <;> split <;> split <;> grind
  have h':=Nat.le_trans d (Nat.mul_le_mul_left D (Nat.le_trans h₃
    (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _)))
  have c₀:=Nat.mul_le_mul_right s.length n
  change _≤(2*D)*count t (keeper t Z k L₁ L₂)
  rw [Nat.pow_two] at h' ⊢
  grind

theorem enclosure (c:Cages V K) (g:FrameGraph s t (point x y)) (tn:ThinLines s (point x y))
    (b:Shines t x y Z) (n:s.length^2≤D*t.length) (d:0<D) (o:serial t w Z)
    (p:Informs t Quad.a w h L) (q:Informs t Quad.b w h L)
    (a:16≤m) (u:m≤s.length) (k:4*D*h*(2*(16*m)+1)≤s.length) :
    ∃(U:List V) (F:List (Quad V)), U.Sublist s ∧ F.Sublist t ∧
      FrameGraph U F (point x y) ∧ ThinLines U (point x y) ∧
      m^2≤24*(2*D)*U.length^2 ∧ U.length^2≤Day.cost D*F.length ∧
      ∀e∈F,∀f∈F,together L e f := by
  obtain ⟨cl,cr,hc⟩:=c.localize g tn b
  obtain ⟨L₁,la,pa,ia⟩:=classified p o
  obtain ⟨L₂,lb,pb,ib⟩:=classified q o
  have full:=sheltered g (16*m) cl cr pa pb la lb n k
  obtain ⟨U,G,us,ge,fr,th,lo,hi,oa,ob⟩:=hc List.filter_sublist full a u
  have sub:G.Sublist t:=ge.trans List.filter_sublist
  have pos:0<U.length^2:=Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) lo)
  have gp:0<G.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le pos hi)
  obtain ⟨F,fg,r,q⟩:=constancy fr gp
    (fun e w f w' a=>ia _ (sub.subset w) _ (sub.subset w') a
      (consistent (mem.mp (ge.subset w)).2.1 (sub.subset w') a (oa e w f w' a)))
    (fun e w f w' a=>ib _ (sub.subset w) _ (sub.subset w') a
      (consistent (mem.mp (ge.subset w)).2.2 (sub.subset w') a (ob e w f w' a)))
    hi (by omega)
  refine ⟨U,F,us,fg.trans sub,fr.restrict (List.Sublist.refl _) fg
    (fun _ i=>fr.g.vertices _ (fg.subset i)),th,lo,?_,q⟩
  exact Nat.le_trans hi (by rw [Day.cost,Nat.mul_assoc (6144*(2*D))];exact Nat.mul_le_mul_left _ r)

end
end Aperture101.Glint
