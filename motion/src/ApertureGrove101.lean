import ApertureGuard101
/- A dense, arbitrarily large true subwindow preserving every cut, at cost independent of the number of cuts. -/
namespace Aperture101.Day
open Lean.Grind Classical Meridian Germ Array101.Hol Array101.Hol.Local Array101.Hol.Physical
open CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
open Net (part mem cell dots Shines)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {V I J K:Type} {q:V} {e f u v:I} {n D m k r:Nat} 
    {s s':List V} {l l':List I} {a b:I→V} {rank:I→Nat} {P:I→Prop} {H:List (I→Prop)}

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra}
    {E F G:List (Quad V)} {e₁ e₂:Quad V} {x y:V→K} {Z:Quad V→K×K}
    {L:List (Quad V→Prop)} {T:Quad V→Prop}
    {p w α β δ ε R:K}

def cost (D:Nat) := 6144*(2*D)*starCost (6144*(2*D)) 2

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem constancy (g:FrameGraph s E (point x y)) (hn:0<E.length)
    (act:∀a∈E,∀b∈E,a.a=b.a→together L a b)
    (bct:∀a∈E,∀b∈E,a.b=b.b→together L a b)
    (d:s.length^2≤D*E.length) (p:0<D) :
    ∃F:List (Quad V),F.Sublist E ∧ E.length ≤ starCost D 2*F.length ∧
      ∀a∈F,∀b∈F,together L a b := by
  let test:=fun (i:V) e=>∃a∈E,a.a=i ∧ together L a e
  have w:∃i,E.length < starCost D 2 * count E (test i):=by
    apply Classical.byContradiction
    intro no
    rw [Nat.pow_two] at d
    have r:=star_bound (L:=test) (l:=.A) (q:=.B) (Q:=2) g (by intro e;cases e)
      (List.Sublist.refl E) (fun a e b f h=>⟨a,e,rfl,bct a e b f h⟩) d p
      (fun i=>Nat.le_of_not_gt fun z=>no ⟨i,z⟩)
    omega
  obtain ⟨i,p⟩:=w
  refine ⟨part E (test i),List.filter_sublist,Nat.le_of_lt p,?_⟩
  intro a h b l
  obtain ⟨_,u,j,e,f⟩:=mem.mp h
  obtain ⟨_,v,m,s,t⟩:=mem.mp l
  exact f.symm.trans ((act u j v m (e.trans s.symm)).trans t)

def orderedPair (E:List (Quad V)) (Z:Quad V→K×K) (L:List (Quad V→Prop)) :=
  (∀P∈L,Ordered E Quad.a (ordinal E Z Quad.a) P) ∧
  (∀P∈L,Ordered E Quad.b (ordinal E Z Quad.b) P)

theorem grove (c:Cages V K) (g:FrameGraph s E (point x y)) (h:ThinLines s (point x y))
    (b:Shines E x y Z) (n:s.length^2≤D*E.length) (d:0<D) (p:orderedPair E Z L)
    (a:16≤m) (u:m≤s.length) (t:4*D*L.length*(2*(16*m)+1)≤s.length) :
    ∃(U:List V) (F:List (Quad V)), U.Sublist s ∧ F.Sublist E ∧
      FrameGraph U F (point x y) ∧ ThinLines U (point x y) ∧
      m^2≤24*(2*D)*U.length^2 ∧ U.length^2≤cost D*F.length ∧
      ∀e∈F,∀f∈F,together L e f := by
  obtain ⟨cl,cr,hc⟩:=c.localize g h b
  have full:=stable_bill s (16*m) g.nd
    (fun e w=>(g.g.vertices e w).1) (fun e w=>(g.g.vertices e w).2.1) cl cr p.1 p.2 n t
  obtain ⟨U,G,us,ge,fr,th,lo,hi,oa,ob⟩:=hc List.filter_sublist full a u
  have sub:G.Sublist E:=ge.trans List.filter_sublist
  have pos:0<U.length^2:=Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) lo)
  have gp:0<G.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le pos hi)
  obtain ⟨F,fg,r,q⟩:=constancy fr gp
    (fun e w f w' a=>consistent (mem.mp (ge.subset w)).2.1 (sub.subset w') a (oa e w f w' a))
    (fun e w f w' a=>consistent (mem.mp (ge.subset w)).2.2 (sub.subset w') a (ob e w f w' a))
    hi (by omega)
  refine ⟨U,F,us,fg.trans sub,fr.restrict (List.Sublist.refl _) fg
    (fun _ i=>fr.g.vertices _ (fg.subset i)),th,lo,?_,q⟩
  exact Nat.le_trans hi (by rw [cost,Nat.mul_assoc (6144*(2*D))];exact Nat.mul_le_mul_left _ r)

end
end Aperture101.Day
