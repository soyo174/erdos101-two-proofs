import RillPort101
namespace Array101.Rill
open Array101.Sail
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tips (p:FrameGraph s t (point x y)) (k:Nat) :
    Ready s t (pick k .A) (pick k .B) (pick k .D) :=
  ⟨p.nd,designate p _,designate p _,designate p _,
    fun _ he _ hf => role_unique p (spin_ne k (by simp : Role.A≠.B)) he hf,
    fun _ he _ hf => role_unique p (spin_ne k (by simp : Role.A≠.D)) he hf,
    fun _ he _ hf => role_unique p (spin_ne k (by simp : Role.B≠.D)) he hf⟩

theorem ceiling (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (k:Nat) (R:K) (d:Nat):
    ∃M:Nat,∀{t l:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {s:List V} {A:Ultra} {J m:Nat},
      Tide A R J t x X Y W → l.Sublist t → 0<s.length →
      (∀i:Role,known s t (name i)) →
      Plot t (pick k .A) (pick k .B) (pick k .C) (pick k .D) x y w →
      Track s l (pick k .A) (pick k .B) (pick k .C) (pick k .D) x y w d m →
      burst s l (pick k .A) (pick k .B) (pick k .C) (pick k .D) x y w d m → m≤M:=by
  obtain ⟨n,h⟩:=consistent law bar cp (spin_ne k (by simp : Role.A≠.B)) R (bundle d)
  refine ⟨intake d*n,?_⟩
  intro t l x y w X Y W s A J m T sub sp knowns g z b
  obtain ⟨u,i,p,e,he,ss⟩:=z.sealed sp
  have lte (f) (hf:f∈u):w f=w e :=
    equal_point g.one g.two g.ab (sub.subset (i.subset hf)) (sub.subset (i.subset he))
      (ss _ hf).1 (ss _ hf).2
  have q (r:Role):(bank u (pick k r)).length≤toll (span d)*m:=by
    have r':cap s l (pick k r) x y w (w e)≤toll (span d)*m:=by
      obtain ⟨z₁,z₂,z₃,z₄⟩:=b e (i.subset he)
      cases r <;> assumption
    refine Nat.le_trans (bank_small (s:=staff s l (pick k r) x y w (w e)) ?_) r'
    intro f hf
    exact staff_in (fun _ z=>knowns _ _ (sub.subset z)) (i.subset hf) (lte _ hf)
  have a:(4*(toll (span d)*m))^2≤bundle d*u.length:=by
    unfold bundle
    rw [←Nat.mul_assoc,Nat.mul_pow (4*_)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ p) (Nat.le_of_eq (by grind))
  have e':FixedPair (spinRole k .A) (spinRole k .B) u x:=by
    intro f hf j hj
    exact ⟨congrArg Prod.fst ((ss _ hf).1.trans (ss _ hj).1.symm),
      congrArg Prod.fst ((ss _ hf).2.trans (ss _ hj).2.symm)⟩
  have v:=h (slim T (i.trans sub) q a) e'
  exact Nat.le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right m z.mp : m≤m^2)
    (Nat.le_trans p (Nat.mul_le_mul_left _ v))

theorem crown (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (k:Nat) (R:K) (d:Nat) (dp:0<d):
    ∃M:Nat,∀{t:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {A:Ultra} {H:Signal K} {I:Nat},
      Spray A R H d I t x y w X Y W → 0<t.length → price (span d)≤I →
      ∃s:List V, ∃l:List (Quad V),∃m:Nat,l.Sublist t ∧ m≤M ∧ s.Nodup ∧ 0<s.length ∧
        t.Nodup ∧ t.length≤s.length^2 ∧ (∀i:Role,known s t (name i)) ∧
        Track s l (pick k .A) (pick k .B) (pick k .C) (pick k .D) x y w d m := by
  obtain ⟨M,u⟩:=ceiling law bar cp k R d
  refine ⟨M,?_⟩
  intro t x y w X Y W A H I p tp big
  obtain ⟨n,s,r,den⟩:=Ultra.exists_at (tide p).real
  have cap:t.length≤s.length^2:=(sides r.gr).2.2
  have np:0<s.length:=by rw [Nat.pow_two] at cap;exact Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le tp cap)
  have h:=chart p k
  have g {i o:Role} (q:i≠o):wide t (pick k i) (pick k o) x:=
    gap_all p.sample.gap (spin_ne k q)
  have low (q):price (span d)*(block t w q).length≤s.length^2:=
    Nat.le_trans (Nat.mul_le_mul_right _ big) (Nat.le_trans (p.thin q) cap)
  rw [Nat.pow_two] at den
  obtain ⟨l,v,m,j,b⟩:=tight dp r.gr.nv np den (seats r.gr k) (tips r.gr k)
    h.one h.two h.three h.four (g (by simp)) (g (by simp)) (g (by simp))
    (g (by simp)) (g (by simp)) low
  exact ⟨s,l,m,v,u (tide p) v np (designate r.gr) h j b,r.gr.nv,np,r.gr.nd,cap,designate r.gr,j⟩

end
end Array101.Rill
#print axioms Array101.Rill.ceiling
#print axioms Array101.Rill.crown
