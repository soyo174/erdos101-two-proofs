import PaletteParcel101
import PalmMove101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
variable {E S : List V} {U L B : List (Quad V)} {G : Nat} {h : Quad V→K} {δ:K}
open Array101.OrderCut (Raw)
variable {I : Type} {a : I→Quad V} {pages:I→List (Quad V)}
  {F:List I} {M:Nat}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem support_raw (ar : Arena s t x y Z A H) (thin : ThinLines s (point x y))
    (l : P.Sublist t) : Raw (support s P) P x y Z (A:K) := by
  have m (e) (g:e∈P) (i) (h : attends e i) : i∈support s P :=
    mem.mpr ⟨incident_mem ar.graph (l.subset g) h,e,g,h⟩
  have sub : (support s P).Sublist s := List.filter_sublist
  refine ⟨ar.graph.restrict sub l (fun f h=>⟨m _ h _ (.inl rfl),m _ h _ (.inr (.inl rfl)),
    m _ h _ (.inr (.inr (.inl rfl))),m _ h _ (.inr (.inr (.inr rfl)))⟩),?_,
    (fun _ m=>ar.shines _ (l.subset m)),(fun _ m _ n=>ar.gap _ (l.subset m) _ (l.subset n)),
    (fun _ m=>ar.box _ (sub.subset m))⟩
  intro u p v q ne
  have a := thin _ (sub.subset p) _ (sub.subset q) ne
  unfold CapAD101.pop at *
  rw [Harvest.mtick] at a ⊢
  exact Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ sub)) a

theorem visit (ar : Arena s t x y Z A H) (d:P.Sublist t) (i:V) :
    (part P (fun f=>attends f i)).length ≤ (support s P).length := by
  let F := fun f:Quad V=>if f.a=i then f.b else f.a
  have hit (f) (m:f∈P) : attends f (F f) ∧ i≠F f := by
    have b := (ar.gap _ (d.subset m) _ (d.subset m)).1
    simp only [dots] at b
    unfold F attends
    grind
  apply fit (cell (d.nodup ar.graph.nd)) (f:=F)
  · intro f m
    have q := (mem.mp m).1
    exact mem.mpr ⟨incident_mem ar.graph (d.subset q) (hit _ q).1,_,q,(hit _ q).1⟩
  intro f m g n eq
  obtain ⟨u,h⟩ := mem.mp m
  obtain ⟨v,k⟩ := mem.mp n
  exact two_labels ar.graph ar.shines ar.gap (d.subset u) (d.subset v)
    h k (hit _ u).1 (eq.symm ▸ (hit _ v).1) (hit _ u).2

def present (pages:I→List (Quad V)) (i j:V) (l:I) := Used (pages l) i ∧ Used (pages l) j

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Pieces.pair_limit (cr : Crown s t U B x y Z h A H N k δ)
    (p:Pieces t Z B h δ F pages a M)
    (bi : i∈s) (u:Nat) (pu : 0<u) (angle : 1≤(u:K)*rad (x j-x i))
    (budget : 2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1) :
    (part F (present pages i j)).length≤strips A (flap A)*u*M := by
  let q := fun e=> residual x y Z e i ≤ (flap A:K)*(δ*h e) ∧
        residual x y Z e j ≤ (flap A:K)*(δ*h e)
  have hit (l) (m:l∈F) (r) (a' : Used (pages l) r) :
      residual x y Z (a l) r ≤ (flap A:K)*(δ*h (a l)) := by
    obtain ⟨f,n,v⟩ := a'
    exact (cr.collar _ (p.live _ m) _ ((p.sub _ m).subset n) (p.cover _ m _ n) _ v).2
  have fee := issued F B a (present pages i j) q M p.multiplicity
    (fun l m v=>⟨p.live _ m,hit _ m _ v.1,hit _ m _ v.2⟩)
  have cap := cr.aperture u pu budget _ bi j angle
    (part B q) (cell cr.clean) (fun _ m=>(mem.mp m).1) (fun _ m=>(mem.mp m).2)
  exact Nat.le_trans fee (Nat.mul_le_mul_right _ cap)

/-- A true, dense, single-child tile expansion. All estimates refer to
the original coordinates; the next determinant or angle test may be
selected after the tile decomposition. -/
structure Sample (E:List V) (P U B : List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (h:Quad V→K) (δ:K) (A G N n k m M : Nat)
    (badge:Quad V→I) (D:List (Quad V×I)) (page:Quad V×I→List (Quad V)) : Prop where
  clean : D.Nodup
  unique : ∀l∈D,∀j∈D,∀e,e∈page l → e∈page j → l=j
  single : ∀l∈D, ∀e∈page l, e∈U ∧ badge e=l.2
  center : ∀l∈D,l.1∈B
  small : ∀l∈D,∀f∈page l,ClosePair Z l.1 f (2*(δ*h l.1))
  geometry : ∀l∈D, Raw (support E (page l)) (page l) x y Z (A:K)
  dense : ∀l∈D,Meter.dense E n m (page l)
  rate : ∀l∈D, ∀i j:V,
    (part (page l) (fun f=>attends f i)).length*(part (page l) (fun f=>attends f j)).length
      ≤ n*n*(page l).length
  count : n*(k*k)*U.length ≤ n*(k*k)*mass D (fun l=>(page l).length) +
    (k*k)*(E.length*E.length*(strips A (flap A)*(9*M))) +
    (n*m*(9*M))*(toll2 A G N*P.length)
  angular : ∀i∈E,∀j,∀u:Nat,0<u → 1≤(u:K)*rad (x j-x i) →
    2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1 →
    (part D (present page i j)).length≤strips A (flap A)*u*(9*M)

theorem sample {q:Quad V→Point} {badge:Quad V→I} {pile:Point→List I} {r:Nat}
    (ar : Arena s t x y Z A H) (thin : ThinLines s (point x y))
    (c:Crown s t U B x y Z h A H N k δ) (ut : U.Sublist t)
    (bd : 2*(2+8*(A:K)*1)*(flap A:K)*δ≤1)
    (pm:0<r) (hk:k≤r) (cap : ∀p,(pile p).length≤M)
    (near : ∀e∈B,∀f∈U,ClosePair Z e f (2*(δ*h e)) → Near k (q e) (q f))
    (ticket : ∀f∈U, badge f∈pile (cellAt r (q f))) (n m:Nat) :
    ∃D:List (Quad V×I), ∃page:Quad V×I→List (Quad V),
      Sample s t U B x y Z h δ A H N n k m M badge D page := by
  obtain ⟨F,page,p⟩ := parcel c ut pm hk cap near ticket
  let D := part F (fun l=>dense s n m (page l))
  have sub : D.Sublist F := List.filter_sublist
  have cp := p.pieces
  refine ⟨D,page,sub.nodup p.clean,
    (fun _ h _ l=>p.unique _ (sub.subset h) _ (sub.subset l)),
    (fun _ h=>p.one _ (sub.subset h)),(fun _ h=>cp.live _ (sub.subset h)),
    (fun _ h=>cp.cover _ (sub.subset h)),
    (fun _ h=>support_raw ar thin (cp.sub _ (sub.subset h))),
    (fun _ h=>(mem.mp h).2),?_,cp.refine_size ar c bd ut p.partition n m,?_⟩
  · intro l g i j
    have d := cp.sub l (sub.subset g)
    exact Nat.le_trans (Nat.mul_le_mul (visit ar d _) (visit ar d _))
      (Nat.le_of_lt (mem.mp g).2.1)
  intro i hi j u pu gu bu
  exact Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ sub))
    (cp.pair_limit c hi u pu gu bu)

def radial (A : Nat) (δ:K) :=
  0<δ ∧ (flap A:K)*δ<1 ∧ 2*(2+8*(A:K)*1)*(flap A:K)*δ≤1

/-- Finite DF §§2,4a–b. The initial and sheetwise costs are independent
of sieve resolution and target k. Test every eligible sheet of the same
retained genuine row list, then choose disks for any requested subset. -/
theorem sampling (q:Raw s t x y Z (A:K)) (pa:0<A) (ph:0<H) :
    ∃T:List (Quad V), T.Sublist t ∧ H*(t.length-T.length) ≤ 2*(s.length*s.length) ∧
    (∀e∈T, AtMark s t x y Z (A:K) H e) ∧
    ∀P:List (Quad V), P.Sublist T → ∀e∈P,∀b:Nat,0<b →
    (∀f∈P, Near b (stamp s t x y (Z e)) (stamp s t x y (Z f))) →
    ∀G:Nat,0<G →
    ∃E:List V, E.Sublist s ∧ E.length≤budget A H*b ∧ Listens s E P x y Z ∧
      ∃L:List (Quad V), L.Sublist P ∧ G*(P.length-L.length) ≤ 4*(E.length*E.length) ∧
      ∀k:Nat,4<k → k≤E.length → ∃h:Quad V→K,
      ∀U:List (Quad V), U.Sublist L → ∀δ:K,radial A δ →
      ∀N:Nat,0<N → (A:K)≤δ*(N:K) →
        ∃B:List (Quad V), Crown E P U B x y Z h A G N k δ ∧
        ∀(I:Type) (badge:Quad V→I) (pile:Point→List I) (r M:Nat),
          k≤r → (∀p,(pile p).length≤M) →
          (∀f∈U,badge f∈pile (cellAt r (stamp s t x y (Z f)))) →
          ∀n m:Nat,∃D:List (Quad V×I),∃page:Quad V×I→List (Quad V),
            Sample E P U B x y Z h δ A G N n k m M badge D page := by
  have ar : Arena s t x y Z A H := ⟨q.gr,q.sh,q.gp,q.bx,pa,ph⟩
  let T := inside s t x y Z H
  have sub : T.Sublist t := List.filter_sublist
  have good' : ∀e∈T, AtMark s t x y Z (A:K) H e :=
    fun e m=>ar.top (mem.mp m).1 (mem.mp m).2
  refine ⟨T,sub,?_,good',?_⟩
  · have z := deleted q.gr Z H
    rw [Nat.mul_left_comm] at z
    have bal := balance t (good s t x y Z H)
    have eq : t.length-T.length = (part t fun e=>¬good s t x y Z H e).length := by
      unfold T inside
      omega
    rwa [eq]
  intro P p e ep b pb ne G pg
  obtain ⟨E,es,size,l,ar',th',L,lp,fee,g⟩ := installation ar q.th
    (fun f h=>good' _ (p.subset h)) (p.trans sub) ep pb ne G pg
  refine ⟨E,es,size,l,L,lp,fee,?_⟩
  intro k pk le
  obtain ⟨h,m⟩ := g _ pk le
  refine ⟨h,?_⟩
  intro U u δ rd N pn gn
  have w := u.trans lp
  obtain ⟨B,c,dist⟩ := m U u δ rd.1 rd.2.1 N pn gn
  refine ⟨B,c,?_⟩
  intro I badge pile r M kr cap ticket n m
  have z (e) (g : e∈B) : ClosePair Z e e (2*(δ*h e)) := by
    have v := OrderedRing.mul_pos rd.1 (c.edge _ g).2
    unfold ClosePair Box
    grind
  exact sample (q:=fun e=>stamp s t x y (Z e)) ar' th' c w rd.2.2 (by omega) kr cap
    (fun e g f t=>dist e g e (w.subset (c.sub g)) f (w.subset t) (z _ g)) ticket n m

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.sampling