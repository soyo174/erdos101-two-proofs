import PaletteDistricts101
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
open Array101.OrderCut (Raw)
variable {E:List V} {L T U B:List (Quad V)} {H₀ G r k' M : Nat}
    {δ:K} {h : Quad V→K} {c : Quad V→Point} {piles:Point→List (Piece V)}

/-- One retained nonempty page is certified to belong to a genuine
strong district. Its vertices are among the original ambient listeners. -/
structure Active (s E:List V) (t P row:List (Quad V)) (x y:V→K)
    (Z:Quad V→K×K) (A G k r:Nat) (piece:Piece V) : Prop where
  raw : Raw piece.1 piece.2 x y Z (A:K)
  strong : Array101.Wave.Strong piece.1 piece.2 G
  labels : piece.1 ⊆ E
  used : ∀i∈piece.1, Used piece.2 i
  marks : piece.2.Sublist P
  enough : k≤piece.1.length
  many : k≤(support E piece.2).length
  extra : 0<row.length
  inside : row ⊆ piece.2
  near : ∀f∈piece.2,∀z∈piece.2,Near r (stamp s t x y (Z f)) (stamp s t x y (Z z))

theorem attach (q:Raw s t x y Z (A:K)) (v:Listens s E P x y Z) (pt:P.Sublist t)
    (regions:Districts s P (zone s t x y Z r) x y Z A H H₀ k' r piles)
    (pr:0<r) (kl:k≤k') {event:Piece V→Prop} {badge:Quad V→Piece V}
    (valid:∀e∈U,badge e∈piles (zone s t x y Z r e) ∧ e∈(badge e).2 ∧ event (badge e))
    {D:List (Quad V×Piece V)} {page:Quad V×Piece V→List (Quad V)}
    (p:Sample E P U B x y Z h δ A G N n k m M badge D page) (mp:0<m) :
    ∀l∈D,event l.2 ∧ Active s E t P (page l) x y Z A H₀ k r l.2 := by
  intro l ml
  have a := Nat.lt_of_lt_of_le mp (p.dense _ ml).2
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp a)
  obtain ⟨u,b⟩ := p.single _ ml _ hf
  have hit := valid f u
  rw [b] at hit
  have z := regions.cut (zone s t x y Z r f)
  have j := hit.1
  have raw := z.clean _ j
  have use := z.active _ j
  have rows := (z.guests _ j).2
  have sub : l.2.2.Sublist P := rows.trans List.filter_sublist
  have labels (i:V) (m:i∈l.2.1) : i∈E := by
    obtain ⟨g,d,ip⟩ := use.2 i m
    have gp := sub.subset d
    apply v _ gp _ gp _ (incident_mem q.gr (pt.subset gp) ip)
    have eq := q.sh _ (pt.subset gp) _ ip
    unfold Radar.meets Radar.val
    grind
  have len := Nat.le_trans kl (Nat.le_of_lt use.1)
  refine ⟨hit.2.2,raw.1,raw.2,(fun _=>labels _),use.2,sub,len,?_,a,?_,?_⟩
  · apply Nat.le_trans len
    apply raw.1.gr.nv.length_le_of_subset
    intro i m
    exact mem.mpr ⟨labels _ m,use.2 _ m⟩
  · intro g m
    obtain ⟨ug,bg⟩ := p.single _ ml _ m
    rw [←bg]
    exact (valid g ug).2.1
  intro g m l d
  have e := (mem.mp (rows.subset m)).2
  have b := (mem.mp (rows.subset d)).2
  exact slot_diameter r pr (e.trans b.symm)

/-- From the original marked table. The sheet, mesh, retained-event
predicate, target angle precision and page parameters are chosen in
that order. In particular no event needs to have been fixed at the
time of the two independent star cleanings. -/
theorem facets (q:Raw s t x y Z (A:K)) (pa:0<A) (ph:0<H) :
    ∃T:List (Quad V), T.Sublist t ∧ H*(t.length-T.length) ≤ 2*(s.length*s.length) ∧
    (∀e∈T, AtMark s t x y Z (A:K) H e) ∧
    ∀P:List (Quad V), P.Sublist T → P≠[] → ∀b:Nat,0<b →
    (∀e∈P,∀f∈P,Near b (stamp s t x y (Z e)) (stamp s t x y (Z f))) →
    ∀G:Nat,0<G →
    ∃E:List V, E.Sublist s ∧ E.length≤budget A H*b ∧ Listens s E P x y Z ∧
      ∃L:List (Quad V), L.Sublist P ∧ G*(P.length-L.length) ≤ 4*(E.length*E.length) ∧
      ∀r H₀ k':Nat,0<r → 0<k' →
      let c := zone s t x y Z r
      let M := budget A H*r/(k'+1)
      ∃piles, Districts s P c x y Z A H H₀ k' r piles ∧
        2*H₀*P.length ≤ 2*H₀*(stock P c piles (fun _=>True)).length +
          ((b/r+2)*(b/r+2))*((budget A H*r)*(budget A H*r)+2*H₀*k'*(budget A H*r)) ∧
        ∀k:Nat,4<k → k≤E.length → k≤k' → k≤r → ∃h:Quad V→K,
          ∀event:Piece V→Prop,
          let U := stock L c piles event
          (stock P c piles event).length ≤ U.length+(P.length-L.length) ∧
          ∀δ:K,radial A δ → ∀N:Nat,0<N → (A:K)≤δ*(N:K) →
          ∃B:List (Quad V),Crown E P U B x y Z h A G N k δ ∧
            ∀n m:Nat,0<m →
            ∃badge:Quad V→Piece V,∃D:List (Quad V×Piece V),∃page:Quad V×Piece V→List (Quad V),
              Sample E P U B x y Z h δ A G N n k m M badge D page ∧
              ∀l∈D, event l.2 ∧ Active s E t P (page l) x y Z A H₀ k r l.2 := by
  obtain ⟨T,sub,pay,ok,j⟩ := sampling q pa ph
  refine ⟨T,sub,pay,ok,?_⟩
  intro P pt nz b pb near G g
  obtain ⟨e,ep⟩ := List.exists_mem_of_ne_nil _ nz
  obtain ⟨E,es,cap,hear,L,lp,fee,o⟩ := j P pt e ep b pb (near _ ep) G g
  refine ⟨E,es,cap,hear,L,lp,fee,?_⟩
  intro r H₀ k' pr pk' c M
  obtain ⟨piles,regions⟩ := districts q pa (pt.trans sub)
    (fun _ h=>ok _ (pt.subset h)) r pr H₀ k' pk'
  have turn := regions.turnout nz pr (fun e=>stamp s t x y (Z e)) (fun _ _=>rfl) near
  refine ⟨piles,regions,turn,?_⟩
  intro k pk le kl kr
  obtain ⟨h,w⟩ := o k pk le
  refine ⟨h,?_⟩
  intro event U
  refine ⟨stock_loss lp event,?_⟩
  intro δ rd N pn gn
  obtain ⟨B,z,ask⟩ := w U List.filter_sublist δ rd N pn gn
  refine ⟨B,z,?_⟩
  intro n m mp
  obtain ⟨badge,valid⟩ := stockBadge L c piles event
  obtain ⟨D,page,p⟩ := ask _ badge piles r M kr regions.limit (fun f m=>(valid _ m).1) n m
  exact ⟨badge,D,page,p,attach q hear (pt.trans sub) regions pr kl valid p mp⟩

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.facets
