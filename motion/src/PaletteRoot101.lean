import PaletteCollar101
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

open Array101.Palette
open Array101.Palette.Scale
open Array101.Palette.Scale.Tile (Ledger levy)
variable {B : Type} {table : Book V (Quad V) B} {L : List B} {S : List V}
  {C l : Nat}

def post (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V → K × K)
    (e : Quad V) : Point := stamp s t x y (Z e)

def clock (s : List V) (x y : V→K) (Z : Quad V → K × K) (J : Quad V→V)
    (z : Quad V) (W : Nat) (e : Quad V) : Nat :=
  Radar.slot s x y Z (J e) e - (Radar.slot s x y Z (J e) z - W/2)

theorem clock_le {W : Nat} (J : Quad V → V)
    (h : 2 * Radar.dist s x y Z e z ≤ W) : clock s x y Z J z W e ≤ W := by
  have a := turn (J e) (Nat.le_refl (Radar.dist s x y Z e z))
  unfold Close at a
  unfold clock
  omega

theorem clock_short (h : J f = J e) (z : Quad V) (W : Nat)
    (k : Radar.dist s x y Z e f ≤ n) :
    clock s x y Z J z W f ≤ clock s x y Z J z W e + n := by
  have a := turn (J e) k
  unfold Close at a
  unfold clock
  rw [h]
  omega

theorem neighborhood {W : Nat}
    (thin : ThinLines s (point x y)) (top : AtMark s t x y Z R H e) (ft : f∈t)
    (h : 2*Radar.dist s x y Z e z ≤ W) (g : 2*Radar.dist s x y Z f z ≤ W)
    (u : ∀a:Quad V, attends a (J a))
    (edge : lane J (clock s x y Z J z W) e n f = true) :
    Near (n+4) (post s t x y Z e) (post s t x y Z f) := by
  obtain ⟨i,a,b⟩ := _root_.of_decide_eq_true edge
  have same : attends f (J e) := i ▸ u f
  apply pace thin top ft (u _) same
  have ee := turn (J e) (Nat.le_refl (Radar.dist s x y Z e z))
  have ff := turn (J e) (Nat.le_refl (Radar.dist s x y Z f z))
  unfold clock at a b
  rw [i] at a b
  unfold Close at *
  omega

structure Cover (s : List V) (t : List (Quad V)) (x y : V → K) (Z : Quad V → K × K)
    (table : Book V (Quad V) B) (L : List B) (S : List V) (C A H l : Nat) : Prop where
  c : 6 ≤ C
  base : 0<l
  z : zeta C ≤ table.z
  den : table.D ≤ C
  aperture : 0<A
  paid : levy (budget A H)*levy (budget A H) ≤ C
  large : stars C ≤ S.length
  reach : width C l 0 ≤ 2*S.length
  ample : S.length*S.length ≤ C*(L.flatMap table.rows).length
  clean : (L.flatMap table.rows).Nodup
  size : ∀u∈L,24*C*l ≤ (table.sh u).length ∧ (table.sh u).length ≤ wide C*l
  active : ∀u∈L,table.sh u ⊆ S
  slots : ∀e∈L.flatMap table.rows, e.a∈table.labels e ∧ e.b∈table.labels e
  thin : ThinLines s (point x y)
  mark : ∀e∈L.flatMap table.rows, AtMark s t x y Z (A:K) H e
  whole : ∀e∈L.flatMap table.rows, ∀f∈L.flatMap table.rows,
    2*Radar.dist s x y Z e f ≤ C*S.length
  small : ∀u∈L, ∀e∈table.rows u, ∀f∈table.rows u, Radar.dist s x y Z e f ≤ width C l 0

theorem Cover.ledger (p : Cover s t x y Z table L S C A H l)
    (root : z∈L.flatMap table.rows)
    (host : Quad V → B) (h : ∀e∈L.flatMap table.rows,host e∈L ∧ e∈table.rows (host e)) :
    Ledger table (L.flatMap table.rows) S L Quad.a Quad.b
      (clock s x y Z Quad.a z (C*S.length)) (clock s x y Z Quad.b z (C*S.length)) host
      (post s t x y Z) (address s t x y) C (budget A H) l := by
  have cost : 5≤budget A H := Nat.le_add_right _ _
  have a (e : Quad V) : attends e e.a := .inl rfl
  have b (e : Quad V) : attends e e.b := .inr (.inl rfl)
  refine ⟨p.c,p.base,p.z,p.den,by omega,p.paid,p.large,p.reach,p.ample,p.clean,
    List.Sublist.refl _,p.size,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e m
    have v := p.slots e m
    have ht := h _ m
    have inc := List.Subset.trans (table.cover _ _ ht.2) (p.active _ ht.1)
    have d := p.whole e m z root
    exact ⟨inc v.1,inc v.2,v.1,v.2,clock_le _ d,clock_le _ d,ht⟩
  · intro e m f t h₁ h₂
    have r := p.mark _ m
    have v := p.mark _ t
    have sep := (r.gaps r.mark).1
    have ne : e.a≠e.b := by grind
    exact two_labels r.graph r.shines r.gap r.mark v.mark (a e) (h₁.symm ▸ a f)
      (b e) (h₂.symm ▸ b f) ne
  · intro e m f t h₁ h₂
    have ht := h _ m
    have hf := h _ t
    exact clock_short h₂ z _ (p.small _ ht.1 e ht.2 f (h₁ ▸ hf.2))
  · exact fun u h e m f v=>rows (p.small _ h _ m _ v)
  · intro e m f t k kp u
    have bound : k+4 ≤ budget A H*k :=
      Nat.le_trans (by omega : k+4 ≤ 5*k) (Nat.mul_le_mul_right _ cost)
    have r := p.mark _ m
    have v := p.mark _ t
    have u₀ := p.whole e m z root
    have u₁ := p.whole f t z root
    rcases u with u|u
    · exact (neighborhood p.thin r v.mark u₀ u₁ b u).mono bound
    · exact (neighborhood p.thin r v.mark u₀ u₁ a u).mono bound
  · intro e m f u g v k kp i j
    obtain ⟨_,_,_,corners⟩ := collar p.thin p.mark m p.aperture kp
    exact corners f u g v i j
  · intro e m k kp
    obtain ⟨W,w,key,_⟩ := collar p.thin p.mark m p.aperture kp
    exact ⟨W,w,fun f n i=>⟨key f n i _ (a f),key f n i _ (b f)⟩⟩

/-- A single simultaneous host tree for all places and all tests. The
caller supplies the common cover by disjoint templates, not the grids,
halo counts, latent intersection bounds, survival or cut estimates. -/
theorem Cover.realize (p : Cover s t x y Z table L S C A H l) :
    ∃U : List (Quad V), U.Sublist (L.flatMap table.rows) ∧
      S.length*S.length < rate C*U.length ∧
      ∃Y : Tree table {e // e∈U}, ∀m∈U, ∃e, m∈table.rows (Y.host e) := by
  let E := L.flatMap table.rows
  have large := Nat.lt_of_lt_of_le (Scale.pos p.c) p.large
  have count : 0<E.length := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos large large) p.ample)
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil E (List.ne_nil_of_length_pos count)
  obtain ⟨b,hb,_⟩ := List.mem_flatMap.mp hz
  have choose (e : Quad V) : ∃d,d∈L ∧ (e∈E → e∈table.rows d) := by
    by_cases w : e∈E
    · obtain ⟨d,r,v⟩ := List.mem_flatMap.mp w
      exact ⟨d,r,fun _=>v⟩
    · exact ⟨b,hb,fun k=>(w k).elim⟩
  let host := fun e => Classical.choose (choose e)
  have ok (e : Quad V) (m : e∈E) : host e∈L ∧ e∈table.rows (host e) := by
    have k := Classical.choose_spec (choose e)
    exact ⟨k.1,k.2 m⟩
  obtain ⟨U,h,j,Y,_,v⟩ := (p.ledger hz host ok).extract
  exact ⟨U,h,j,Y,v⟩

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.Cover.ledger
#print axioms Aperture101.Burst.Meter.Cover.realize