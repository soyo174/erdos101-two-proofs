import PaletteFacets101
import PaletteBoards101
import ReedElevate101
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

open Array101.Reed (datum altitude elevate)
variable {w:Quad V→K×K} {Y:V→K} {d:K} {C:Piece V}

def width (Z:Quad V→K×K) (e f:Quad V) :=
  let a:=rad ((Z e).1-(Z f).1)
  let b:=rad ((Z e).2-(Z f).2)
  if a≤b then b else a

theorem row_diameter (q:Raw s t x y Z R) (n:2≤t.length) :
    ∃e∈t, ∃f∈t, 0<width Z e f ∧ ∀g∈t,∀j∈t, ClosePair Z g j (width Z e f) := by
  obtain ⟨u,m,v,k,two⟩:=Array101.Reed.pairExists q.gr.nd n
  have p : 0<width Z u v := by
    have ne : Z u≠Z v := fun h=>two (q.collision m k h)
    apply Std.not_le.mp
    intro h
    apply ne
    unfold width rad at h
    apply Prod.ext <;> grind
  have nz : pairs t t ≠ [] := List.ne_nil_of_mem (pair_in m k)
  obtain ⟨⟨e,f⟩,hit,h⟩:=Radar.high nz (fun z=>width Z z.1 z.2)
  obtain ⟨_,a,b⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,l,g⟩ := List.mem_map.mp b
  simp only [Prod.mk.injEq] at g
  refine ⟨e,g.1 ▸ a,f,g.2 ▸ l,Std.lt_of_lt_of_le p (h _ (pair_in m k)),?_⟩
  intro i mi j mj
  have le : width Z j i ≤ width Z e f := h _ (pair_in mj mi)
  change Box _ _ ∧ Box _ _
  rw [←rad_box,←rad_box]
  unfold width at le ⊢
  grind

theorem unit_scaled {u v a c:K} (eq:c*d=1) (pc:0<c)
    (m:Box d (u-v)) :
    Box 1 ((u-a)*c-(v-a)*c) ∧ (d≤rad (u-v) → 1≤rad ((u-a)*c-(v-a)*c)) := by
  have t : rad ((u-a)*c-(v-a)*c) = rad (u-v)*c := by
    rw [show (u-a)*c-(v-a)*c=(u-v)*c by grind,mag_mul]
    have q : rad c = c := by unfold rad;grind
    rw [q]
  rw [←rad_box,t]
  have p := (rad_box _ _).mpr m
  have cp := OrderedRing.mul_le_mul_of_nonneg_right p (Std.le_of_lt pc)
  grind

/-- Same true roster and abscissae, with a unit physical diameter and
an explicit lower bound for every basic linear coordinate test. -/
structure Gauge (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (R d:K) (Y:V→K) (w:Quad V→K×K) : Prop where
  raw : Raw s t x Y w R
  positive : 0<d
  diameter : ∀f∈t,∀g∈t,ClosePair Z f g d
  base : ∃e∈t,w e=(0,0)
  full : ∃e∈t,∃f∈t, 1≤rad ((w e).1-(w f).1) ∨ 1≤rad ((w e).2-(w f).2)
  bounded : ∀f∈t,Box 1 (w f).1 ∧ Box 1 (w f).2
  height : ∀i∈s,Box (R+1) (Y i)
  rescale : ∀f∈t,∀g∈t,
    (Z f).1-(Z g).1 = d*((w f).1-(w g).1) ∧
    (Z f).2-(Z g).2 = d*((w f).2-(w g).2)
  parents : ∀f∈t,∀i:V,y i-Radar.val Z f (x i) = d*(Y i-Radar.val w f (x i))
  basic : ∀a b c ε:K,(∀i∈s,Box ε (a+b*x i+c*Y i)) →
    Box (ballotBox R ε) a ∧ Box (ballotBox R ε) b ∧ Box (ballotBox R ε) c

theorem fresh (q:Raw s t x y Z (A:K)) (pa:0<A) (n:2≤t.length)
    (used:∀i∈s,Used t i) :
    ∃d Y w, Gauge s t x y Z (A:K) d Y w := by
  obtain ⟨e,p,f,b,r,eq⟩ := row_diameter q n
  let d := width Z e f
  obtain ⟨c,pos,inv⟩ := scale_down 1 (by grind) r
  have nc : c≠0 := by intro u;rw [u] at inv;grind
  have pos' : 0<c := by grind
  let Y:=altitude x y (Z e).1 (Z e).2 c
  let w:=datum Z (Z e).1 (Z e).2 c
  have ar : Arena s t x y Z A 1 := ⟨q.gr,q.sh,q.gp,q.bx,pa,by decide⟩
  have z : Raw s t x Y w (A:K) := elevate q _ _ _ (by grind)
  have bound (i j:Quad V) (m:i∈t) (l:j∈t) : ClosePair w i j 1 := by
    obtain ⟨a,b⟩:=eq _ m _ l
    exact ⟨(unit_scaled inv pos' a).1,(unit_scaled inv pos' b).1⟩
  have zero : w e=(0,0) := by unfold w datum; apply Prod.ext <;> dsimp <;> grind
  have unit (i:Quad V) (m:i∈t) : Box 1 (w i).1 ∧ Box 1 (w i).2 := by
    have h := bound _ _ p m
    unfold ClosePair at h
    rw [zero] at h
    dsimp at h
    unfold Box at *
    grind
  have big : 1≤rad ((w e).1-(w f).1) ∨ 1≤rad ((w e).2-(w f).2) := by
    have g : d≤rad ((Z e).1-(Z f).1) ∨ d≤rad ((Z e).2-(Z f).2) := by
      unfold d width;grind
    obtain ⟨a,h⟩:=eq _ b _ p
    exact Or.imp ((unit_scaled inv pos' a).2) ((unit_scaled inv pos' h).2) g
  refine ⟨d,Y,w,z,r,eq,⟨e,p,zero⟩,⟨e,p,f,b,big⟩,unit,?_,?_,?_,?_⟩
  · intro i m
    obtain ⟨g,l,j⟩ := used _ m
    rw [z.sh _ l _ j]
    have v := (unit _ l).1.prod (q.bx _ m)
    have a := (unit _ l).2
    unfold Box at *
    grind
  · intro i _ j _
    unfold w datum d
    dsimp
    grind
  · intro i _ j
    unfold Y w altitude datum Radar.val d
    dsimp
    grind
  intro u v c ε small
  apply uniform_inverse ar (List.Sublist.refl t) p b (unit _ p) big
  · exact z.sh
  intro i h
  exact small _ (mem.mp h).1

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem count_active {l:List (Quad V)} (act:Active s E t P l x y Z A H₀ k r C)
    (pk:4<k) : 2≤C.2.length := by
  have n := act.enough
  have d := act.raw.gr.nv
  have u := act.used
  match q:C.2 with
  | [] =>
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
      (show 0<C.1.length by omega))
    obtain ⟨_,m,_⟩ := u i m
    simp [q] at m
  | [e] =>
    have z : C.1 ⊆ [e.a,e.b,e.c,e.d] := by
      intro i m
      obtain ⟨f,x,a⟩ := u i m
      simp only [q,List.mem_singleton] at x
      simpa [attends,x] using a
    have v := d.length_le_of_subset z
    simp at v
    omega
  | _::_::_ => simp

theorem page_flat {D:List (Quad V×Piece V)}
    {badge:Quad V→Piece V} {page:Quad V×Piece V→List (Quad V)}
    (ar:Arena E P x y Z A G) (rd:radial A δ)
    (cr:Crown E P U B x y Z h A G N k δ)
    (sm:Sample E P U B x y Z h δ A G N n k m M badge D page)
    {l:Quad V×Piece V} (ml:l∈D)
    (ac:Active s E t P (page l) x y Z A H₀ k r l.2)
    (g:Gauge l.2.1 l.2.2 x y Z (A:K) d Y w) :
    ∀f∈page l,
      h l.1 ≤ 2*((A:K)+1)*d ∧
      ∀i∈support E (page l),
        Box (8*((A:K)+1)*((A:K)+1)*δ) (Y i-Radar.val w f (x i)) := by
  intro f m
  obtain ⟨edge,ph⟩ := cr.edge l.1 (sm.center _ ml)
  have dm := g.diameter _ (ac.inside m)
  have cl := sm.small _ ml _ m
  refine ⟨Edge.ceil ar edge ac.marks dm ac.many cl rd.short ph,?_⟩
  intro i a
  obtain ⟨_,z,v,u⟩ := mem.mp a
  exact flatten ar edge ac.marks dm ac.many cl rd.short ph g.positive rd.1
    (ac.inside v) (sm.small _ ml _ v) u (g.parents _ (ac.inside m) i)

/-- A single normalization chosen per strong sheet before its individual
retained pages. -/
theorem gauges {D:List (Quad V×Piece V)}
    {badge:Quad V→Piece V} {page:Quad V×Piece V→List (Quad V)}
    (ar:Arena E P x y Z A G) (rd:radial A δ) (pk:4<k)
    (cr:Crown E P U B x y Z h A G N k δ)
    (sm:Sample E P U B x y Z h δ A G N n k m M badge D page)
    (ac:∀l∈D,Active s E t P (page l) x y Z A H₀ k r l.2) :
    ∃a:Piece V→K, ∃Y:Piece V→V→K,∃w:Piece V→Quad V→K×K,
    ∀l∈D,Gauge l.2.1 l.2.2 x y Z (A:K) (a l.2) (Y l.2) (w l.2) ∧
      ∀f∈page l,
      h l.1 ≤ 2*((A:K)+1)*a l.2 ∧
      ∀i∈support E (page l),
        Box (8*((A:K)+1)*((A:K)+1)*δ) (Y l.2 i-Radar.val (w l.2) f (x i)) := by
  have get (C:Piece V) : ∃a Y w, C∈D.map Prod.snd → Gauge C.1 C.2 x y Z (A:K) a Y w := by
    by_cases hit:C∈D.map Prod.snd
    · obtain ⟨l,m,rfl⟩ := List.mem_map.mp hit
      have u := ac _ m
      obtain ⟨d,Y,w,g⟩ := fresh u.raw ar.size (count_active u pk) u.used
      exact ⟨_,_,_,fun _=>g⟩
    exact ⟨0,y,Z,fun h=>(hit h).elim⟩
  refine ⟨fun C=>choose (get C),fun C=>choose (choose_spec (get C)),
      fun C=>choose (choose_spec (choose_spec (get C))),?_⟩
  intro l ml
  have g := choose_spec (choose_spec (choose_spec (get l.2))) (List.mem_map_of_mem ml)
  exact ⟨g,page_flat ar rd cr sm ml (ac _ ml) g⟩

theorem Gauge.contracts {s₁:List V}
    (ar:Arena s t x y Z A H) (thin:ThinLines s (point x y))
    (ok:∀g∈P,AtMark s t x y Z (A:K) H g)
    (g:Gauge s₁ P x y Z (A:K) d Y w)
    (large:curtain A H (pulse A N) k < (support s P).length)
    (pn:0<N) (m:e∈P) (l:f∈P)
    (a:Near k (stamp s t x y (Z e)) (stamp s t x y (Z f))) :
    Box 1 ((N:K)*((w f).1-(w e).1)) ∧ Box 1 ((N:K)*((w f).2-(w e).2)) := by
  have d' := g.positive
  have j := contract ar thin ok m l pn (Std.le_of_lt d') (g.diameter _ m) large a
  rw [(g.rescale _ l _ m).1,(g.rescale _ l _ m).2] at j
  unfold Box at *
  exact ⟨⟨cancel d' (by grind),cancel d' (by grind)⟩,cancel d' (by grind),cancel d' (by grind)⟩

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.gauges
#print axioms Aperture101.Burst.Meter.Gauge.contracts
