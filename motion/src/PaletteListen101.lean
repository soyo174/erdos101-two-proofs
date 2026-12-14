import PalettePurge101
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

/-- The external list contains every ambient label between two of
the chosen rows, even if that label is incident to neither. -/
def Listens (S E : List V) (P : List (Quad V)) (x y : V→K)
    (Z : Quad V→K×K) := ∀e∈P,∀f∈P,∀i∈S, Radar.meets x y Z e f i → i∈E

theorem listeners (thin : ThinLines s (point x y))
    (ok : ∀f∈P, AtMark s t x y Z (A:K) H f)
    (ep : e∈P) (pa : 0<A) (pk : 0<k)
    (locality : ∀f∈P, Near k (stamp s t x y (Z e)) (stamp s t x y (Z f))) :
    ∃E:List V,E.Sublist s ∧ E.length≤budget A H*k ∧ Listens s E P x y Z := by
  have top := ok e ep
  have eq : (shell A:K) = 4*(A:K)+1 := by
    unfold shell
    rw [Semiring.natCast_add,Semiring.natCast_mul];grind
  obtain ⟨r,pr,load,p⟩ := buffer thin top ok ep pa (show 0<shell A by unfold shell;omega) k
  have bound := Nat.le_trans load (save pk _ _)
  rw [eq] at bound
  refine ⟨_,List.filter_sublist,bound,?_⟩
  intro f mf g mg i hi w
  have b (f) (h:f∈P) : Box (2*((4*(A:K)+1)*r)) (Radar.val Z f (x i)-Radar.val Z e (x i)) := by
    have a : attends f f.a := .inl rfl
    have b : attends f f.b := .inr (.inl rfl)
    have m := (ok f h).mark
    have y₀ := p _ h (locality _ h) _ a
    have y₁ := p _ h (locality _ h) _ b
    unfold residual at y₀ y₁
    rw [top.shines _ m _ a] at y₀
    rw [top.shines _ m _ b] at y₁
    exact shade top.size pr (Z e) (Z f) (x f.a) (x f.b) (x i)
      ((ok _ h).gaps m).1 (top.box _ (incident_mem top.graph m a)) (top.box _ hi) y₀ y₁
  have u := b f mf
  have v := b g mg
  refine mem.mpr ⟨hi,?_⟩
  unfold residual rad
  unfold Radar.meets at w
  unfold Box at u v
  grind

theorem Listens.arena (ar : Arena s t x y Z A H) (thin : ThinLines s (point x y))
    (v : Listens s E P x y Z) (i : E.Sublist s) (d : P.Sublist t) (g : 1≤G) :
    Arena E P x y Z A G ∧ ThinLines E (point x y) := by
  have h (f) (m:f∈P) (z:V) (u:attends f z) : z∈E := by
    apply v _ m _ m _ (incident_mem ar.graph (d.subset m) u)
    have q := ar.shines _ (d.subset m) _ u
    unfold Radar.meets Radar.val
    grind
  refine ⟨⟨ar.graph.restrict i d (fun f m=>⟨h _ m _ (.inl rfl),h _ m _ (.inr (.inl rfl)),
      h _ m _ (.inr (.inr (.inl rfl))),h _ m _ (.inr (.inr (.inr rfl)))⟩),
      (fun _ m=>ar.shines _ (d.subset m)),
      (fun _ m _ n=>ar.gap _ (d.subset m) _ (d.subset n)),
      (fun _ m=>ar.box _ (i.subset m)), ar.size,g⟩,?_⟩
  intro u um v vm ne
  have z := thin _ (i.subset um) _ (i.subset vm) ne
  unfold CapAD101.pop at *
  rw [Harvest.mtick] at z ⊢
  exact Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ i)) z

theorem Listens.bridge (listen : Listens S E P x y Z) (nd : S.Nodup)
    (bx : ∀i∈S,Box (A:K) (x i)) (lip : (flap A:K)*δ<1)
    (cr : Crown E P U B x y Z h A G N k δ)
    (e) (m : e∈B) (f) (fm : f∈P) (z) (zm : z∈P)
    (l : ClosePair Z e f (2*(δ*h e))) (r : ClosePair Z e z (2*(δ*h e))) :
    Near k (stamp S t x y (Z f)) (stamp S t x y (Z z)) := by
  let D := rim E x y Z e (h e)
  have lim : (part S (fun i=>i∈D)).length ≤ k :=
    Nat.le_trans ((cell nd).length_le_of_subset (fun _ a=>(mem.mp a).2))
      (Nat.le_of_lt (cr.small _ m))
  apply rises _ _ _ lim
  intro i hi c
  have u := listen _ fm _ zm i hi (by unfold Radar.meets Radar.val;grind)
  have y₀ := drift (bx i hi) l r c
  have p := OrderedRing.mul_lt_mul_of_pos_right lip (cr.edge _ m).2
  exact mem.mpr ⟨u,by grind⟩

theorem installation (ar : Arena s t x y Z A H) (thin : ThinLines s (point x y))
    (ok : ∀f∈P, AtMark s t x y Z (A:K) H f) (d : P.Sublist t)
    (ep : e∈P) (pk : 0<k)
    (locality : ∀f∈P, Near k (stamp s t x y (Z e)) (stamp s t x y (Z f)))
    (G:Nat) (gp : 1≤G) :
    ∃E:List V, E.Sublist s ∧ E.length≤budget A H*k ∧ Listens s E P x y Z ∧
      Arena E P x y Z A G ∧ ThinLines E (point x y) ∧
      ∃L:List (Quad V), L.Sublist P ∧ G*(P.length-L.length) ≤ 4*(E.length*E.length) ∧
      ∀n:Nat,4<n → n≤E.length → ∃h:Quad V→K,
      ∀U:List (Quad V), U.Sublist L → ∀δ:K,0<δ → (flap A:K)*δ<1 →
      ∀N:Nat,0<N → (A:K)≤δ*(N:K) →
        ∃B:List (Quad V), Crown E P U B x y Z h A G N n δ ∧
        ∀e∈B,∀f∈P,∀z∈P,ClosePair Z e f (2*(δ*h e)) → ClosePair Z e z (2*(δ*h e)) →
          Near n (stamp s t x y (Z f)) (stamp s t x y (Z z)) := by
  obtain ⟨E,i,b,p⟩ := listeners thin ok ep ar.size pk locality
  obtain ⟨ar',thin'⟩ := p.arena ar thin i d gp
  obtain ⟨L,sub,fee,all⟩ := crowns ar' thin'
  refine ⟨E,i,b,p,ar',thin',L,sub,fee,?_⟩
  intro n pn ln
  obtain ⟨h,hh⟩ := all n pn ln
  refine ⟨h,?_⟩
  intro U ls δ dp lip N np ap
  obtain ⟨B,cr⟩ := hh U ls δ dp lip N np ap
  exact ⟨B,cr,p.bridge ar.graph.nv ar.box lip cr⟩

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.installation