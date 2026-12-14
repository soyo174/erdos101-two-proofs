import HolonomyStacks101

/- Counting matching reports at every intermediate scale. The reference
color of a mark is its rank modulo 4k; it need not be a global vertex. -/
namespace Array101.Hol.Local
open Lean.Grind Classical Aperture101
noncomputable section
set_option maxHeartbeats 1400000
variable {V E K : Type} {r : Row V E} {t : List E} {k J n : Nat}
  {e f : E} {slot : E → V} {rank : E → Nat}

def Within (rank : E → Nat) (k : Nat) (e f : E) :=
  rank e ≤ rank f + k ∧ rank f ≤ rank e + k

def Clear (t : List E) (slot : E → V) (rank : E → Nat) :=
  ∀ e ∈ t, ∀ f ∈ t, slot e = slot f → rank e = rank f → e = f

theorem congruent {m a b : Nat} (p : a < b+m) (q : b < a+m) (h : a%m = b%m) :
    a = b := by
  have x := Nat.mod_add_div a m
  have y := Nat.mod_add_div b m
  rcases Nat.lt_or_ge (a/m) (b/m) with i|i
  · have d := Nat.mul_le_mul_left m (show a/m+1 ≤ b/m from i)
    rw [Nat.mul_add,Nat.mul_one] at d
    omega
  rcases Nat.lt_or_ge (b/m) (a/m) with j|j
  · have d := Nat.mul_le_mul_left m (show b/m+1 ≤ a/m from j)
    rw [Nat.mul_add,Nat.mul_one] at d
    omega
  have eq := Nat.le_antisymm i j
  rw [eq] at y
  omega

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {x w : V → K} {η : K}

def neighbor (r : Row V E) (x w : V → K) (η : K)
    (slot : E → V) (rank : E → Nat) (k : Nat) (e f : E) :=
  slot f = slot e ∧ Within rank k e f ∧
    Close η (report r x w (slot e) e) (report r x w (slot e) f)

def ref (r : Row V E) (t : List E) (x w : V → K) (η : K)
    (slot : E → V) (rank : E → Nat) (k : Nat) (e : E) (u : Nat) :=
  ∃ f ∈ t, neighbor r x w η slot rank k e f ∧ rank f % (4*k) = u

def contacts (r : Row V E) (t : List E) (x w : V → K) (η : K)
    (a b : E → Nat) (k : Nat) :=
  total t (fun e => count t (neighbor r x w η r.A a k e) *
    count t (neighbor r x w η r.B b k e))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem injective (kp : 0 < k) (c : Clear t slot rank) (nd : t.Nodup) (e : E) :
    count t (neighbor r x w η slot rank k e) ≤
      count (List.range (4*k)) (ref r t x w η slot rank k e) := by
  let T := select t (neighbor r x w η slot rank k e)
  have inj : (T.map (fun f => rank f % (4*k))).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show T.Nodup from nd.filter _)
    intro f g hf hg ne eq
    obtain ⟨mf,sf,⟨d,e'⟩,_⟩ := select_in hf
    obtain ⟨mg,sg,⟨j,k'⟩,_⟩ := select_in hg
    exact ne (c f mf g mg (sf.trans sg.symm) (congruent (by omega) (by omega) eq))
  have sub : T.map (fun f => rank f % (4*k)) ⊆
      select (List.range (4*k)) (ref r t x w η slot rank k e) := by
    intro i hi
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,h⟩ := select_in m
    exact select_yes (List.mem_range.mpr (Nat.mod_lt _ (by omega))) ⟨f,l,h,rfl⟩
  have b := inj.length_le_of_subset sub
  rw [List.length_map] at b
  exact b

theorem reference {u : Nat} (wp : ∀ i, 0 < w i) (g : Gap r t x)
    (kp : 0 < k) (c : Clear t slot rank) (ep : 0 ≤ η) (small : η ≤ 1)
    (hf : f ∈ t)
    (eq : slot e = slot f) (dist : Within rank k e f)
    (h₁ : ref r t x w η slot rank k e u) (h₂ : ref r t x w η slot rank k f u) :
    report r x w (slot e) e ≤ (1+3*η)*report r x w (slot f) f := by
  obtain ⟨a,ha,⟨sa,⟨a₁,a₂⟩,qa⟩,ca⟩ := h₁
  obtain ⟨b,hb,⟨sb,⟨b₁,b₂⟩,qb⟩,cb⟩ := h₂
  have ⟨d₁,d₂⟩ := dist
  have ab := c _ ha _ hb ((sa.trans eq).trans sb.symm)
    (congruent (by omega) (by omega) (ca.trans cb.symm))
  rw [eq,ab] at qa
  rw [eq]
  exact Close.via ep small (report_pos g wp hf) qa qb

def Stable (r : Row V E) (l : List E) (x w : V → K) (η : K)
    (slot : E → V) (rank : E → Nat) (k : Nat) :=
  ∀ e ∈ l, ∀ f ∈ l, slot e = slot f → Within rank k e f →
    report r x w (slot e) e ≤ (1+η)*report r x w (slot f) f

def Quiet (r : Row V E) (l : List E) (x w : V → K) (η : K)
    (a b : E → Nat) (k : Nat) :=
  Stable r l x w η r.A a k ∧ Stable r l x w η r.B b k

theorem cap {a b : E → Nat}
    (wp : ∀ i, 0 < w i) (g : Gap r t x) (nd : t.Nodup)
    (kp : 0 < k) (ca : Clear t r.A a) (cb : Clear t r.B b)
    (ep : 0 ≤ η) (small : η ≤ 1)
    (escape : ∀ l, l.Sublist t → n^2 ≤ J*l.length → ¬ Quiet r l x w (3*η) a b k) :
    J * contacts r t x w η a b k ≤ (4*k)^2 * n^2 := by
  let P := ref r t x w η r.A a k
  let Q := ref r t x w η r.B b k
  have bound : J * total t (fun e => count (List.range (4*k)) (P e) *
      count (List.range (4*k)) (Q e)) ≤ (List.range (4*k)).length^2*n^2 := by
    apply mass_le
    intro u _ v _
    let G := select t (fun e => P e u ∧ Q e v)
    have ok : Quiet r G x w (3*η) a b k := by
      constructor
      · intro e he f hf eq near
        obtain ⟨_,l,_⟩ := select_in he
        obtain ⟨m,j,_⟩ := select_in hf
        exact reference wp g kp ca ep small m eq near l j
      · intro e he f hf eq near
        obtain ⟨_,_,l⟩ := select_in he
        obtain ⟨m,_,j⟩ := select_in hf
        exact reference wp g kp cb ep small m eq near l j
    exact Nat.le_of_lt (Nat.lt_of_not_ge (fun h => escape G List.filter_sublist h ok))
  rw [List.length_range] at bound
  refine Nat.le_trans (Nat.mul_le_mul_left J (total_mono t ?_)) bound
  intro e _
  exact Nat.mul_le_mul (injective kp ca nd e) (injective kp cb nd e)

theorem Quiet.tame {a b : E → Nat} {l G : List E} (gap : Gap r t x) (lt : l.Sublist t)
    (sub : G.Sublist l) (q : Quiet r l x w η a b k)
    (ar : ∀ e ∈ G, ∀ f ∈ G, r.A e = r.A f → Within a k e f)
    (br : ∀ e ∈ G, ∀ f ∈ G, r.B e = r.B f → Within b k e f) :
    Tame r G x w η := by
  intro i e he hi f hf fi
  have me := sub.subset he
  have mf := sub.subset hf
  rcases hi with rfl|rfl <;> rcases fi with j|j
  · have u := q.1 e me f mf j.symm (ar e he f hf j.symm)
    rwa [j] at u
  · have z := (gap e (lt.subset me) f (lt.subset mf)).1
    rw [j] at z; grind
  · have z := (gap f (lt.subset mf) e (lt.subset me)).1
    rw [j] at z; grind
  · have u := q.2 e me f mf j.symm (br e he f hf j.symm)
    rwa [j] at u

end
end Array101.Hol.Local

#print axioms Array101.Hol.Local.cap
#print axioms Array101.Hol.Local.Quiet.tame

namespace Array101.Hol.Physical
open Lean.Grind Classical Aperture101 CapVal101 CapViewAD101 Local
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Only the two pencil windows in ZIP Local101.Piece.interval are used. -/
def Localize (V K : Type) [Field K]
    (rank : List (Quad V) → (Quad V → K × K) → (Quad V → V) → Quad V → Nat) :=
  ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
    FrameGraph S E (point x y) → ThinLines S (point x y) → Shines E x y Z →
    Clear E Quad.a (rank E Z Quad.a) ∧ Clear E Quad.b (rank E Z Quad.b) ∧
    ∀ {l : List (Quad V)} {J m : Nat}, l.Sublist E → S.length^2 ≤ J*l.length →
      16 ≤ m → m ≤ S.length →
      ∃ (U : List V) (G : List (Quad V)), U.Sublist S ∧ G.Sublist l ∧
        FrameGraph U G (point x y) ∧ ThinLines U (point x y) ∧
        m^2 ≤ 24*J*U.length^2 ∧ U.length^2 ≤ 6144*J*G.length ∧
        (∀ e ∈ G, ∀ f ∈ G, e.a = f.a → Within (rank E Z Quad.a) (16*m) e f) ∧
        (∀ e ∈ G, ∀ f ∈ G, e.b = f.b → Within (rank E Z Quad.b) (16*m) e f)

theorem microscopic (take : Pick V K) (bar : Barrier V K) (cp : Supremum K)
    {rank : List (Quad V) → (Quad V → K × K) → (Quad V → V) → Quad V → Nat}
    (loc : Localize V K rank) (J : Nat) (hj : 0 < J) :
    ∃ m : Nat, ∀ R : K, 0 < R → ∃ η : K, 0 < η ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
        m ≤ S.length → FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        ∀ w : V → K, (∀ i, 0 < w i) → ∀ k ≥ m,
        J * contacts dots E x w η (rank E Z Quad.a) (rank E Z Quad.b) k ≤
          (4*k)^2 * S.length^2 := by
  obtain ⟨N,hN⟩ := fine take bar cp (6144*J) (by omega)
  let m := 24*J*N+16
  have m0 : 16 ≤ m := by unfold m; omega
  refine ⟨16*m,?_⟩
  intro R rp
  obtain ⟨δ,dp,ban⟩ := hN R rp
  obtain ⟨η,ep,sm,prec⟩ := tolerance dp rp
  refine ⟨η,ep,?_⟩
  intro S E x y Z n g t sh gap bound w wp k large
  obtain ⟨ca,cb,run⟩ := loc g t sh
  apply cap wp gap g.nd (by omega) ca cb (Std.le_of_lt ep) (by grind)
  intro l sub dense ok
  obtain ⟨U,G,us,gl,gu,tu,lo,dense',ar,br⟩ := run sub dense m0 (by omega)
  have floor : N ≤ U.length := by
    apply Nat.le_of_not_gt
    intro small
    have upper := Nat.le_of_lt small
    have d : 1 ≤ 24*J := by omega
    have b := Nat.mul_le_mul_right N d
    rw [Nat.one_mul] at b
    have s0 : U.length < m := by unfold m; omega
    have s1 : 24*J*U.length < m := by
      have c := Nat.mul_le_mul_left (24*J) upper
      unfold m; omega
    have f := Nat.mul_lt_mul_of_lt_of_le s1 (Nat.le_of_lt s0) (by omega)
    rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_two] at f
    omega
  have ge := gl.trans sub
  have flat : Tame dots G x w (3*η) := by
    apply ok.tame gap sub gl
    · intro e he f hf q
      have ⟨a,b⟩ := ar e he f hf q
      exact ⟨by omega,by omega⟩
    · intro e he f hf q
      have ⟨a,b⟩ := br e he f hf q
      exact ⟨by omega,by omega⟩
  have bin : Bound dots G x (2*R) := by
    intro e he
    obtain ⟨a,_,c,_⟩ := gu.g.vertices e he
    change x e.c - x e.a ≤ _
    have a' := (bound _ (us.subset a)).1
    have c' := (bound _ (us.subset c)).2
    grind
  have g' : Gap dots G x := fun _ e _ f => gap _ (ge.subset e) _ (ge.subset f)
  apply ban floor gu tu (Z:=Z) (fun _ h => sh _ (ge.subset h)) g'
    (fun _ h => bound _ (us.subset h)) dense'
  intro v y p q tr size
  exact (flat.four g' bin wp (by grind) sm _ _ _ _ tr size).widen prec

end
end Array101.Hol.Physical

#print axioms Array101.Hol.Physical.microscopic
