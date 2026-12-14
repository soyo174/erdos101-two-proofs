import PaletteStrips101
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

def rim (s : List V) (x y : V→K) (Z : Quad V→K×K) (e : Quad V) (h : K) :=
  part s fun i=>residual x y Z e i < h

theorem edge_exists (nd : s.Nodup) (pk : 0<k) (lk : k≤s.length)
    (x y : V→K) (Z : Quad V→K×K) (e : Quad V) :
    ∃h:K, Edge s x y Z k e h := by
  let d := residual x y Z e
  let pool := part s fun i=> k≤(shadow s x y Z e (d i)).length
  obtain ⟨z,m,b⟩ := Radar.high (List.length_pos_iff.mp (Nat.lt_of_lt_of_le pk lk)) d
  have hit : z∈pool := mem.mpr ⟨m,Nat.le_trans lk
    (nd.length_le_of_subset (fun i h=>mem.mpr ⟨h,b _ h⟩))⟩
  obtain ⟨i,h,v⟩ := Radar.high (List.ne_nil_of_mem hit) (fun j=> -d j)
  refine ⟨d i,(mem.mp h).2,?_⟩
  intro u l
  obtain ⟨j,p,q⟩ := Radar.high (List.length_pos_iff.mp (Nat.lt_of_lt_of_le pk l)) d
  have mz : j∈pool := mem.mpr ⟨(mem.mp p).1,Nat.le_trans l
    ((cell nd).length_le_of_subset (fun _ a=>mem.mpr ⟨(mem.mp a).1,q _ a⟩))⟩
  have w := v _ mz
  have l' : d j ≤ u := (mem.mp p).2
  grind

omit [OrderedRing K] in
theorem Edge.rim_lt (q : Edge s x y Z k e r) (nd : s.Nodup) (pk : 0<k) :
    (rim s x y Z e r).length < k := by
  apply Nat.lt_of_not_ge
  intro n
  obtain ⟨i,m,d⟩ := Radar.high (List.length_pos_iff.mp (Nat.lt_of_lt_of_le pk n))
    (residual x y Z e)
  have h : r ≤ residual x y Z e i := q.2 _ (Nat.le_trans n
    ((cell nd).length_le_of_subset (fun _ a=>mem.mpr ⟨(mem.mp a).1,d _ a⟩)))
  exact Std.not_le_of_gt (mem.mp m).2 h

theorem Edge.pos (q : Edge s x y Z k e r) (pk : 4<k)
    (ar : Arena s t x y Z A H) (thin : ThinLines s (point x y)) (m : e∈t) :
    0<r := by
  apply Std.not_le.mp
  intro b
  have l := Radar.closed ar.graph thin ar.shines ar.gap m
  have hi : k≤(part s fun i=>y i = Radar.val Z e (x i)).length := by
    refine Nat.le_trans q.1 ((cell ar.graph.nv).length_le_of_subset ?_)
    intro i h
    obtain ⟨a,x'⟩ := mem.mp h
    refine mem.mpr ⟨a,?_⟩
    unfold residual rad at x'
    grind
  have p := Harvest.mtick s (fun i=>y i = Radar.val Z e (x i))
  unfold CapAD101.pop at l
  grind

def ClosePair (Z : Quad V→K×K) (e f : Quad V) (r : K) :=
  Box r ((Z f).1-(Z e).1) ∧ Box r ((Z f).2-(Z e).2)

theorem greedy (Z : Quad V→K×K) (w : Quad V→K)
    (nd : t.Nodup) (pos : ∀e∈t,0<w e) :
    ∃B:List (Quad V), B ⊆ t ∧ B.Nodup ∧ Split B Z w ∧
      ∀f∈t,∃e∈B, ClosePair Z e f (2*w e) := by
  suffices claim : ∀n:Nat, ∀P:List (Quad V), P.length≤n → P.Nodup →
      (∀e∈P,0<w e) → ∃B:List (Quad V), B ⊆ P ∧ B.Nodup ∧ Split B Z w ∧
        ∀f∈P,∃e∈B, ClosePair Z e f (2*w e) from claim t.length t (Nat.le_refl _) nd pos
  intro n
  induction n with
  | zero =>
    intro P l
    have z : P=[] := by simp_all
    simp [z,Split]
  | succ n ih =>
    intro P l nd pp
    by_cases p : P=[]
    · simp [p,Split]
    obtain ⟨e,m,d⟩ := Radar.high p w
    let Q := part P fun f=>¬ClosePair Z e f (w e+w f)
    have no : e∉Q := by
      intro h
      have t := pp e m
      exact (mem.mp h).2 (by unfold ClosePair Box; grind)
    have sub : Q.Sublist P := List.filter_sublist
    have hq : Q.length≤n := by
      have := sub.length_le
      have : Q.length ≠ P.length := fun a=> no ((sub.eq_of_length a).symm ▸ m)
      omega
    obtain ⟨B,b,clean,g,c⟩ := ih _ hq (cell nd) (fun _ h=>pp _ (sub.subset h))
    refine ⟨e::B,?_,List.nodup_cons.mpr ⟨fun a=>no (b a),clean⟩,?_,?_⟩
    · intro z h
      rcases List.mem_cons.mp h with rfl|a
      · exact m
      exact sub.subset (b a)
    · intro a ha z hz u v
      rcases List.mem_cons.mp ha with rfl|p <;> rcases List.mem_cons.mp hz with rfl|r
      · rfl
      · exact ((mem.mp (b r)).2 ⟨u,v⟩).elim
      · exact ((mem.mp (b p)).2 (by unfold ClosePair; unfold Box at *; grind)).elim
      exact g _ p _ r u v
    intro f h
    by_cases a : ClosePair Z e f (w e+w f)
    · have q : w e+w f≤2*w e := by have := d _ h;grind
      exact ⟨e,List.mem_cons.mpr (.inl rfl),a.1.widen q,a.2.widen q⟩
    obtain ⟨g,m,p⟩ := c f (mem.mpr ⟨h,a⟩)
    exact ⟨g,List.mem_cons.mpr (.inr m),p⟩

theorem Split.cost {B : List (Quad V)} {w : Quad V→K}
    (dis : Split B Z w) (nd : B.Nodup) (nt : t.Nodup)
    (paid : ∀e∈B,k*k≤N*(disk t Z e (w e)).length) :
    B.length*(k*k) ≤ N*t.length := by
  refine stacks_bound (F:=fun e=>disk t Z e (w e)) nd (fun _ _=>cell nt)
    (fun _ _ _ h=>(mem.mp h).1) ?_ paid
  intro e m f n j a b
  obtain ⟨_,u,v⟩ := mem.mp a
  obtain ⟨_,u',v'⟩ := mem.mp b
  apply dis _ m _ n <;> unfold Box at * <;> grind

def flap (A : Nat) := 2*(A+1)

theorem endpoint_touch {δ : K} (box : Box (A:K) (x i))
    (eq : y i=Radar.val Z f (x i)) (c : ClosePair Z e f (2*δ)) :
    residual x y Z e i ≤ (flap A:K)*δ := by
  have p := Box.prod c.1 box
  have q := c.2
  unfold flap
  rw [Semiring.natCast_mul,Semiring.natCast_add]
  unfold residual rad Radar.val
  unfold Radar.val at eq
  unfold Box at p q
  grind

theorem drift {δ : K} (box : Box (A:K) (x i))
    (q : ClosePair Z e f (2*δ)) (l : ClosePair Z e z (2*δ))
    (cut : y i < Radar.val Z f (x i) ∧ Radar.val Z z (x i) ≤ y i ∨
      y i < Radar.val Z z (x i) ∧ Radar.val Z f (x i) ≤ y i) :
    residual x y Z e i ≤ (flap A:K)*δ := by
  have p := Box.prod q.1 box
  have p' := Box.prod l.1 box
  have s := q.2
  have s' := l.2
  unfold flap
  rw [Semiring.natCast_mul,Semiring.natCast_add]
  unfold residual rad Radar.val
  unfold Radar.val at cut
  unfold Box at p p' s s'
  grind

theorem small_stamp {δ:K} (box : ∀i∈s, Box (A:K) (x i))
    (nd : s.Nodup) (p : Edge s x y Z k e r) (pk : 0<k) (pr : 0<r)
    (q : ClosePair Z e f (2*(δ*r))) (l : ClosePair Z e z (2*(δ*r)))
    (b : (flap A:K)*δ < 1) :
    Near k (stamp s t x y (Z f)) (stamp s t x y (Z z)) := by
  apply rises _ _ _ (Nat.le_of_lt (p.rim_lt nd pk))
  intro i hi c
  have a := drift (box _ hi) q l c
  have := OrderedRing.mul_lt_mul_of_pos_right b pr
  grind

/-- A cover of the retained row subset by doubled pairwise disjoint disks.
The slot count and incidence collar are inherited by arbitrary subfamilies.
The last assertion is linear, not quadratic, in inverse angular separation. -/
structure Crown (s : List V) (t P B : List (Quad V)) (x y : V→K)
    (Z : Quad V→K×K) (h : Quad V→K) (A H N k : Nat) (δ : K) : Prop where
  clean : B.Nodup
  sub : B ⊆ P
  edge : ∀e∈B, Edge s x y Z k e (h e) ∧ 0<h e
  disjoint : Split B Z (fun e=>δ*h e)
  count : B.length*(k*k) ≤ toll2 A H N * t.length
  cover : ∀f∈P,∃e∈B,ClosePair Z e f (2*(δ*h e))
  small : ∀e∈B, (rim s x y Z e (h e)).length < k
  collar : ∀e∈B,∀f∈t,ClosePair Z e f (2*(δ*h e)) → ∀i, attends f i →
    i∈rim s x y Z e (h e) ∧ residual x y Z e i ≤ (flap A:K)*(δ*h e)
  range : ∀e∈B,∀f z, ClosePair Z e f (2*(δ*h e)) → ClosePair Z e z (2*(δ*h e)) →
    Near k (stamp s t x y (Z f)) (stamp s t x y (Z z))
  aperture : ∀M:Nat,0<M → 2*(2+8*(A:K)*(M:K))*(flap A:K)*δ ≤ 1 →
    ∀i∈s,∀j,1≤(M:K)*rad (x j-x i) → ∀L : List (Quad V), L.Nodup → L ⊆ B →
      (∀e∈L, residual x y Z e i ≤ (flap A:K)*(δ*h e) ∧
        residual x y Z e j ≤ (flap A:K)*(δ*h e)) →
      L.length ≤ strips A (flap A) * M

theorem crowns (ar : Arena s t x y Z A H) (thin : ThinLines s (point x y)) :
    ∃L:List (Quad V), L.Sublist t ∧ H*(t.length-L.length) ≤ 4*(s.length*s.length) ∧
      ∀k:Nat,4<k → k≤s.length → ∃h:Quad V→K,
      ∀P:List (Quad V), P.Sublist L → ∀δ:K,0<δ → (flap A:K)*δ<1 →
      ∀N:Nat,0<N → (A:K)≤δ*(N:K) →
        ∃B:List (Quad V), Crown s t P B x y Z h A H N k δ := by
  obtain ⟨L,l,p,dense⟩ := select ar
  refine ⟨L,l,p,?_⟩
  intro k pk lk
  have kp : 0<k := by omega
  have s₀ := ar.graph.nv
  have alt := edge_exists s₀ kp lk x y Z
  let h := fun e=>choose (alt e)
  have hl (e) (m : e∈t) : Edge s x y Z k e (h e) ∧ 0<h e :=
    ⟨choose_spec (alt e),(choose_spec (alt e)).pos pk ar thin m⟩
  refine ⟨h,?_⟩
  intro P a δ pd bd N pn v
  have b := a.trans l
  obtain ⟨B,g,nd,z,q⟩ := greedy Z (fun e=>δ*h e) (b.nodup ar.graph.nd)
    (fun e he=>OrderedRing.mul_pos pd (hl _ (b.subset he)).2)
  have hx (e) (m : e∈B) := hl e (b.subset (g m))
  refine ⟨B,nd,g,hx,z,?_,q,fun e m=>(hx _ m).1.rim_lt s₀ kp,?_,?_,?_⟩
  · apply z.cost nd ar.graph.nd
    intro e m
    exact dense _ (a.subset (g m)) N pn δ v (h e) (Std.le_of_lt (hx e m).2) k (hx e m).1.1
  · intro e m f tf c i h'
    have is := incident_mem ar.graph tf h'
    have b := endpoint_touch (ar.box _ is) (ar.shines _ tf _ h') c
    have u := OrderedRing.mul_lt_mul_of_pos_right bd (hx _ m).2
    exact ⟨mem.mpr ⟨is,by grind⟩,b⟩
  · intro e m f z q w
    exact small_stamp ar.box s₀ (hx _ m).1 kp (hx _ m).2 q w bd
  intro M pm pe i u j v L' dn s₁ covered
  exact pack s₀ ar.box u pm v pd pe (fun e me f mf=>z _ (s₁ me) _ (s₁ mf))
    dn (fun e me=>hx _ (s₁ me)) covered

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.crowns