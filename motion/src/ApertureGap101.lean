import AperturePotential101
/- A dual projection which has no strict cut carries at most 5K single-step
widths. No connected components, graph metric, or limit passage are needed. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}
variable {r w : Bank V E} {s u : List V} {t z : List E}
variable {D K C Q b R n k : Nat}

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {F : Type u} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

def Crossed (r : Bank V E) (t : List E) (g : E → F) :=
  ∀ c, (∃ e ∈ t, g e ≤ c) → (∃ f ∈ t, c < g f) →
    ∃ i j, i ∈ t ∧ j ∈ t ∧ g i ≤ c ∧ c < g j ∧ ∃ l, At r i l ∧ At r j l

def Short (r : Bank V E) (t : List E) (g : E → F) (L : F) :=
  ∀ i ∈ t, ∀ j ∈ t, ∀ l, At r i l → At r j l → Box L (g i-g j)

def occupied (r : Bank V E) (t : List E) (g : E → F) (B : F → Prop) (i : V) :=
  ∃ e ∈ t, At r e i ∧ B (g e)

variable {g : E → F} {L : F}
omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem mass {B : F → Prop} (net : Net r w s u t) (h : Heavy r s t K n)
    (short : Short r t g L) {j} (hj : j ∈ t)
    (bound : ∀ x, Box L (x-g j) → B x) :
    n ≤ K*(part s (occupied r t g B)).length := by
  have live : Live r (part s (occupied r t g B)) (deg r t (r.a j)) := by
    refine net.left.cut (sub _ _) ?_
    intro e he i m
    obtain ⟨ht,a⟩ := mem.mp he
    exact ⟨e,ht,m,bound _ (short _ ht _ hj _ a (.inl rfl))⟩
  have ne : (deg r t (r.a j)).Nodup := cell net.nd
  have inc : deg r t (r.a j) ⊆ deg r (deg r t (r.a j)) (r.a j) :=
    fun _ m => mem.mpr ⟨m,(mem.mp m).2⟩
  have fit' := Nat.le_trans (ne.length_le_of_subset inc) (live.partner ne)
  exact Nat.le_trans (h _ (net.left.row _ hj).1) (Nat.mul_le_mul_left _ fit')

theorem nested {A B P : V → Prop} (nd : s.Nodup)
    (a : ∀ i, A i → P i) (b : ∀ i, B i → P i)
    (dis : ∀ i, A i → B i → False) :
    (part s A).length + (part s B).length ≤ (part s P).length := by
  rw [← List.length_append]
  have both : (part s A ++ part s B).Nodup := List.nodup_append.mpr
    ⟨cell nd,cell nd,fun i hi j hj eq => by subst j; exact dis i (mem.mp hi).2 (mem.mp hj).2⟩
  apply both.length_le_of_subset
  intro i hi
  rcases List.mem_append.mp hi with ha|hb
  · exact mem.mpr ⟨(mem.mp ha).1,a _ (mem.mp ha).2⟩
  · exact mem.mpr ⟨(mem.mp hb).1,b _ (mem.mp hb).2⟩

theorem sweep (net : Net r w s u t) (h : Heavy r s t K n)
    (short : Short r t g L) (lp : 0 ≤ L) (full : Crossed r t g)
    {a b} (ha : a ∈ t) (hb : b ∈ t) (k : Nat)
    (wide : g a + (k:F)*(5*L) < g b) :
    (k+1)*n ≤ K*(part s (occupied r t g (fun x => x ≤ g a + (k:F)*(5*L) + 2*L))).length := by
  induction k with
  | zero =>
    have z : ((0:Nat):F) = 0 := Semiring.natCast_zero
    rw [z] at *
    have p := mass (B:=fun x => x ≤ g a + 0*(5*L) + 2*L)
      net h short ha (fun x hx => by unfold Box at hx; grind)
    simpa only [Nat.zero_add,Nat.one_mul] using p
  | succ k ih =>
    let c := g a + (k:F)*(5*L)
    have e : g a + (↑(k+1):F)*(5*L) = c + 5*L := by
      unfold c; rw [Semiring.natCast_add,Semiring.natCast_one]; grind
    rw [e] at wide ⊢
    have past := ih (by change c < g b; grind)
    have q : c + 5*L < g b := wide
    have v : g a ≤ c + 5*L := by
      have nn : 0 ≤ (k:F) := by grind
      have := OrderedRing.mul_nonneg nn (show 0 ≤ 5*L by grind)
      unfold c; grind
    obtain ⟨i,j,hi,hj,low,high,d,di,dj⟩ := full _ ⟨a,ha,v⟩ ⟨b,hb,q⟩
    have diff := short i hi j hj d di dj
    let P := occupied r t g (fun x => x ≤ c + 2*L)
    let Q' := occupied r t g (fun x => c+4*L < x ∧ x ≤ c + 5*L + 2*L)
    let R' := occupied r t g (fun x => x ≤ c + 5*L + 2*L)
    have fresh : n ≤ K*(part s Q').length := by
      refine mass net h short hj ?_
      intro x hx; unfold Box at hx diff; grind
    have bound : (part s P).length + (part s Q').length ≤ (part s R').length := by
      apply nested net.left.nd
      · rintro i ⟨p,hp,pi,pb⟩
        exact ⟨p,hp,pi,by grind⟩
      · rintro i ⟨p,hp,pi,_,pb⟩
        exact ⟨p,hp,pi,pb⟩
      · rintro i ⟨p,hp,pi,pb⟩ ⟨k',hk',ki,kb,_⟩
        have pq := short p hp k' hk' i pi ki
        unfold Box at pq; grind
    have lock := Nat.mul_le_mul_left K bound
    change (k+1)*n ≤ K*(part s P).length at past
    change (k+1+1)*n ≤ K*(part s R').length
    rw [Nat.mul_add] at lock
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem width (net : Net r w s u t) (h : Heavy r s t K n)
    (short : Short r t g L) (lp : 0 ≤ L) (full : Crossed r t g)
    (sn : s.length ≤ n) (np : 0 < n) :
    ∀ i ∈ t, ∀ j ∈ t, Box ((K:F)*(5*L)) (g i - g j) := by
  have go (i) (hi : i ∈ t) (j) (hj : j ∈ t) : g j ≤ g i + (K:F)*(5*L) := by
    apply Classical.byContradiction
    intro bad
    have e := sweep net h short lp full hi hj K (by grind)
    have m := Nat.le_trans e (Nat.mul_le_mul_left K (Nat.le_trans (List.length_filter_le _ _) sn))
    rw [Nat.add_mul,Nat.one_mul] at m
    omega
  intro i hi j hj
  have a := go i hi j hj
  have b' := go j hj i hi
  unfold Box; grind

def Ink (w : Bank V E) (t : List E) (g a : E → F) (W : F) : Prop :=
  ∃ x y : V → F, ∀ e ∈ t, x (w.a e) < x (w.b e) ∧
    ∀ i, At w e i → Box W (x i) ∧ y i = g e*x i + a e

variable {a : E → F} {W : F}

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Ink.sub (ink : Ink w t g a W) (inc : z ⊆ t) : Ink w z g a W := by
  obtain ⟨x,y,h⟩ := ink
  exact ⟨x,y,fun _ he => h _ (inc he)⟩

theorem Ink.short (ink : Ink w t g a W)
    (dg : ∀ i ∈ t, ∀ j ∈ t, Box L (g i - g j)) : Short w t a (L*W) := by
  obtain ⟨x,y,h⟩ := ink
  intro i hi j hj l li lj
  obtain ⟨b1,k1⟩ := (h _ hi).2 l li
  have k2 := ((h _ hj).2 l lj).2
  have p := (dg _ hj _ hi).prod b1
  unfold Box at *; grind

theorem Ink.crossed (ink : Ink w t g a W) (live : Live w u t)
    (no : ¬ ∃ P, Split r w u t P) : Crossed r t g := by
  obtain ⟨x,y,h⟩ := ink
  intro c l h'
  apply Classical.byContradiction
  intro miss
  let P := fun e => g e ≤ c
  obtain ⟨m,hm,gt⟩ := h'
  refine no ⟨P,l,⟨m,hm,by unfold P;grind⟩,?_,?_⟩
  · intro i hi p j hj q v vi vj
    exact miss ⟨i,j,hi,hj,p,by unfold P at q;grind,v,vi,vj⟩
  · have strict : ∃ d : F, c < d ∧ ∀ j ∈ t, ¬P j → d < g j := by
      have aux (z : List E) : ∃ d : F, c < d ∧ ∀ j ∈ z, ¬P j → d < g j := by
        induction z with
        | nil => exact ⟨c+1,by grind,by simp⟩
        | cons j z ih =>
          obtain ⟨d,cd,cg⟩ := ih
          by_cases ok : ¬ P j → d < g j
          · refine ⟨d,cd,?_⟩
            intro i hi
            rcases List.mem_cons.mp hi with rfl|mi
            · exact ok
            · exact cg _ mi
          · unfold P at ok
            have p : c < g j ∧ g j ≤ d := by grind
            obtain ⟨v,vp,v2⟩ := scale_down (w:=2) (t:=g j-c) (by grind) (by grind)
            refine ⟨c+v,by grind,?_⟩
            intro i hi ni
            rcases List.mem_cons.mp hi with rfl|mi
            · grind
            · have := cg _ mi ni; grind
      exact aux t
    obtain ⟨d,cd,dg⟩ := strict
    apply rank_toll live (fun j => y j - d*x j)
    · intro e he g'
      have h1 := ((h _ he).2 _ (.inl rfl)).2
      have h2 := ((h _ he).2 _ (.inr rfl)).2
      have z1 : g e < d := by unfold P at g'; grind
      have z2 := OrderedRing.mul_pos (a:=d-g e) (b:=x (w.b e)-x (w.a e))
        (by grind) (by have := (h e he).1; grind)
      grind
    · intro e he g'
      have h1 := ((h _ he).2 _ (.inl rfl)).2
      have h2 := ((h _ he).2 _ (.inr rfl)).2
      have z1 := dg _ he g'
      have z2 := OrderedRing.mul_pos (a:=g e-d) (b:=x (w.b e)-x (w.a e))
        (by grind) (by have := (h e he).1; grind)
      grind

theorem collapse {M : F} (net : Net r w s u t)
    (s' : Heavy r s t K n) (u' : Heavy w u t K n)
    (sn : s.length ≤ n) (un : u.length ≤ n) (np : 0 < n)
    (first : Ink r t g a 1) (second : Ink w t a g W)
    (wp : 0 ≤ W) (tiny : ((K:F)*5)*((K:F)*5)*W < 1)
    (p : Crossed r t a) (q : Crossed w t g)
    (wide : ∀ i ∈ t, ∀ j ∈ t, Box M (g i - g j))
    (mp : 0 ≤ M) (peak : M = 0 ∨ ∃ i ∈ t, ∃ j ∈ t, g i - g j = M ∨ g i - g j = -M) :
    ∀ i ∈ t, ∀ j ∈ t, a i = a j ∧ g i = g j := by
  have kp : 0 ≤ (K:F) := by grind
  have right := width net s' (first.short wide) (by grind) p sn np
  have b : 0 ≤ (K:F)*(5*(M*1)) := OrderedRing.mul_nonneg kp (by grind)
  have left := width net.flip u' (second.short right) (OrderedRing.mul_nonneg b wp) q un np
  have zero : M = 0 := by
    rcases peak with hz|⟨i,hi,j,hj,hz⟩
    · exact hz
    · apply Classical.byContradiction
      intro ne
      have lt' := OrderedRing.mul_lt_mul_of_pos_right tiny (show 0 < M by grind)
      have bound := left _ hi _ hj
      unfold Box at bound
      grind
  intro i hi j hj
  have v := right _ hi _ hj
  have b' := wide _ hi _ hj
  rw [zero] at v b'
  unfold Box at v b'; grind

theorem separating (first : Ink r t g a 1) (second : Ink w t a g W)
    (wp : 0 ≤ W) (tiny : ((K:F)*5)*((K:F)*5)*W < 1)
    (distinct : ∀ i ∈ t, ∀ j ∈ t, a i = a j → g i = g j → i = j) :
    Decoupled r w t K := by
  intro l v z sub net n nz h h'
  apply Classical.byContradiction
  intro bad
  have p := (second.sub sub).crossed net.right
    (show ¬∃ P, Split r w v z P from fun x => bad (.inl x))
  have q := (first.sub sub).crossed net.left
    (show ¬∃ P, Split w r l z P from fun x => bad (.inr x))
  obtain ⟨M,mp,bx,peak⟩ := extreme (fun ij : E × E => g ij.1-g ij.2) (pairs z z)
  have high : M = 0 ∨ ∃ i ∈ z, ∃ j ∈ z, g i - g j = M ∨ g i - g j = -M := by
    rcases peak with hz|⟨b,hb,k⟩
    · exact .inl hz
    · obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp hb
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
      exact .inr ⟨i,hi,j,hj,k⟩
  have np : 0 < n := by
    have := net.left.area net.nd
    have ln : l.length ≤ n := Nat.le_max_left _ _
    by_cases zero : l.length = 0
    · rw [zero,Nat.zero_mul] at this; omega
    · omega
  have a1 := collapse net h h' (Nat.le_max_left _ _) (Nat.le_max_right _ _) np
    (first.sub sub) (second.sub sub) wp tiny p q
    (fun i hi j hj => bx (i,j) (pair_in hi hj)) mp high
  have one : ∀ i ∈ z, ∀ j ∈ z, i = j :=
    fun i hi j hj => distinct _ (sub hi) _ (sub hj) (a1 i hi j hj).1 (a1 i hi j hj).2
  have nd := net.nd
  cases z with
  | nil => simp at nz
  | cons i z =>
    cases z with
    | nil => simp at nz
    | cons j z =>
      exact (List.nodup_cons.mp nd).1 (by simp [one i (by simp) j (by simp)])

end
end Aperture101.Net
