import PaletteSections101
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

def zone (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (r:Nat) (e:Quad V) := cellAt r (stamp s t x y (Z e))

def block (P:List (Quad V)) (c:Quad V→Point) (p:Point) := part P (fun f=>c f=p)

def stock (P:List (Quad V)) (c:Quad V→Point) (piles:Point→List (Piece V))
    (event:Piece V→Prop) :=
  part P fun e=>∃a∈piles (c e), e∈a.2 ∧ event a

theorem slot_diameter (r:Nat) (pr:0<r) {u v:Point}
    (a:cellAt r u=cellAt r v) : Near r u v := by
  have close (i j:Nat) (h:i/r=j/r) : Close r i j := by
    have x := Nat.lt_mul_div_succ i pr
    have y := Nat.lt_mul_div_succ j pr
    have q := Nat.mul_div_le i r
    have w := Nat.mul_div_le j r
    rw [Nat.mul_add,Nat.mul_one,h] at x
    rw [Nat.mul_add,Nat.mul_one] at y
    rw [h] at q
    unfold Close;omega
  exact ⟨close _ _ (congrArg Prod.fst a),close _ _ (congrArg Prod.snd a)⟩

structure Districts (s:List V) (P:List (Quad V)) (c:Quad V→Point)
    (x y : V→K) (Z:Quad V→K×K) (A H G k' r:Nat)
    (piles:Point→List (Piece V)) : Prop where
  cut : ∀p, Partition (support s (block P c p)) (block P c p) x y Z (A:K) G k' (piles p)
  bound : ∀p,(support s (block P c p)).length ≤ budget A H*r

theorem districts (q:Raw s t x y Z (A:K)) (pa:0<A)
    (d:P.Sublist t) (ok:∀f∈P,AtMark s t x y Z (A:K) H f)
    (r:Nat) (pr:0<r) (G k':Nat) (pk:0<k') :
    ∃piles, Districts s P (zone s t x y Z r) x y Z A H G k' r piles := by
  let c := zone s t x y Z r
  have pick (p : Point) : (support s (block P c p)).length ≤ budget A H*r ∧
      ∃L:List (Piece V),Partition (support s (block P c p)) (block P c p) x y Z (A:K) G k' L := by
    have sub : (block P c p).Sublist P := List.filter_sublist
    apply cell_sections q pa (sub.trans d) (fun _ m=>ok _ (sub.subset m)) r pr _ G k' pk
    exact fun _ e _ f=>slot_diameter r pr ((mem.mp e).2.trans (mem.mp f).2.symm)
  exact ⟨fun p=>choose (pick p).2,fun p=>choose_spec (pick p).2,fun p=>(pick p).1⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.limit (g:Districts s P c x y Z A H G k' r piles)
    (p:Point) : (piles p).length ≤ budget A H*r/(k'+1) := by
  have h := (g.cut p).cap
  exact (Nat.le_div_iff_mul_le (by omega)).mpr
    (Nat.le_trans h.1 (Nat.le_trans h.2.1 (g.bound _)))

theorem stock_loss (sub:L.Sublist P) (event:Piece V→Prop) :
    (stock P c piles event).length ≤ (stock L c piles event).length+(P.length-L.length) := by
  let f := fun e=>∃a∈piles (c e), e∈a.2 ∧ event a
  have a := balance P f
  have b := balance L f
  have v : (part L (fun e=>¬f e)).length≤(part P (fun e=>¬f e)).length :=
    (List.Sublist.filter _ sub).length_le
  change (part P f).length ≤ (part L f).length+(P.length-L.length)
  omega

theorem stockBadge (L:List (Quad V)) (c:Quad V→Point) (piles:Point→List (Piece V))
    (event:Piece V→Prop) :
    ∃badge:Quad V→Piece V,∀e∈stock L c piles event,
      badge e∈piles (c e) ∧ e∈(badge e).2 ∧ event (badge e) := by
  have p (e:Quad V) : ∃a:Piece V,e∈stock L c piles event →
      a∈piles (c e) ∧ e∈a.2 ∧ event a := by
    by_cases hit:e∈stock L c piles event
    · obtain ⟨a,m,q⟩ := (mem.mp hit).2
      exact ⟨a,fun _=>⟨m,q⟩⟩
    exact ⟨([],[]),fun m=>(hit m).elim⟩
  exact ⟨fun e=>choose (p e),fun e=>choose_spec (p e)⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.spend (g:Districts s P c x y Z A H G k' r piles) (p:Point) :
    2*G*(block P c p).length ≤ 2*G*((piles p).flatMap Prod.snd).length +
      (budget A H*r)*(budget A H*r) + 2*G*k'*(budget A H*r) := by
  have b := g.bound p
  exact Nat.le_trans (g.cut p).cost
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul b b))
      (Nat.mul_le_mul_left _ b))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.hits (g:Districts s P c x y Z A H G k' r piles)
    (s0:List Point) (all:∀e∈P,c e∈s0) (z:s0.Nodup) :
    2*G*P.length ≤ 2*G*(stock P c piles (fun _=>True)).length +
      s0.length*((budget A H*r)*(budget A H*r)+2*G*k'*(budget A H*r)) := by
  let W := stock P c piles (fun _=>True)
  let D := (budget A H*r)*(budget A H*r)+2*G*k'*(budget A H*r)
  have first : P.length ≤ mass s0 (fun p=>(block P c p).length) := by
    have test : mass P (fun _=>1) ≤ mass P (fun e=>mass s0 (fun p=>tick (c e=p))) := by
      apply mass_mono
      intro e m
      rw [Harvest.mtick]
      exact List.length_pos_of_mem (mem.mpr ⟨all _ m,rfl⟩)
    rw [mass_const,Nat.mul_one,Harvest.flip] at test
    simp only [Harvest.mtick] at test
    exact test
  have second : mass s0 (fun p=>(block W c p).length) ≤ W.length := by
    have test : mass W (fun e=>mass s0 (fun p=>tick (c e=p))) ≤ mass W (fun _=>1) := by
      apply mass_mono
      intro e _
      rw [Harvest.mtick]
      exact Nat.le_trans ((cell z).length_le_of_subset (l₂:=[c e]) (fun _ m=>
        List.mem_singleton.mpr (mem.mp m).2.symm)) (by simp)
    rw [mass_const,Nat.mul_one,Harvest.flip] at test
    simp only [Harvest.mtick] at test
    exact test
  have aug (l:List Point) : mass l (fun p=>2*G*(block W c p).length+D)=
      2*G*mass l (fun p=>(block W c p).length) + l.length*D := by
    induction l with
    | nil=>simp [CapAD101.mass_nil]
    | cons i l ih=>
      rw [CapAD101.mass_cons,CapAD101.mass_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul,
        Nat.mul_add (2*G) (block W c i).length]
      omega
  have test : mass s0 (fun p=>2*G*(block P c p).length) ≤
      mass s0 (fun p=>2*G*(block W c p).length+D) := by
    apply mass_mono
    intro p _
    have sub : ((piles p).flatMap Prod.snd).length ≤ (block W c p).length := by
      apply (g.cut p).marks.length_le_of_subset
      intro e m
      obtain ⟨a,u,v⟩ := List.mem_flatMap.mp m
      obtain ⟨b,w⟩ := mem.mp (((g.cut p).guests _ u).2.subset v)
      exact mem.mpr ⟨mem.mpr ⟨b,a,w.symm ▸ u,v,trivial⟩,w⟩
    rw [show D=(budget A H*r)*(budget A H*r)+2*G*k'*(budget A H*r) by rfl,←Nat.add_assoc]
    exact Nat.le_trans (g.spend _) (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ sub) _) _)
  rw [factoring,aug] at test
  exact Nat.le_trans (Nat.mul_le_mul_left _ first)
    (Nat.le_trans test (Nat.add_le_add_right (Nat.mul_le_mul_left _ second) _))

private theorem run (q : Quad V→Nat) (p : P≠[]) (pr : 0<r)
    (n : ∀e∈P,∀f∈P,Close k (q e) (q f)) :
    ∃l:List Nat,l.Nodup ∧ l.length=k/r+2 ∧ ∀e∈P,q e/r∈l := by
  obtain ⟨z,v,m⟩ := Radar.high p q
  let a := q z/r-(k/r+1)
  refine ⟨List.range' a (k/r+2),List.nodup_range',List.length_range',?_⟩
  intro e b
  have w := Nat.div_le_div_right (c:=r) (m e b)
  have u : q z/r < q e/r + k/r+2 := by
    apply Nat.div_lt_of_lt_mul
    have x := (n _ v _ b).1
    have y := Nat.lt_mul_div_succ (q e) pr
    have z := Nat.lt_mul_div_succ k pr
    rw [Nat.mul_add,Nat.mul_add]
    rw [Nat.mul_add,Nat.mul_one] at y z
    omega
  rw [List.mem_range']
  have tiny (a b c:Nat) (w:a≤b) (u:b<a+c+2) :
      ∃i,i<c+2 ∧ a=b-(c+1)+1*i := by
    exact ⟨a-(b-(c+1)),by omega⟩
  exact tiny _ _ _ w u

theorem axis_grid (q : Quad V→Point) (p:P≠[]) (pr:0<r)
    (n:∀e∈P,∀f∈P,Near k (q e) (q f)) :
    ∃l:List Point,l.Nodup ∧ l.length=(k/r+2)*(k/r+2) ∧ ∀e∈P,cellAt r (q e)∈l := by
  obtain ⟨l,z,g,u⟩ := run (k:=k) (fun e=>(q e).1) p pr (fun _ a _ b=>(n _ a _ b).1)
  obtain ⟨s,t,j,v⟩ := run (k:=k) (fun e=>(q e).2) p pr (fun _ a _ b=>(n _ a _ b).2)
  refine ⟨pairs l s,Net.pair_unique z t,?_,fun e m=>pair_in (u e m) (v e m)⟩
  have len (L:List Nat) : (pairs L s).length=L.length*s.length := by
    induction L with
    | nil=>simp [pairs]
    | cons i l ih=>
      unfold pairs at *
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [len,g,j]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.turnout (g:Districts s P c x y Z A H G k' r piles)
    (p:P≠[]) (pr:0<r) (q:Quad V→Point) (eq:∀e∈P,c e=cellAt r (q e))
    (n:∀e∈P,∀f∈P,Near k (q e) (q f)) :
    2*G*P.length ≤ 2*G*(stock P c piles (fun _=>True)).length +
      ((k/r+2)*(k/r+2))*((budget A H*r)*(budget A H*r)+2*G*k'*(budget A H*r)) := by
  obtain ⟨l,a,d,m⟩ := axis_grid q p pr n
  rw [←d]
  exact g.hits l (fun e h=>by rw [eq _ h];exact m e h) a

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.districts
#print axioms Aperture101.Burst.Meter.Districts.turnout