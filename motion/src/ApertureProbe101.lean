import ApertureAsylum101
/- Fencing arbitrary approximate per-label predictions. The predictors may depend on the entire finite chart. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

abbrev Meter (V K:Type) := Nat→V→K

def testedAt (f:Meter V K) (z:Nat→Quad V) (q:Role) :=
  fun n=>f n (name q (z n))

def predicts (A:Ultra) (R:Nat→Sheet V K B D) (f g h:Meter V K)
    (z:Nat→Quad V) :=
  ∃t c:K, 0<c ∧ Follows A (fun n=>tau (R n) (z n)) t ∧
      Follows A (testedAt f z .A) (c*(t-1)) ∧
      Follows A (testedAt g z .B) (c*t) ∧ Follows A (testedAt h z .C) c

def raise (h:Meter V K) : Meter V K :=
  fun n i=>if 0<h n i then h n i else 1

theorem raise_pos (h:Meter V K) (n:Nat) (i:V) : 0<raise h n i := by
  unfold raise;split <;> grind

theorem calibrate {f g h:Meter V K} (a:Active A R z)
    (l:predicts A R f g h z) (d:0<ε) (hb:0<B) :
    A.p (fun n=>calibrated (R n).x (raise h n) (f n) (g n) ε (z n)) := by
  obtain ⟨t,c,pc,b,u,v,w⟩ := l
  obtain ⟨κ,vκ,bκ⟩ := scale_down (w:=2) (by grind) pc
  have p := OrderedRing.mul_pos d vκ
  have i := (w.prod (b.sub (Follows.fixed A 1))).sub u
  have j := (w.prod b).sub v
  have bd :(0:K)<(B:K) := by
    cases B
    · omega
    rw [Semiring.natCast_succ];grind
  apply A.more (A.both a (A.both (w κ vκ) (A.both (i _ p) (j _ p))))
  rintro n ⟨m,a,r,s⟩
  have low : κ≤h n (z n).c := by
    change Box κ (h n (z n).c - c) at a
    unfold Box at a
    grind
  have yes : raise h n (z n).c=h n (z n).c :=
    if_pos (Std.lt_of_lt_of_le vκ low)
  have rad : ε*κ≤ε*raise h n (z n).c :=
    OrderedRing.mul_le_mul_of_nonneg_left (yes ▸ low) (Std.le_of_lt d)
  have he := (R n).all.sub.subset m
  have gr := (R n).all.arena
  have va := (revisit_eq (slot:=Quad.a) gr.graph gr.gap gr.box d bd (.inl rfl) he).2
  have vb := (revisit_eq (slot:=Quad.b) gr.graph gr.gap gr.box d bd (.inr rfl) he).2
  have ne : (Quad.b:Quad V→V)≠Quad.a := by
    intro eq
    have x := congrFun eq (z n)
    have y : (R n).x (z n).a+1≤(R n).x (z n).b := (gr.gap _ he _ he).1
    grind
  rw [if_pos rfl] at va
  rw [if_neg ne] at vb
  unfold calibrated
  rw [unscaled_report gr.gap (raise h n) _ he,unscaled_report gr.gap (raise h n) _ he,va,vb]
  constructor
  · apply Box.widen _ rad
    change Box (ε*κ) (testedAt h z .C n * (tau (R n) (z n)-1) -
        testedAt f z .A n-(c*(t-1)-c*(t-1))) at r
    rw [yes]
    change Box (ε*κ) (testedAt h z .C n * (tau (R n) (z n)-1) - testedAt f z .A n)
    unfold Box at r ⊢
    grind
  · apply Box.widen _ rad
    rw [yes]
    change Box (ε*κ) (testedAt h z .C n * (tau (R n) (z n)-0) - testedAt g z .B n)
    unfold Box at s ⊢
    grind


theorem predictions_sparse (c:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (f g h:Meter V K) :
    Fence A R (predicts A R f g h) := by
  intro Q hp
  obtain ⟨m,_,v⟩ := c.weighted bar cp (4*D) Q (Nat.mul_pos (by decide) hd) hp
  have bd :(0:K)<(B:K) := by
    cases B
    · omega
    rw [Semiring.natCast_succ];grind
  obtain ⟨δ,dp,t⟩ := v _ bd
  refine ⟨fun n=>calibrated (R n).x (raise h n) (f n) (g n) δ,A.tails ⟨m,?_⟩,
    fun _ x u=>calibrate x u dp hb⟩
  intro n b
  have a := (R n).all
  have gr := a.arena.graph
  have sub := gr.restrict (List.Sublist.refl _) a.sub
    (fun _ i=>gr.g.vertices _ (a.sub.subset i))
  have sh : Shines (R n).W (R n).x (R n).y (R n).Z :=
    fun _ i=>a.arena.shines _ (a.sub.subset i)
  have gp : Gap dots (R n).W (R n).x :=
    fun _ i _ v=>a.arena.gap _ (a.sub.subset i) _ (a.sub.subset v)
  exact t (Nat.le_trans b (Nat.le_trans (Nat.le_succ _) (l n)))
    a.dense sub a.thin sh gp a.arena.box _ _ _ (raise_pos _ _)

def seen (A:Ultra) (U:Nat→List (Meter V K)) (z:Nat→Quad V) (q:Role) (x:K) :=
  ∃j,∃f∈U j,Follows A (testedAt f z q) x

def clearAt (A:Ultra) (U:Nat→List (Meter V K)) (z:Nat→Quad V) (t:K) :=
  ∀c:K,0<c → seen A U z .C c → seen A U z .A (c*(t-1)) → seen A U z .B (c*t) → False

def probe (A:Ultra) (R:Nat→Sheet V K B D) (U:Nat→List (Meter V K)) (j:Nat) (z:Nat→Quad V) :=
  ∃f∈U j,∃g∈U j,∃h∈U j,predicts A R f g h z

theorem probe_sparse (c:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (U:Nat→List (Meter V K)) (j:Nat) :
    Fence A R (probe A R U j) :=
  Fence.finite (U:=fun f z=>∃g∈U j,∃h∈U j,predicts A R f g h z) (U j) fun f _=>
    Fence.finite (U:=fun g z=>∃h∈U j,predicts A R f g h z) (U j) fun g _=>
      Fence.finite (U:=fun h=>predicts A R f g h) (U j) fun h _=>
        predictions_sparse c bar cp l hd hb f g h


def Growing (U:Nat→List I) := ∀i j:Nat,i≤j→U i⊆U j

theorem shelter (c:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) {S:K→Prop} (u:Trace.Base S)
    (g:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (L:Nat→GermTest V) (d:∀j,Fence A R (L j))
    {U:Nat→List (Meter V K)} (h:Growing U) :
    ∃(z:Nat→Quad V) (a:List Key→K), A.p (fun n=>P n (z n)) ∧ Orbit A S R g p z a ∧
      (∀w j,¬L j (path R z w)) ∧ ∀w,clearAt A U (path R z w) (a w) := by
  obtain ⟨z,a,y,o,x⟩ := sanctuary c bar cp l hd hb u g hp few
    (fun j f=>L j f ∨ probe A R U j f)
    (fun j=>(d j).or (probe_sparse c bar cp l hd hb U j))
  refine ⟨z,a,y,o,fun w j m=>x w j (.inl m),?_⟩
  rintro w t p ⟨k,c,u,v⟩ ⟨i,a,b,r⟩ ⟨j,f,e,s⟩
  exact x w (k+i+j) (.inr ⟨a,h i _ (by omega) b,f,h j _ (by omega) e,
    c,h k _ (by omega) u,_,t,p,o.track w,r,s,v⟩)

end
end Aperture101.Meridian
