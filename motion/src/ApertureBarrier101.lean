import ApertureCross101
/- Eight witness lines control at least three endpoints of each mark in a crossing ball. -/
namespace Aperture101.Radar
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V K M : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {i j : V} {e f z : Quad V} {r : Nat}

def trail (s : List V) (x y : V→K) (Z : Quad V→K×K) (z : Quad V) (Q : List (Quad V)) :=
  Net.part s fun i => ∃ f∈Q, meets x y Z z f i

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trail_len (a : ∀e∈Q, dist s x y Z z e≤r) :
    (trail s x y Z z Q).length ≤ Q.length*r := by
  induction Q with
  | nil =>
    have n : trail s x y Z z [] = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨e,he,_⟩ := (Net.mem.mp hi).2
      exact List.not_mem_nil he
    simp [n]
  | cons e Q ih =>
    have h : (trail s x y Z z (e::Q)).length ≤ dist s x y Z z e + (trail s x y Z z Q).length := by
      apply count_union
      rintro i _ ⟨f,hf,q⟩
      rcases List.mem_cons.mp hf with rfl|p
      · exact .inl q
      · exact .inr ⟨f,p,q⟩
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm (Q.length*r)]
    exact Nat.le_trans h (Nat.add_le_add (a e (by simp)) (ih fun f hf=>a f (by simp [hf])))

theorem rise {a b : K} (lo : a≤b) (sl : (Z f).1 ≤ (Z e).1) (lt : val Z f a < val Z e a) :
    val Z f b < val Z e b := by
  have pos := OrderedRing.mul_nonneg (show 0 ≤ (Z e).1-(Z f).1 by grind) (show 0 ≤ b-a by grind)
  unfold val at *
  grind

theorem interior {a b u : K} (au : a≤u) (ub : u≤b)
    (l : val Z f a < val Z e a) (h : val Z f b < val Z e b) :
    val Z f u < val Z e u := by
  rcases Std.le_total (a:=(Z f).1) (b:=(Z e).1) with le|ge
  · exact rise au le l
  have pos := OrderedRing.mul_nonneg (show 0 ≤ (Z f).1-(Z e).1 by grind) (show 0 ≤ b-u by grind)
  unfold val at *
  grind

theorem no_pair {a b u : K} (au : a≤u) (ub : u≤b)
    (tu : tests P Q (fun g=>val Z g u)) (sl : tests P Q (fun g=>(Z g).1))
    (he : e∈P) (ha : (∀f∈Q,val Z e a<val Z f a) ∨ (∀f∈Q,val Z f a<val Z e a))
    (hb : (∀f∈Q,val Z e b<val Z f b) ∨ (∀f∈Q,val Z f b<val Z e b)) : False := by
  have ab := Std.le_trans au ub
  rcases ha with la|la <;> rcases hb with lb|lb
  · obtain ⟨f,hf,le⟩ := (tu _ he).2
    have := interior au ub (la _ hf) (lb _ hf)
    grind
  · obtain ⟨f,hf,le⟩ := (sl _ he).1
    have h := rise ab le (la _ hf)
    have := lb _ hf
    grind
  · obtain ⟨f,hf,le⟩ := (sl _ he).2
    have h := rise ab le (la _ hf)
    have := lb _ hf
    grind
  · obtain ⟨f,hf,le⟩ := (tu _ he).1
    have := interior au ub (la _ hf) (lb _ hf)
    grind


theorem unseen (hi : i∈s) (miss : i∉trail s x y Z z Q)
    (pos : y i = val Z e (x i)) :
    (∀ f∈Q,val Z e (x i)<val Z f (x i)) ∨ (∀ f∈Q,val Z f (x i)<val Z e (x i)) := by
  have clear : ∀f∈Q, ¬meets x y Z z f i := fun f hf p => miss (Net.mem.mpr ⟨hi,f,hf,p⟩)
  by_cases le : val Z z (x i) ≤ y i
  · right;intro f hf;have h := clear f hf;unfold meets at h;grind
  · left;intro f hf;have h := clear f hf;unfold meets at h;grind

def inside (x : V→K) (t : List (Quad V)) (a b c : K) :=
  ∀e∈t,∀i j, attends e i → attends e j → i≠j → x i≤x j →
    (x i≤a ∧ a≤x j) ∨ (x i≤b ∧ b≤x j) ∨ (x i≤c ∧ c≤x j)

theorem pivots (sep : Gap Net.dots t x) : ∃a b c, inside x t a b c := by
  by_cases nt : t=[]
  · exact ⟨0,0,0,by simp [inside,nt]⟩
  obtain ⟨p,hp,up⟩ := high nt (fun g=>x g.a)
  obtain ⟨q,hq,uq⟩ := high nt (fun g=>x g.b)
  obtain ⟨r,hr,ur⟩ := high nt (fun g=>x g.c)
  refine ⟨x p.a,x q.b,x r.c,?_⟩
  intro e he i j i' j' ne lo
  have a := (sep p hp e he).1
  have b := (sep q hq e he).2.1
  have c := (sep r hr e he).2.2
  have d := up _ he
  have f := uq _ he
  have g := ur _ he
  simp only [Net.dots] at a b c
  unfold attends at *
  grind

def Core (P : List (Quad V)) (C : List V) :=
  ∀e∈P,∀i j, attends e i → attends e j → i≠j → i∈C ∨ j∈C

theorem barrier (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) (sub : P⊆t) (bd : ∀e∈P, dist s x y Z z e≤r) :
    ∃C⊆s, C.Nodup ∧ C.length ≤ 8*r ∧ Core P C := by
  obtain ⟨a,b,c,cover⟩ := pivots sep
  obtain ⟨Q,inc,bound,sl,A,B,C⟩ := eight P (fun f=>(Z f).1)
    (fun f=>val Z f a) (fun f=>val Z f b) (fun f=>val Z f c)
  refine ⟨trail s x y Z z Q, Net.sub _ _,Net.cell g.nv,Nat.le_trans
    (trail_len fun f hf => bd f (inc hf)) (Nat.mul_le_mul_right _ bound),?_⟩
  intro e he
  have yes : ∀i j, attends e i → attends e j → i≠j → x i≤x j →
      i∈trail s x y Z z Q ∨ j∈trail s x y Z z Q := by
    intro i j ie je ne le
    apply Classical.byContradiction
    intro h
    have il := unseen (incident_mem g (sub he) ie) (fun k=> h (.inl k))
      (e:=e) (sh e (sub he) i ie)
    have jl := unseen (incident_mem g (sub he) je) (fun k=> h (.inr k))
      (e:=e) (sh e (sub he) j je)
    rcases cover _ (sub he) i j ie je ne le with ⟨a1,a2⟩|⟨b1,b2⟩|⟨c1,c2⟩
    · exact no_pair a1 a2 A sl he il jl
    · exact no_pair b1 b2 B sl he il jl
    · exact no_pair c1 c2 C sl he il jl
  intro i j ie je ne
  rcases Std.le_total (a:=x i) (b:=x j) with le|ge
  · exact yes i j ie je ne le
  · exact or_comm.mp (yes j i je ie (Ne.symm ne) ge)

end
end Aperture101.Radar
