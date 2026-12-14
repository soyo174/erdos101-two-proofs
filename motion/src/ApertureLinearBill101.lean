import ApertureNeighbours101
/- Present a dependence of right readings as a two-source linear test. -/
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

open Trace Drift
variable {S:K→Prop} {x y c d:K} {l:List K} {m:Nat} {X Y:Nat→K}

variable {q:Role} {cp:Supremum K} {seed:Nat→List (Meter V K)}
    {f g h:Meter V K} {M:List (Meter V K)}

variable {t b c₁ c₂ c₃ κ α β γ:K} {v:Role→K}
variable {L:Nat→List K}

variable {l':Role} {z':Nat→Quad V}

open Array101.Abel.Palette


abbrev Billet (V K:Type) := Meter V K × Meter V K

def linesum (b:List (Billet V K)) (n:Nat) (i j:V) : K :=
  match b with
  | []=>0
  | p::l=>p.1 n i * p.2 n j + linesum l n i j

def matched (A:Ultra) (z:Nat→Quad V) (q:Role) (z':Nat→Quad V) (r:Role)
    (l:List K) (b:List (Billet V K)) :=
  ∀p∈b,(∃c,Follows A (testedAt p.1 z q) c) ∧
    (∃d∈l,Follows A (testedAt p.2 z' r) d)

def listedPairs (M:List (Meter V K)) :=
  M.flatMap (fun f=>M.map (fun g=>(f,g)))

variable {b₁ b₂:List (Billet V K)}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_append (b u:List (Billet V K)) (n:Nat) (i j:V) :
    linesum (b++u) n i j=linesum b n i j+linesum u n i j := by
  induction b with
  | nil => simp [linesum];grind
  | cons r b ih =>
    rw [List.cons_append,linesum,ih,linesum]
    grind

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pair_iff {p:Billet V K} : p∈listedPairs M ↔ p.1∈M ∧ p.2∈M := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩:=List.mem_flatMap.mp h
    obtain ⟨d,i,e⟩:=List.mem_map.mp c
    rw [←e];exact ⟨b,i⟩
  intro h
  exact List.mem_flatMap.mpr ⟨_,h.1,List.mem_map.mpr ⟨_,h.2,rfl⟩⟩

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pairs_grow {M₁ M₂:List (Meter V K)} (p:M₁⊆M₂) : listedPairs M₁⊆listedPairs M₂ :=
  fun _ e=>pair_iff.mpr ⟨p (pair_iff.mp e).1,p (pair_iff.mp e).2⟩

theorem realizable (a:Span (knows cp seed A z q) l t)
    (right:∀v∈l,knows cp seed A z' l' v) :
    ∀u,knows cp seed A z q u→∃k b,
      b⊆listedPairs (library cp seed k) ∧ matched A z q z' l' l b ∧
      Follows A (fun n=>linesum b n (labels z q n) (labels z' l' n)) (u*t) := by
  have d:=known_base cp seed A z q
  have g:=library_grows cp seed
  induction a with
  | zero=>
    intro u _
    rw [Semiring.mul_zero]
    exact ⟨0,[],List.nil_subset _,by simp [matched],Follows.fixed A 0⟩
  | @use w b=>
    rintro u ⟨m,f,s,hf⟩
    obtain ⟨n,h,v,hh⟩:=right w b
    refine ⟨m+n,[(f,h)],?_,?_,?_⟩
    · intro p i
      rw [List.mem_singleton.mp i]
      exact pair_iff.mpr ⟨g m _ (by omega) s,g n _ (by omega) v⟩
    · intro p i
      rw [List.mem_singleton.mp i]
      exact ⟨⟨u,hf⟩,w,b,hh⟩
    · simp only [linesum,Semiring.add_zero]
      exact hf.prod hh
  | @sub u v _ _ e h=>
    intro s r
    obtain ⟨i,b,q₁,a₁,m⟩:=e s r
    obtain ⟨j,c,q₂,a₂,n⟩:=h (0-s) (d.sub d.zero r)
    refine ⟨i+j,b++c,?_,?_,?_⟩
    · intro p y
      rcases List.mem_append.mp y with x|x
      · exact pairs_grow (g i _ (by omega)) (q₁ x)
      · exact pairs_grow (g j _ (by omega)) (q₂ x)
    · intro p y
      rcases List.mem_append.mp y with x|x
      · exact a₁ p x
      · exact a₂ p x
    · rw [show s*(u-v)=s*u+(0-s)*v by grind]
      simp only [line_append]
      exact follows_add m n
  | @smul x c h _ e=>
    intro u p
    rw [←Semiring.mul_assoc]
    exact e _ (d.mul p h)


theorem bounded_terms (cp:Supremum K) (a:matched A z q z' l' l b₁) :
    ∃m:Nat,A.p (fun n=>∀p∈b₁,Box (m:K) (p.1 n (labels z q n))) := by
  induction b₁ with
  | nil=>exact ⟨0,A.all (by simp)⟩
  | cons p b ih=>
    obtain ⟨t,r⟩:=(a p (List.mem_cons_self ..)).1
    obtain ⟨m,v⟩:=ih (fun _ u=>a _ (List.mem_cons_of_mem _ u))
    obtain ⟨d,o⟩:=Sundial.arch cp (Net.rad t+1)
    refine ⟨m+d,A.more (A.both v (r _ OrderedRing.zero_lt_one)) ?_⟩
    intro n h w u
    rw [Semiring.natCast_add]
    have y:=cast_le (K:=K) (Nat.zero_le m)
    have i:=cast_le (K:=K) (Nat.zero_le d)
    rcases List.mem_cons.mp u with rfl|s
    · have e:=h.2
      unfold testedAt at e
      unfold labels
      unfold Net.rad at o
      unfold Box at *
      grind
    have e:=h.1 w s
    unfold Box at *
    grind

def linearScan (b:List (Billet V K)) (g:Meter V K) (m:Nat) : Scan V :=
  fun n j u v=>(∀p∈b,Box (m:K) (p.1 n u)) ∧ Box (tiny K j) (linesum b n u v-g n v)

variable {α₁ β₁:RayID V}

theorem linear_hit (h:A.p (fun n=>∀p∈b₁,Box (m:K) (p.1 n (α₁ n))))
    (l:Follows A (fun n=>linesum b₁ n (α₁ n) (β₁ n)) x)
    (r:Follows A (fun n=>g n (β₁ n)) x) :
    parallelHit A (linearScan b₁ g m) α₁ β₁ := by
  intro k
  have y:=l.sub r
  rw [show x-x=0 by grind] at y
  refine A.more (A.both h (y _ (tiny_pos K k))) ?_
  intro n u
  refine ⟨k,Nat.le_refl _,u.1,?_⟩
  have v:=u.2
  unfold Box at *
  grind

theorem tiny_after (cp:Supremum K) (p:0<x) : ∃m:Nat,∀r:Nat,m≤r→tiny K r<x := by
  obtain ⟨m,h⟩:=Sundial.arch cp x⁻¹
  refine ⟨m,?_⟩
  intro r d
  apply invsmall p
  have := cast_le (K:=K) d
  rw [Semiring.natCast_succ]
  grind

theorem linear_read (cp:Supremum K) (h:parallelHit A (linearScan b₁ g m) α₁ β₁) :
    A.p (fun n=>∀p∈b₁,Box (m:K) (p.1 n (α₁ n))) ∧
    Follows A (fun n=>linesum b₁ n (α₁ n) (β₁ n)-g n (β₁ n)) 0 := by
  refine ⟨A.more (h 0) (by rintro n ⟨_,_,d,_⟩;exact d),?_⟩
  intro d p
  obtain ⟨r,v⟩:=tiny_after cp p
  apply A.more (h r)
  rintro n ⟨j,k,_,u⟩
  have :=v j k
  unfold Box at *
  grind

def echoMeter (u:RayID V) (f:Meter V K) : Meter V K := fun n _=>f n (u n)

theorem relay_readings (h:A.p (fun n=>∀p∈b₁,Box (m:K) (p.1 n (α₁ n))))
    (feed:∀p∈b₁,∃r,echoMeter α₁ p.1∈seed r)
    (a:matched A z q z' l' l b₁) :
    ∃t,Span (permanent cp seed A) l t ∧
      Follows A (fun n=>linesum b₁ n (α₁ n) (labels z' l' n)) t := by
  induction b₁ with
  | nil=>exact ⟨0,.zero,Follows.fixed A _⟩
  | cons p b ih=>
    have d : A.p (fun n=>Box (m:K) (p.1 n (α₁ n))) :=
      A.more h (fun _ i=>i p (List.mem_cons_self ..))
    obtain ⟨x,e⟩:=Germ.bounded cp d
    obtain ⟨r,t⟩:=feed p (List.mem_cons_self ..)
    have g:permanent cp seed A x:=fun z q=>known_seed (m:=r) (z:=z) (q:=q) t e
    obtain ⟨y,o,s⟩:=(a p (List.mem_cons_self ..)).2
    obtain ⟨w,v,u⟩:=ih (A.more h (fun _ t _ b=>t _ (List.mem_cons_of_mem _ b)))
      (fun _ b=>feed _ (List.mem_cons_of_mem _ b)) (fun _ b=>a _ (List.mem_cons_of_mem _ b))
    exact ⟨x*y+w,(Span.smul g (.use o)).add v,follows_add (e.prod s) u⟩

theorem constant_relation (h:parallelHit A (linearScan b₁ g m) α₁ (labels z' l'))
    (feed:∀p∈b₁,∃r,echoMeter α₁ p.1∈seed r)
    (a:matched A z q z' l' l b₁) (b:Follows A (testedAt g z' l') x) :
    Span (permanent cp seed A) l x := by
  obtain ⟨small,lim⟩:=linear_read cp h
  obtain ⟨t,s,v⟩:=relay_readings (cp:=cp) small feed a
  have e:=same_limit (v.sub b) lim rfl
  rw [show x=t by grind]
  exact s

end
end Aperture101.Meridian
