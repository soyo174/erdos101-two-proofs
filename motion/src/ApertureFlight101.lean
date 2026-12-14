import ApertureMotor101
import BirdField101
/- Against a field derivation, positive-frequency matching on a strong chart implies matching everywhere. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Bird (Travel still)
open Array101.Wave (Strong)
variable {t₁:List (Quad V)} {D₀:Diff T} {J₀:Nat} {M:Motor K}

theorem ground_of (r:Raw s t g h w' R) (b:Base T)
    (pos:∀p∈s,T (g p) ∧ T (h p)):
    ∀e∈t,T (w' e).1 ∧ T (w' e).2:=by
  intro e he
  have p:=pos (name .A e) (designate r.gr .A _ he)
  have q:=pos (name .B e) (designate r.gr .B _ he)
  have h':g e.a+1≤g e.b:=(r.gp e he e he).1
  exact decoded b (x:=g e.a) (y:=g e.b) (by grind) p.1 q.1
    ((r.sh _ he _ (chosen .A e)) ▸ p.2) ((r.sh _ he _ (chosen .B e)) ▸ q.2)

def tangentSet (M:Motor K) (D₀:Diff T) (g h:V→K) (p:V):=
  D₀.fn (g p)=M.X (g p) (h p) ∧ D₀.fn (h p)=M.Y (g p) (h p)

theorem relative (r:Raw s t g h w' R) (b:Base T) (D₀:Diff T)
    (pos:∀p∈s,T (g p) ∧ T (h p))
    (hm:∀i∈M.script8,T i):
    Travel t g w' (fun p=>M.current D₀ (g p) (h p)):=by
  constructor
  · intro e he
    let u:=(w' e).1
    let v:=(w' e).2
    let c:=D₀.fn u-M.m₀ u v
    let d:=D₀.fn v-M.b₀ u v
    have w:=ground_of r b pos _ he
    exact ⟨c,d,D₀.fn c+M.a₁ u v c d,D₀.fn d+M.a₂ u v c d,
      fun i=>M.current_eq D₀ b hm w.1 w.2 (pos _ (designate r.gr i _ he)).1
        (r.sh _ he _ (chosen i e)) rfl rfl⟩
  exact fun _ _ _ z=>M.current_zero D₀ b z.1 z.2

theorem rigid_set (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (J B:Nat) (bp:0<B):
    ∃N:Nat,∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {T:K→Prop} {D₀:Diff T} {M:Motor K},
      N≤s.length→Raw s t x y w R→Strong s t J→Base T→
      (∀p∈s,T (x p) ∧ T (y p))→s.length≤B*count s (tangentSet M D₀ x y)→
      ∀p∈s,tangentSet M D₀ x y p:=by
  obtain ⟨N,f⟩:=Array101.Bird.motion law cg bar cp R J B bp
  refine ⟨N,?_⟩
  intro s t x y w T D M n r j b pos m
  obtain ⟨E,a⟩:=grow (characteristic K) b D M.script8
  have sub:=Gen.sub T M.script8
  have p:=relative (M:=M) r (Gen.base T M.script8) E (fun i h=>
    ⟨sub (pos i h).1,sub (pos i h).2⟩) (fun _ k=>Gen.has _ k)
  have good (i:V) (h:i∈s):tangentSet M D x y i ↔
      still (fun u=>M.current E (x u) (y u)) i:=by
    simp only [tangentSet,Array101.Bird.still,Motor.current,a (pos i h).1,a (pos i h).2]
    grind
  have q:=f n r j p (Nat.le_trans m (Nat.mul_le_mul_left B
    (count_mono s (fun _ h=>(good _ h).mp))))
  exact fun i h=>(good _ h).mpr (q i h)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tangent_count (r:Raw s t g h w' R)
    (q:t₁.Sublist t) (D₀:Diff T) (M:Motor K) (k:Nat):
    count t₁ (behaves k g h (fun i=>D₀.fn (g i)) (fun i=>D₀.fn (h i))
      M.p M.q M.a M.b M.c M.d M.i M.j) ≤ count s (tangentSet M D₀ g h)^2:=by
  let l:=Array101.Hol.select s (tangentSet M D₀ g h)
  let u:=Array101.Hol.select t₁ (behaves k g h (fun i=>D₀.fn (g i)) (fun i=>D₀.fn (h i))
      M.p M.q M.a M.b M.c M.d M.i M.j)
  have i:u.Sublist t:=(show u.Sublist t₁ from List.filter_sublist).trans q
  have a:=seats r.gr k
  change u.length≤l.length^2
  rw [Nat.pow_two,←Net.prod_len]
  apply Array101.Abel.charge (f:=fun e=>(pick k .A e,pick k .B e)) (r.gr.nd.sublist i)
  · intro e he
    have m:=i.subset he
    have f:= (select_in he).2
    exact pair_in (Array101.Abel.selected.mpr ⟨a.ka e m,f .A (by simp)⟩)
      (Array101.Abel.selected.mpr ⟨a.kb e m,f .B (by simp)⟩)
  intro e he f hf eq
  exact a.ab e (i.subset he) f (i.subset hf) (congrArg Prod.fst eq) (congrArg Prod.snd eq)

omit [Field K] in
theorem seed_above {B m n:Nat} (a:m^2≤B*n^2):m≤B*n:=by
  by_cases b:B=0
  · subst B
    simp at a; simp [a]
  have v(k:Nat):=Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero b)
  have w:m^2≤(B*n)^2:=by
    simp only [Nat.pow_two] at a ⊢
    exact Nat.le_trans a (Nat.le_trans (v (B*(n*n))) (Nat.le_of_eq (by grind)))
  rw [Nat.pow_two,Nat.pow_two] at w
  exact Nat.le_of_not_lt (fun h=>Nat.not_le_of_lt (Nat.mul_lt_mul_of_lt_of_lt h h) w)

theorem rigid_field (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (J D k m:Nat) (dp:0<D):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t t₁:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {T:K→Prop} {D₀:Diff T} {f g:Role→ChartCoef K},
      N≤s.length→Raw s t x y w R→Strong s t J→Base T→(∀p∈s,T (x p) ∧ T (y p))→
      t₁.Sublist t→s.length^2≤D*t₁.length→cuts3 m f k t₁ x y (fun p=>D₀.fn (x p))→
      cuts3 m g k t₁ x y (fun p=>D₀.fn (y p))→∃M:Motor K,∀p∈s,tangentSet M D₀ x y p:=by
  obtain ⟨N,Q,np,qp,a⟩:=algebraic_motion law cg bar cp R D k m
  obtain ⟨H,v⟩:=rigid_set law cg bar cp R J (D*Q) (Nat.mul_pos dp qp)
  refine ⟨N+H,by omega,?_⟩
  intro s t l x y w T D₀ f g n r j b pos sub cost h₁ h₂
  have z:=r.restrict sub
  have q:=ground_of z b pos
  have star:complies l k x (fun p=>D₀.fn (x p)) (fun p=>D₀.fn (y p)) w
      (fun e=>D₀.fn (w e).1) (fun e=>D₀.fn (w e).2):=by
    intro e he i _
    have p:=(Array101.Bird.derivative D₀ b (q _ he).1 (q _ he).2
      (pos _ (designate z.gr (spinRole k i) _ he)).1
      (z.sh _ he _ (chosen (spinRole k i) e))).1
    unfold pick
    dsimp
    grind
  obtain ⟨u,v₀,A,B,c,d,i,j',w⟩:=a z (by omega) cost star h₁ h₂
  let M:Motor K:=⟨u,v₀,A,B,c,d,i,j'⟩
  refine ⟨M,v (by omega) r j b pos (seed_above ?_)⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans cost (Nat.mul_le_mul_left D
    (Nat.le_trans w (Nat.mul_le_mul_left Q (tangent_count r sub D₀ M k))))

end
end Aperture101.Motion
