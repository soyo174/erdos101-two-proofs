import ApertureRipple101
/- Uniform obstruction to freezing over an arbitrary field; bounded programmes on prescribed subwindows. -/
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
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

variable {Q:Nat} {o:Role}

def vacant (S:K→Prop) (k:Nat) (g h:V→K) (e:Quad V):=
  S (g (pick k .D e)) ∧ S (h (pick k .D e)) ∧
    ∀i:Role,i≠.D→¬Dep S (g (pick k i e))

theorem few_vacant (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D k:Nat):
    ∃N:Nat,∀ {s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      N≤s.length→Raw s t x y w R→∀S:K→Prop,Base S→
        D*count t (vacant S k x y)<s.length^2:=by
  obtain ⟨N,p⟩:=few_jets law cg bar cp R D k
  refine ⟨N,?_⟩
  intro s t x y w n r S b
  let l:=Array101.Hol.select t (vacant S k x y)
  have a:=r.restrict (v:=l) List.filter_sublist
  have m(e)(h:e∈l):vacant S k x y e:=(select_in h).2
  obtain ⟨U,g⟩:=launch (g:=x) (h:=y) (w':=w) (t:=l) (k:=k) (characteristic K) b
    (fun e h i=>a.sh e h _ (chosen _ e)) (fun _ h=>⟨(m _ h).1,(m _ h).2.1⟩)
    (fun _ h=>(m _ h).2.2)
  have z:=p n a U
  unfold count at z
  rw [List.filter_eq_self.mpr (fun e s=>decide_eq_true (g e s))] at z
  exact z

theorem no_kit (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D k:Nat):
    ∃N:Nat,∀ m:Nat,N≤m→∃q:Nat,∀ {s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {L:List (K×K)}, ¬kit k m D R x y w s t L (coffer cp q):=by
  obtain ⟨N,p⟩:=few_jets law cg bar cp R (D^3) k
  refine ⟨D*N+1,?_⟩
  intro m big
  apply Classical.byContradiction
  intro no
  have t (q:Nat):∃v:Snapshot V K,∃L:List (K×K),
      kit k m D R v.x v.y v.z v.s v.t L (coffer cp q) ∧ True:=by
    apply Classical.byContradiction
    intro u
    exact no ⟨q,fun {s t x y w L} r=>u ⟨⟨s,t,x,y,w⟩,L,r,True.intro⟩⟩
  obtain ⟨v,_,r,a,b,U,g⟩:=movable_selection cp m D k R (fun _=>True) t
  have Dp:0<D:=Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le
    (Nat.mul_pos (by omega) (by omega)) a)
  have b₀:N≤v.s.length:=by
    apply Nat.le_of_not_lt
    intro j
    have i:=Nat.le_trans a (Nat.mul_le_mul_left D (sides r.gr).2.2)
    have h:N<m:=Nat.lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right N Dp) big
    have u:=Nat.lt_of_lt_of_le j (Nat.le_refl N)
    have c:=Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left u Dp) (Nat.le_of_lt big)) (Nat.lt_trans j h)
    rw [Nat.mul_assoc,←Nat.pow_two] at c
    omega
  have u:=p b₀ r U
  unfold count at u
  rw [List.filter_eq_self.mpr (fun e s=>decide_eq_true (g e s))] at u
  have v₀:=Nat.mul_le_mul b b
  rw [←Nat.pow_two,show D*m*(D*m)=D*D*(m*m) by grind] at v₀
  have z:=Nat.le_trans v₀ (Nat.mul_le_mul_left (D*D) a)
  rw [show D*D*(D*v.t.length)=D^3*v.t.length by grind] at z
  omega

theorem catalogue (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D k:Nat):
    ∃N:Nat,∀ m:Nat,N≤m→∃q:Nat,∃F:List (K×K)→List K,
      (∀L,(F L).length≤q) ∧ ∀{s:List V} {t:List (Quad V)}
      {x y:V→K} {w:Quad V→K×K} {L:List (K×K)},
      Raw s t x y w R→s.length≤D*m→L.length≤D*m→
      D*count t (fun e=>sky x y (pick k .D e)∈L ∧ spare k x (F L) e)<m*m:=by
  obtain ⟨N,u⟩:=no_kit law cg bar cp R D k
  refine ⟨N,?_⟩
  intro m g
  obtain ⟨q,v⟩:=u m g
  refine ⟨total (cache cp q),coffer cp q,coffer_size cp q,?_⟩
  intro s t x y w L r b a
  let p:=fun e=>sky x y (pick k .D e)∈L ∧ spare k x (coffer cp q L) e
  let l:=Array101.Hol.select t p
  apply Nat.lt_of_not_ge
  intro d
  exact v (s:=s) (t:=l) (x:=x) (y:=y) (w:=w) (L:=L)
    ⟨r.restrict List.filter_sublist,d,b,a,fun _ h=>(select_in h).2⟩

end
end Aperture101.Motion
