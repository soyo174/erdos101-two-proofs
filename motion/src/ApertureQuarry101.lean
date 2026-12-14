import ApertureChalk101
/- A row ultrafilter whose every event is dense on arbitrarily large boards. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
open CapVal101 CapViewAD101
open Array101.Hol
open Array101.OrderCut hiding pick
variable {A B:Ultra} {P Q:Nat→Prop}
namespace Census

theorem contain (a:Wide):∃u:Ultra,Wide.Le a u.toWide:=by
  let T:={b:Wide // Wide.Le a b}
  let le:T→T→Prop:=fun b c=>Wide.Le b.val c.val
  let valley (s:T→Prop) (z:Wide):Prop:=z=a ∨ ∃b:T,s b ∧ b.val=z
  let sup (s:T→Prop):T:=by
    by_cases ws:Chain le s
    · have w:Chain Wide.Le (valley s):=by
        rintro _ (rfl|⟨x,hx,rfl⟩) _ (rfl|⟨y,hy,rfl⟩)
        · exact .inl (Wide.refl _)
        · exact .inl y.property
        · exact .inr x.property
        exact ws _ hx _ hy
      exact ⟨Wide.up (valley s),Wide.ub _ w _ (Or.inl rfl)⟩
    exact ⟨a,Wide.refl _⟩
  let up (b:T):T:=⟨Wide.step b.val,Wide.trans b.property (Wide.inc b.val)⟩
  have chain (s:T→Prop) (ws:Chain le s):Chain Wide.Le (valley s):=by
    rintro _ (rfl|⟨x,hx,rfl⟩) _ (rfl|⟨y,hy,rfl⟩)
    · exact .inl (Wide.refl _)
    · exact .inl y.property
    · exact .inr x.property
    exact ws _ hx _ hy
  have u:∀s,Chain le s→∀b,s b→le b (sup s):=by
    intro s w b h
    unfold sup;rw [dif_pos w]
    exact Wide.ub _ (chain _ w) _ (Or.inr ⟨_,h,rfl⟩)
  have l:∀s,Chain le s→∀b,(∀c,s c→le c b)→le (sup s) b:=by
    intro s w b h
    unfold sup;rw [dif_pos w]
    apply Wide.lb _ (chain _ w)
    rintro _ (rfl|⟨x,hx,rfl⟩)
    · exact b.property
    exact h x hx
  obtain ⟨b,h⟩:=Trace.fixed le (fun x=>Wide.refl _) (fun p q=>Wide.trans p q)
    (fun p q=>Subtype.ext (Wide.anti p q)) sup up u l (fun _=>Wide.inc _)
  have eq:Wide.step b.val=b.val:=congrArg Subtype.val h
  refine ⟨⟨b.val,?_⟩,b.property⟩
  intro P
  apply Classical.byContradiction; intro no
  have x:∃Q,Wide.lacks b.val Q:=⟨P,fun n=>no (.inl n),fun n=>no (.inr n)⟩
  have t:(Wide.step b.val).p (choose x):=by
    rw [Wide.step,dif_pos x]
    exact b.val.tails ⟨0,fun _ _ e=>e⟩
  rw [eq] at t
  exact (choose_spec x).1 t

structure Deck (V:Type) where
  s:Nat→List V
  t:Nat→List (Quad V)
  dec:∀n,n<(s n).length
  nd:∀n,(s n).Nodup
  marks:∀n,(t n).Nodup
  link:∀n,∀i j:Role,i≠j→Net.Links (s n) (t n) (name i) (name j)
  size:∃D:Nat,∀n,(s n).length^2≤D*(t n).length

namespace Deck
variable {L:Deck V}

def zipN (n j:Nat):=(n+j)*(n+j)+n

theorem zip_inj {a b c d:Nat} (p:zipN a b=zipN c d):a=c ∧ b=d:=by
  have strict (i j m n:Nat) (lt:i+j<m+n):zipN i j<zipN m n:=by
    have x:=Nat.mul_self_le_mul_self (show i+j+1≤m+n by omega)
    unfold zipN
    grind
  have h:a+b=c+d:=by
    have x:¬a+b<c+d:=fun u=>Nat.ne_of_lt (strict _ _ _ _ u) p
    have y:¬c+d<a+b:=fun u=>Nat.ne_of_lt (strict _ _ _ _ u) p.symm
    omega
  unfold zipN at p
  rw [h] at p
  omega

def code (L:Deck V) (n:Nat) (e:Quad V):=zipN n ((L.t n).idxOf e)

theorem code_inj {x y:Quad V} (h:x∈L.t m) (g:y∈L.t n)
    (eq:L.code m x=L.code n y):m=n ∧ x=y:=by
  obtain ⟨rfl,u⟩:=zip_inj eq
  refine ⟨rfl,?_⟩
  rw [←List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h),
    ←List.getElem_idxOf (List.idxOf_lt_length_iff.mpr g)]
  grind

def mass (L:Deck V) (P:Nat→Prop) (n:Nat):Nat:=count (L.t n) (fun e=>P (L.code n e))
def Rare (L:Deck V) (P:Nat→Prop):Prop:=
  ∀D:Nat,∃N:Nat,∀n,N≤n→ D*L.mass P n<(L.s n).length^2

theorem small_skip {P Q:Nat→Prop} (h:L.Rare P) (l:∀n,Q n→P n):L.Rare Q:=by
  intro D
  obtain ⟨N,p⟩:=h D
  exact ⟨N,fun n hn=>Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left D (count_mono _ (fun _ _ m=>l _ m))) (p n hn)⟩

theorem mass_zero (h:∀n,∀e∈L.t n,¬P (L.code n e)) (n:Nat):L.mass P n=0:=by
  unfold mass count
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro e me
  exact fun a=>h n e me (of_decide_eq_true a)

def many (L:Deck V):Wide where
  p P:=L.Rare (fun n=>¬P n)
  tails:=by
    rintro P ⟨N,h⟩ D
    refine ⟨N,?_⟩
    intro n u
    have v:L.mass (fun n=>¬P n) n=0:=by
      unfold mass count
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      intro e _
      have hi:P (L.code n e):=h _ (by unfold code zipN;omega)
      simp [hi]
    rw [v,Nat.mul_zero]
    exact Nat.pow_pos (by have:=L.dec n;omega)
  no:=by
    intro b
    obtain ⟨D,p⟩:=L.size
    obtain ⟨N,k⟩:=b D
    have t:=k N (Nat.le_refl _)
    unfold mass at t
    rw [ray_full (fun _ _=>id)] at t
    exact Nat.not_lt_of_le (p N) t
  both:=by
    intro P Q a b D
    obtain ⟨N,u⟩:=a (2*D)
    obtain ⟨M,v⟩:=b (2*D)
    refine ⟨N+M,?_⟩
    intro n l
    have e:L.mass (fun i=>¬(P i∧Q i)) n ≤
        L.mass (fun i=>¬P i) n+L.mass (fun i=>¬Q i) n:=by
      exact Radar.count_union (L.t n) (p:=fun e=>¬(P (L.code n e)∧Q (L.code n e)))
        (q:=fun e=>¬P (L.code n e)) (w:=fun e=>¬Q (L.code n e)) (by grind)
    have j:=Nat.mul_le_mul_left D e
    rw [Nat.mul_add] at j
    have z:=u n (by omega)
    have t:=v n (by omega)
    rw [Nat.mul_assoc] at z t
    change D*L.mass (fun i=>¬(P i∧Q i)) n < (L.s n).length^2
    omega
  more:=fun _ _ h u=>small_skip h (fun n r s=>r (u n s))

def Thick (L:Deck V) (A:Ultra):Prop:=Wide.Le L.many A.toWide

theorem Thick.large (h:L.Thick A) (a:A.p P):¬L.Rare P:=by
  intro j
  have k:A.p (fun n=>¬P n):=h _ (small_skip j (by grind))
  exact A.no (A.more (A.both a k) (fun _ u=>u.2 u.1))

theorem Thick.focus (h:¬L.Rare P):∃A:Ultra,L.Thick A∧A.p P:=by
  have z:¬L.many.p (fun n=>¬P n):=fun k=>h (small_skip k (by grind))
  obtain ⟨u,l⟩:=contain (Wide.thicken L.many P z)
  exact ⟨u,fun _ e=>l _ (L.many.more e (fun _ q _=>q)),l _ (L.many.tails ⟨0,fun _ _ e=>e⟩)⟩

theorem Thick.initial (L:Deck V):∃A:Ultra,L.Thick A:=contain L.many

end Deck
end Census

end
end Aperture101.Motion
