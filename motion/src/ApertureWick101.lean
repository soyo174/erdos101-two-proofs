import ApertureHorner101
/- Uniform avoidance of moving polynomial equations is open on a fixed finite pattern. -/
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
variable {f:ChartCoef K} {F:Nat→ChartCoef K} {o:List ExpKey}
    {U:Nat→Quad V→List K} {L:Quad V→List K} {p:Nat}

def presented (o:List ExpKey) (f:ChartCoef K):Prop:=(∀i∈o,Box (1:K) (f i)) ∧ ∃i∈o,f i=1

theorem polish (p:∃i∈o,f i≠0):
    ∃a:K,presented o (fun i=>a*f i):=by
  obtain ⟨b,bp,v,z⟩:=extreme f o
  have u:b≠0:=by
    intro h
    obtain ⟨i,m,p⟩:=p
    have t:=v i m
    unfold Box at t
    grind
  obtain ⟨i,m,e⟩:=z.resolve_left u
  have no:f i≠0:=by grind
  refine ⟨(f i)⁻¹,?_,i,m,?_⟩
  · intro j w
    dsimp only
    rw [show (f i)⁻¹*f j=f j/f i by rw [Field.div_eq_mul_inv];grind]
    apply magnify no
    have t:=v _ w
    unfold Box at *
    unfold magnitude
    split <;> grind
  have:=Field.mul_inv_cancel no;grind

theorem polish_limit (cp:Supremum K) (u:A.p (fun n=>presented o (F n))) :
    ∃f:ChartCoef K,(∃i∈o,f i≠0) ∧ ∀i∈o,Follows A (fun n=>F n i) (f i):=by
  have hh(i:ExpKey):∃c:K,i∈o→Follows A (fun n=>F n i) c:=by
    by_cases h:i∈o
    · obtain ⟨c,k⟩:=Germ.bounded cp (A.more u (fun _ j=>j.1 i h))
      exact ⟨_,fun _=>k⟩
    exact ⟨0,fun t=>(h t).elim⟩
  obtain ⟨f,h⟩:=axiomOfChoice hh
  obtain ⟨j,m,p⟩:=A.some o (fun n i=>F n i=1) (A.more u (fun n r=>r.2))
  have y:=same_limit (h j m) (Follows.fixed A 1) ((agree_iff _ _ _).mpr p)
  exact ⟨f,⟨j,m,by grind⟩,h⟩

def clearRow (n d q:Nat) (t:List (Quad V)) (L:Quad V→List K):=
  ∀f:ChartCoef K, (∃i∈ilist n d,f i≠0)→q*count t (fun e=>script n f (L e)=0)<t.length

theorem stays_clear (cp:Supremum K) (a:clearRow n N q t L)
    (g:∀e∈t,∀F:Nat→ChartCoef K,∀f:ChartCoef K,
      (∀i∈ilist n N,Follows A (fun m=>F m i) (f i))→
      Follows A (fun m=>script n (F m) (U m e)) (script n f (L e))):
    A.p (fun m=>clearRow n N q t (U m)):=by
  apply (A.side _).resolve_right
  intro z
  have r (m:Nat) (h:¬clearRow n N q t (U m)) :
      ∃f:ChartCoef K,presented (ilist n N) f ∧
        t.length≤q*count t (fun e=>script n f (U m e)=0):=by
    apply Classical.byContradiction
    intro no
    apply h
    intro f ok
    obtain ⟨c,p⟩:=polish ok
    apply Nat.lt_of_not_ge
    intro u
    exact no ⟨_,p,Nat.le_trans u (Nat.mul_le_mul_left _ (count_mono _ (fun e _ he=>by
      rw [script_scale,he,Semiring.mul_zero])))⟩
  obtain ⟨F,sp⟩:=A.get (fun _=>0) (fun m f=>presented (ilist n N) f ∧
        t.length≤q*count t (fun e=>script n f (U m e)=0)) (A.more z r)
  obtain ⟨f,hf,lim⟩:=polish_limit cp (A.more sp (fun _ h=>h.1))
  have g₀(e:Quad V)(h:e∈t) : A.p (fun m=>script n (F m) (U m e)=0→script n f (L e)=0):=by
    by_cases o:script n f (L e)=0
    · exact A.all (fun _ _=>o)
    exact A.more (Sundial.stays (g _ h _ _ lim) o) (fun _ w h=>(w h).elim)
  obtain ⟨m,⟨_,z⟩,b⟩:=Ultra.exists_at (A.both sp (A.every t
    (fun m e=>script n (F m) (U m e)=0→script n f (L e)=0) g₀))
  exact Nat.not_lt_of_ge (Nat.le_trans z (Nat.mul_le_mul_left _ (count_mono _ b))) (a f hf)

def row5 (k:Nat) (g:V→K) (w:Quad V→K×K) (e:Quad V):List K :=
  [g (pick k .C e),g (pick k .B e),g (pick k .A e),(w e).1,(w e).2]

theorem finite_clear (a:evasion g w' t (spinRole k .D) n (n+n) q η) (j:0<η):
    clearRow n 5 q t (row5 k g w'):=by
  intro f m
  apply Nat.lt_of_le_of_lt _ (a _ (live m))
  apply Nat.mul_le_mul_left
  apply count_mono
  intro e _ he
  obtain ⟨i,u,_⟩:=(live m).2
  apply found j _ i u
  simp only [next_spin]
  exact he

theorem open_rows (cp:Supremum K)
    (a:evasion g w' t (spinRole k .D) n (n+n) q η) (j:0<η)
    (r:Sample A dots t g X Y Z) {Z':Nat→Quad V→K×K}
    (p:∀e∈t,Follows A (fun m=>(Z' m e).1) (w' e).1 ∧
      Follows A (fun m=>(Z' m e).2) (w' e).2) :
    A.p (fun m=>clearRow n 5 q t (row5 k (X m) (Z' m))):=by
  refine stays_clear cp (finite_clear a j) ?_
  intro e he F f u
  simp only [row5,script]
  refine stripe_limit ?_ (r.slope e he _ (is_hit e _))
  intro i h₁
  refine stripe_limit ?_ (r.slope e he _ (is_hit e _))
  intro l h₂
  refine stripe_limit ?_ (r.slope e he _ (is_hit e _))
  intro b h₃
  refine stripe_limit ?_ (p e he).1
  intro c h₄
  refine stripe_limit ?_ (p e he).2
  intro d h₅
  exact u _ (i_cons h₁ (i_cons h₂ (i_cons h₃ (i_cons h₄ (i_cons h₅ (by simp [ilist]))))))

end
end Aperture101.Motion
