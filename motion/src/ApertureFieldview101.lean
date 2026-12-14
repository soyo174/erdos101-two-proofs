import ApertureMeridians101
/- Pass arbitrary two-coordinate star-monotone observations to constant fibers, before any analytic tests. -/
namespace Aperture101.Day
open Lean.Grind Classical Meridian Germ Array101.Hol Array101.Hol.Local Array101.Hol.Physical
open CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
open Net (part mem cell dots Shines)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {V I J K:Type} {q:V} {e f u v:I} {n D m k r:Nat} 
    {s s':List V} {l l':List I} {a b:I→V} {rank:I→Nat} {P:I→Prop} {H:List (I→Prop)}

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra}
    {E F G:List (Quad V)} {e₁ e₂:Quad V} {x y:V→K} {Z:Quad V→K×K}
    {L:List (Quad V→Prop)} {T:Quad V→Prop}
    {p w α β δ ε R:K}

open Array101.Abel Array101.Abel.Palette
variable {slot:Quad V→V} {M N:Quad V→K}

theorem Before.sub (h:Before E slot (ordinal E Z slot) q T) (l:F.Sublist E) :
    Before F slot (ordinal F Z slot) q T:=by
  intro e he f hf s t a b
  have o:=h _ (l.subset he) _ (l.subset hf) s t a b
  have w:(Z e).1≤(Z f).1:=by
    apply Classical.byContradiction
    intro no
    have:=before (Z:=Z) (l.subset hf) (t.trans s.symm) (show (Z f).1<(Z e).1 by grind)
    omega
  apply count_mono
  intro u _ k
  unfold earlier at *
  grind

theorem Ordered.sub (h:Ordered E slot (ordinal E Z slot) T) (l:F.Sublist E) :
    Ordered F slot (ordinal F Z slot) T :=
  fun i=>(h i).imp (fun p=>p.sub l) (fun p=>p.sub l)

theorem OrderedFieldView.sub (h:OrderedFieldView E Z M) (l:F.Sublist E) :
    OrderedFieldView F Z M :=
  fun i=>⟨(h i).1.sub l,(h i).2.sub l⟩

abbrev Mobile (K:Type) := K→K→Palette.Task K

def localTask (P:Mobile K) (u v:K) :Palette.Task K :=
  fun ε a b c d =>∃U W ξ:K, Box ε (U-u) ∧ Box ε (W-v) ∧ 0<ξ ∧ ξ≤ε ∧ P U W ξ a b c d

def mobileHit (P:Mobile K) (M N:Quad V→K) (R ξ:K) (x:V→K) (e:Quad V) :=
  Box R (M e) ∧ Box R (N e) ∧ holds (P (M e) (N e)) ξ x e

def MobileAvoid (V:Type) (P:Mobile K) :Prop := ∀D A:Nat,0<D→0<A→∀R:K,∃m:Nat,∃δ:K,0<δ∧
  ∀ {s:List V} {E:List (Quad V)} {x y:V→K} {Z:Quad V→K×K} {M N:Quad V→K},
  m≤s.length→FrameGraph s E (point x y)→ThinLines s (point x y)→Shines E x y Z→
  Gap dots E x→(∀i∈s,Box (A:K) (x i))→OrderedFieldView E Z M→OrderedFieldView E Z N→
    ∀ξ:K,0<ξ→ξ≤δ→D*count E (mobileHit P M N R ξ x)<s.length*s.length

def Around (V:Type) (P:Mobile K) (B D m:Nat) (u v ε:K) :=
  ∃ (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K),
    m≤s.length ∧ s.length^2≤cost D*t.length ∧
    FrameGraph s t (point x y) ∧ ThinLines s (point x y) ∧ Shines t x y Z ∧
    Gap dots t x ∧ (∀i∈s,Box (B:K) (x i)) ∧ ∀e∈t,holds (localTask P u v) ε x e

variable {B:Nat} {tag:Mobile K}

theorem every_size (cg:Cages V K) (cp:Supremum K) (d:0<D) (R:K)
    (bad:¬∃m:Nat,∃δ:K,0<δ∧
      ∀ {s:List V} {E:List (Quad V)} {x y:V→K} {Z:Quad V→K×K} {M N:Quad V→K},
      m≤s.length→FrameGraph s E (point x y)→ThinLines s (point x y)→Shines E x y Z→
      Gap dots E x→(∀i∈s,Box (B:K) (x i))→OrderedFieldView E Z M→OrderedFieldView E Z N→
        ∀ξ:K,0<ξ→ξ≤δ→D*count E (mobileHit tag M N R ξ x)<s.length*s.length)
    (n:Nat) : ∃p:K×K,Box R p.1∧Box R p.2∧Around V tag B D n p.1 p.2 (tiny K n):=by
  obtain ⟨k,j⟩:=local_pair cg cp R (tiny_pos K n) n D d
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨k,_,tiny_pos K n,?_⟩
  intro s E x y Z M N sz g th sh gap box p q ξ pos pay
  apply Nat.lt_of_not_ge
  intro c
  let J:=part E (mobileHit tag M N R ξ x)
  have sub:J.Sublist E:=List.filter_sublist
  have a:s.length^2≤D*J.length:=by rw [Nat.pow_two];exact c
  have r:=g.restrict (List.Sublist.refl s) sub (fun _ i=>g.g.vertices _ (sub.subset i))
  have good (e:Quad V) (w:e∈J) : mobileHit tag M N R ξ x e:=(mem.mp w).2
  obtain ⟨U,F,f,u,h,t,gr,tn,o,b,l⟩:=j r th (fun _ i=>sh _ (sub.subset i))
    a sz (p.sub sub) (q.sub sub) (fun e m=>⟨(good e m).1,(good e m).2.1⟩)
  have c:= (h.trans sub).subset
  exact no ⟨(M f,N f),(good _ (h.subset t)).1,(good _ (h.subset t)).2.1,
    U,F,x,y,Z,o,b,gr,tn,fun _ i=>sh _ (c i),fun _ i _ j=>gap _ (c i) _ (c j),
    fun _ i=>box _ (u.subset i),fun e w=>⟨M e,N e,ξ,(l e w).1,(l e w).2,pos,pay,
      (good e (h.subset w)).2.2⟩⟩

def EmptyCore (V:Type) (P:Palette.Task K) := ∀D B:Nat, 0<D → 0<B →
  ∃m:Nat, ∃δ:K, 0<δ ∧
    ∀ {s:List V} {E:List (Quad V)} {x y:V→K} {Z:Quad V→K×K},
      m≤s.length → s.length^2≤D*E.length → FrameGraph s E (point x y) →
      ThinLines s (point x y) → Shines E x y Z → Gap dots E x →
      (∀i∈s,Box (B:K) (x i)) → (∀e∈E,holds P δ x e) → False

omit [Std.LawfulOrderLT K] [OrderedRing K] in
theorem empty_of_avoid {P:Palette.Task K} (h:Avoid V P) : EmptyCore V P:=by
  intro D B d b
  obtain ⟨m,δ,p,g⟩:=h D B d b
  refine ⟨m,δ,p,?_⟩
  intro s E x y Z a w fr t sh gap box ht
  have l:=g a fr t sh gap box δ p (Std.le_refl _)
  unfold count at l
  rw [List.filter_eq_self.mpr (fun i u=>decide_eq_true (ht i u))] at l
  rw [Nat.pow_two] at w
  omega

theorem cost_pos (d:0<D) : 0<cost D:=by
  unfold cost starCost
  repeat' first | apply Nat.mul_pos | exact d | decide

theorem mobile_weak (cg:Cages V K) (cp:Supremum K)
    (h:∀u v,EmptyCore V (localTask tag u v)) : MobileAvoid V tag:=by
  intro D B d b R
  apply Classical.byContradiction
  intro no
  have ev:=every_size cg cp d R no
  let g:=fun n=>(ev n).choose
  have pr (n:Nat) : Box R (g n).1 ∧ Box R (g n).2 ∧
      Around V tag B D n (g n).1 (g n).2 (tiny K n):=(ev n).choose_spec
  obtain ⟨u,ux⟩:=bounded (x:=fun n=>(g n).1) cp (free.all (fun n=>(pr n).1))
  obtain ⟨v,vx⟩:=bounded (x:=fun n=>(g n).2) cp (free.all (fun n=>(pr n).2.1))
  obtain ⟨m,δ,dp,f⟩:=h u v (cost D) B (cost_pos d) b
  obtain ⟨ε,ep,eq⟩:=scale_down (w:=(2:K)) (by grind) dp
  obtain ⟨n,hn,t,p,q⟩:=Ultra.exists_at (free.both (show free.p (fun n=>m≤n) from
    free.tails ⟨m,fun _ h=>h⟩) (free.both (tiny_follows cp ε ep)
      (free.both (ux ε ep) (vx ε ep))))
  obtain ⟨s,E,x,y,Z,a,w,fr,th,sh,gp,bx,r⟩:=(pr n).2.2
  apply f (Nat.le_trans hn a) w fr th sh gp bx
  intro e j
  obtain ⟨U,V,ξ,m,l,h₁,h₂,c⟩:=r e j
  refine ⟨U,V,ξ,?_,?_,h₁,?_,c⟩ <;> unfold Box at * <;> grind

theorem mobile (cg:Cages V K) (cp:Supremum K)
    (h:∀u v,Avoid V (localTask tag u v)) : MobileAvoid V tag:=
  mobile_weak cg cp (fun u v=>empty_of_avoid (h u v))

end
end Aperture101.Day
