import ApertureMonsoon101
/- Simultaneous three-angle coefficient extraction for every fixed number of scalar axes. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

open Array101.Reed (diam blank printed)
abbrev Slat (q:Nat):=ExpKey ⊕ (Role ⊕ (Fin (q+1)×Bool))

def outside (σ τ:Quad V→Fin (q₀+1+1)→K) (e:Quad V):List K:=
  (Atrium.keys (outlines (σ e) (τ e))).reverse

def backing (m:Nat) (f:ChartCoef K) (W S:Quad V→K×K) (σ τ:Quad V→Fin (q₀+1+1)→K)
    (e:Quad V):Slat q₀→K
  | .inl j=>if j∈ilist m (7+2*q₀) then f j else 0
  | .inr (.inl .A)=>(S e).1
  | .inr (.inl .B)=>(S e).2
  | .inr (.inl .C)=>(W e).1
  | .inr (.inl .D)=>(W e).2
  | .inr (.inr p)=>bundle (σ e) (τ e) p

def color7 (m:Nat) (a:Slat q₀→K) (θ:Role→K):K:=
  script m (fun i=>a (.inl i)) ([θ .C,θ .B,θ .A,a (.inr (.inl .A)),a (.inr (.inl .B)),
    a (.inr (.inl .C)),a (.inr (.inl .D))]++(thread (extra q₀)).map (fun i=>a (.inr (.inr i))))

def long7 (k:Nat) (X:V→K) (W S:Quad V→K×K) (σ τ:Quad V→Fin (q₀+1+1)→K) (e:Quad V):List K:=
  tuple k X W S e++outside σ τ e

def pulse7 (m:Nat) (ε:K) (f:ChartCoef K) (W S:Quad V→K×K)
    (σ τ:Quad V→Fin (q₀+1+1)→K) (e:Quad V):Prop:=
  above m ε (Atrium.bind m f (outside σ τ e)) W S e

theorem color7_stable (m q:Nat):Coupled (K:=K) (color7 (q₀:=q) m):=by
  intro P Q x y u v
  have j (L:List (Fin (q+1)×Bool)):
      Aligned (fun n=>L.map fun i=>P n (.inr (.inr i))) (L.map fun i=>x (.inr (.inr i))):=by
    induction L with
    | nil=>exact .nil
    | cons i l ih=>exact .cons (u _) ih
  unfold color7
  refine Aligned.scripted ?_ (fun i _=>u (.inl i))
  exact .cons (v _) (.cons (v _) (.cons (v _) (.cons (u _) (.cons (u _) (.cons (u _) (.cons (u _) (j _)))))))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem show7 (f:ChartCoef K) (m:Nat) (θ:Role→K):
    color7 m (backing m f W W₀ σ₁ τ₁ e₁) θ=
    script m f ([θ .C,θ .B,θ .A,(W₀ e₁).1,(W₀ e₁).2,(W e₁).1,(W e₁).2]++outside σ₁ τ₁ e₁):=by
  let l:=[θ .C,θ .B,θ .A,(W₀ e₁).1,(W₀ e₁).2,(W e₁).1,(W e₁).2]++outside σ₁ τ₁ e₁
  let g i:=backing m f W W₀ σ₁ τ₁ e₁ (.inl i)
  have h:script m (fun i=>g i-f i) l=0:=by
    apply script_zero
    intro i b
    have e:l.length=7+2*q₀:=by simp [l,outside,keys_len,outlines_len];omega
    rw [e] at b
    unfold g
    rw [backing,if_pos b];grind
  rw [script_sub] at h
  have v:color7 m (backing m f W W₀ σ₁ τ₁ e₁) θ=script m g l:=by
    simp only [color7,g,backing,l,outside,thread,List.map_reverse,List.map_flatMap,List.map_cons,
      List.map_nil,bundle,if_true,Bool.false_eq_true,if_false,Atrium.keys,outlines,List.flatMap_map]
  exact v.trans (by change script m g l=script m f l;grind)

theorem back7 {f₂:Fin (q₀+1+1)→K} (rp:1≤R) (u:bounded t W R) (v:bounded t W₀ R)
    (a:diam l₁ W δ) (b:diam l₁ W₀ δ) (h:l₁.Sublist t)
    (f:ChartCoef K) (p:∀i∈ilist m (7+2*q₀),Box 1 (f i))
    (d:0<δ) (j:e₁∈l₁) {g:Quad V} (l:g∈l₁)
    (z:ArrayLift t X (List.finRange (q₀+1+1)) Y₁ σ₁ τ₁ (rack R))
    (z':FixedSpan l₁ (List.finRange (q₀+1+1)) σ₁ τ₁ (rack R) η f₁ f₂)
    (hd:η+η=δ) (i:Slat q₀):
    Box (rack R) (backing m f W W₀ σ₁ τ₁ e₁ i) ∧
    Box δ (backing m f W W₀ σ₁ τ₁ g i-backing m f W W₀ σ₁ τ₁ e₁ i):=by
  have rr:R≤rack R:=by unfold rack;have:=OrderedRing.mul_nonneg (show 0≤R by grind) (show 0≤R by grind);grind
  rcases i with i|i|i
  · simp only [backing]
    have h:i∈ilist m (7+2*q₀)→Box (rack R) (f i):=fun y=>(p _ y).widen (Std.le_trans rp rr)
    by_cases m:i∈ilist m (7+2*q₀)
    · exact ⟨by rw [if_pos m];exact h m,by unfold Box;grind⟩
    rw [if_neg m];unfold Box;grind
  · cases i
    · exact ⟨((v _ (h.subset j)).1).widen rr,(b _ l _ j).1⟩
    · exact ⟨((v _ (h.subset j)).2).widen rr,(b _ l _ j).2⟩
    · exact ⟨((u _ (h.subset j)).1).widen rr,(a _ l _ j).1⟩
    exact ⟨((u _ (h.subset j)).2).widen rr,(a _ l _ j).2⟩
  have z₀:=z.sizes i.1.succ (List.mem_finRange _) _ (h.subset j)
  have j₀:=(z' i.1.succ (List.mem_finRange _)).2.2 _ j
  have j₁:=(z' i.1.succ (List.mem_finRange _)).2.2 _ l
  simp only [backing,bundle,Box] at j₀ j₁ z₀ ⊢
  split <;> grind


def Marble (V:Type) (R:K) (D k m q:Nat):Prop:=
  ∀ε:K,0<ε→∃N:Nat,0<N ∧ ∃η ρ:K,0<η ∧ 0<ρ ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K}
        {Y:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
    Raw s T x y w R→N≤s.length→bounded T w R→bounded T S R→
    (∀p∈s,Box R (U p))→Near T x U V₀ w S η→
    ArrayLift T x (List.finRange (q+1+1)) Y σ τ (rack R)→∀f:ChartCoef K,
    (∀i∈ilist m (7+2*q),Box 1 (f i))→
    (∀e∈T,Box ρ (script m f (long7 k x w S σ τ e)))→
    D*count T (pulse7 m ε f w S σ τ)<s.length^2

theorem marble (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D k m q:Nat) (rp:1≤R) (dp:0<D):
    Marble V R D k m q:=by
  intro ε ep
  let ℓ:=List.finRange (q+1+1)
  obtain ⟨C,z⟩:=Array101.Ripple.basin (V:=V) cp R (salary D ℓ.length)
  obtain ⟨N,np,δ,du,g⟩:=spring law cg bar cp R C 1 k m
  obtain ⟨h,hp,w₀⟩:=scale_down (w:=(2:K)) (by grind) ep
  obtain ⟨ρ,p,r⟩:=Coupled.relay cp (color7_stable m q) (rack R) R (OrderedRing.mul_pos du hp)
  obtain ⟨M,_,η,op,y₀⟩:=z N _ p
  obtain ⟨ρ',p',a₀⟩:=scale_down (w:=(2:K)) (by grind) p
  obtain ⟨L₀,t₀⟩:=center_narrow cg cp D M dp p' (rack R) ℓ
  refine ⟨L₀+1,by omega,_,_,op,p,?_⟩
  intro s T x y U V₀ w S Y σ τ raw size b a u v fr f c e
  apply Nat.lt_of_not_ge
  intro more
  let G:=select T (pulse7 m ε f w S σ τ)
  have z₀:G.Sublist T:=List.filter_sublist
  obtain ⟨s₁,L₁,g₁,h₁,raw₁,size₁,d₁,t₁,t₂,fix⟩:=
    t₀ (raw.restrict z₀) more (by omega) (fr.shorten z₀.subset (fun _ i=>i))
  have sub:=h₁.trans z₀
  obtain ⟨s',_,L,l₀,q₁,n,t,i,j⟩:=y₀ (S:=S) raw₁ size₁ d₁
    (fun e m=>b _ (sub.subset m)) (fun e m=>a _ (sub.subset m))
    (fun p k=>u p (g₁.subset k)) (fun e m=>v _ (sub.subset m))
  have v₀:0<L.length:=by
    by_cases p:L.length=0
    · have :=Nat.pow_pos (n:=2) (Nat.lt_of_lt_of_le np n)
      rw [p,Nat.mul_zero] at t;omega
    omega
  obtain ⟨b',m'⟩:=List.exists_mem_of_length_pos v₀
  have z':FixedSpan L ℓ σ τ (rack R) ρ' t₁ t₂:=fun a l=>
    ⟨(fix a l).1,(fix a l).2.1,fun e v=>(fix a l).2.2 e (l₀.subset v)⟩
  have lr:=l₀.trans sub
  have bad₀:= (select_in ((l₀.trans h₁).subset m')).2
  unfold pulse7 at bad₀
  obtain ⟨e',o',bad⟩:=blank bad₀ (g q₁ n t m (Nat.le_refl _)) du hp (show h<ε by grind)
  apply bad
  rw [printed,←script_fuse,←show7 (W:=w) (W₀:=S) (e₁:=b') f m (fun i=>x (pick k i e'))]
  apply r _ _ _ (back7 rp b a i j lr f c p m' o' fr z' (by grind))
  · exact fun z=>q₁.bx _ (Array101.Meadow.seen q₁ o' (Meridian.spinRole k z))
  rw [show7]
  exact e _ (lr.subset o')

end Ridge
end
end Aperture101.Motion
