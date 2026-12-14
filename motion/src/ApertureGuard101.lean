import ApertureDaylight101
/- A single cut in each ordered pencil costs at most 2m+1 labels per pencil. -/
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

def Before (l:List I) (a:I→V) (rank:I→Nat) (q:V) (P:I→Prop) :=
  ∀e∈l,∀f∈l,a e=q→a f=q→P e→¬P f→rank e≤rank f

def Ordered (l:List I) (a:I→V) (rank:I→Nat) (P:I→Prop) :=
  ∀q, Before l a rank q P ∨ Before l a rank q (fun e=>¬P e)

def Breaks (l:List I) (a:I→V) (rank:I→Nat) (k:Nat) (P:I→Prop) (e:I) :=
  ∃f∈l,a e=a f ∧ Within rank k e f ∧ ¬(P e↔P f)

theorem orient (p:Ordered l a rank P) (e₁:e∈l) (e₂:f∈l)
    (u₁:u∈l) (u₂:v∈l) (ee:a e=a f) (eu:a e=a u) (uv:a u=a v)
    (b:Within rank k e f) (c:Within rank k u v)
    (d:¬(P e↔P f)) (g:¬(P u↔P v)) : rank e ≤ rank u+2*k := by
  have aux (R:I→Prop) (w:Before l a rank (a e) R)
      (i:¬(R e↔R f)) (j:¬(R u↔R v)) : rank e ≤ rank u+2*k := by
    have h₁:=w _ e₁ _ u₁ rfl eu.symm
    have h₂:=w _ e₁ _ u₂ rfl (eu.trans uv).symm
    have h₃:=w _ e₂ _ u₁ ee.symm eu.symm
    have h₄:=w _ e₂ _ u₂ ee.symm (eu.trans uv).symm
    unfold Within at *
    grind
  rcases p (a e) with x|x
  · exact aux _ x d g
  · exact aux _ x (by grind) (by grind)

theorem breaks_local (p:Ordered l a rank P) (m:e∈l) (h:Breaks l a rank k P e)
    (n:u∈l) (i:Breaks l a rank k P u) (w:a e=a u) : rank e ≤ rank u+2*k := by
  obtain ⟨f,q,d,b,r⟩:=h
  obtain ⟨v,j,g,c,s⟩:=i
  exact orient p m q n j d w g b c r s

theorem breaks_bill (s:List V) (k:Nat) (nd:l.Nodup) (g:∀e∈l,a e∈s)
    (c:Array101.Hol.Local.Clear l a rank) (p:Ordered l a rank P) :
    count l (Breaks l a rank k P) ≤ s.length*(2*k+1) := by
  let M:=part l (Breaks l a rank k P)
  let tag:=fun e=>(a e,rank e%(2*k+1))
  have n:(M.map tag).Nodup:=by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show M.Nodup from cell nd)
    intro e f he hf ne eq
    obtain ⟨j,i⟩:=Prod.mk.inj eq
    obtain ⟨m,x⟩:=mem.mp he
    obtain ⟨n,y⟩:=mem.mp hf
    have k₀:=breaks_local p m x n y j
    have k₁:=breaks_local p n y m x j.symm
    exact ne (c _ m _ n j (congruent (by omega) (by omega) i))
  have sub:M.map tag⊆pairs s (List.range (2*k+1)):=by
    intro y h
    obtain ⟨e,r,rfl⟩:=List.mem_map.mp h
    exact Net.pair_iff.mpr ⟨g _ (mem.mp r).1,List.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
  have e:=n.length_le_of_subset sub
  rw [List.length_map,Net.prod_len,List.length_range] at e
  exact e

def damaged (l:List I) (a:I→V) (rank:I→Nat) (k:Nat) (H:List (I→Prop)) (e:I) :=
  ∃P∈H,Breaks l a rank k P e

theorem damage_bill (s:List V) (k:Nat) (nd:l.Nodup) (g:∀e∈l,a e∈s)
    (c:Array101.Hol.Local.Clear l a rank) (p:∀P∈H,Ordered l a rank P) :
    count l (damaged l a rank k H) ≤ H.length*(s.length*(2*k+1)) := by
  induction H with
  | nil =>
    have e:damaged l a rank k []=(fun _=>False):=by funext; simp [damaged]
    rw [e];simp [count]
  | cons P H ih=>
    have m:=breaks_bill s k nd g c (p P (by simp))
    have n:=ih (fun _ h=>p _ (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    apply Nat.le_trans _ (Nat.add_le_add n m)
    rw [count_total,count_total,count_total,←total_plus]
    apply total_mono
    intro e _
    have e:damaged l a rank k (P::H) e ↔ Breaks l a rank k P e ∨ damaged l a rank k H e:=by
      simp [damaged]
    unfold yes
    split <;> split <;> split <;> grind

variable {rank':I→Nat}

def stable (l:List I) (a b:I→V) (rank rank':I→Nat) (k:Nat) (H:List (I→Prop)) (e:I) :=
  ¬damaged l a rank k H e ∧ ¬damaged l b rank' k H e

def together (H:List (I→Prop)) (e f:I) := ∀P∈H,(P e ↔ P f)

theorem together.trans (p:together H e f) (q:together H f u) :
    together H e u := fun _ h=>(p _ h).trans (q _ h)

theorem together.symm (p:together H e f) : together H f e := fun _ h=>(p _ h).symm

theorem consistent (p:¬damaged l a rank k H e) (i:f∈l)
    (eq:a e=a f) (h:Within rank k e f) : together H e f :=
  fun P g=>Classical.byContradiction fun no=>p ⟨P,g,f,i,eq,h,no⟩

theorem stable_bill (s:List V) (k:Nat) (nd:l.Nodup)
    (g:∀e∈l,a e∈s) (g':∀e∈l,b e∈s)
    (c:Array101.Hol.Local.Clear l a rank) (c':Array101.Hol.Local.Clear l b rank')
    (p:∀P∈H,Ordered l a rank P) (p':∀P∈H,Ordered l b rank' P)
    (d:s.length^2≤D*l.length) (n:4*D*H.length*(2*k+1)≤s.length) :
    s.length^2 ≤ (2*D)*(part l (stable l a b rank rank' k H)).length := by
  have h₁:=damage_bill s k nd g c p
  have h₂:=damage_bill s k nd g' c' p'
  have h:l.length≤count l (damaged l a rank k H)+count l (damaged l b rank' k H)+
      count l (stable l a b rank rank' k H):=by
    rw [count_total,count_total,count_total,←total_plus,←total_plus,← Nat.mul_one l.length,← total_flat]
    apply total_mono
    intro e _
    unfold yes stable
    split <;> split <;> split <;> grind
  have h':=Nat.le_trans d (Nat.mul_le_mul_left D (Nat.le_trans h
    (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _)))
  have c₀:=Nat.mul_le_mul_right s.length n
  change _≤(2*D)*count l (stable l a b rank rank' k H)
  rw [Nat.pow_two] at h' ⊢
  grind

end
end Aperture101.Day
