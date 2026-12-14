import ReedDeck101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

open Sail (pick)
abbrev Index := Sum ExpKey Role

def ink (m:Nat) (f:ChartCoef K) (S w:Quad V→K×K) (e:Quad V):Index→K
  | .inl i=>if i∈ilist m 7 then f i else 0
  | .inr .A=>(S e).1
  | .inr .B=>(S e).2
  | .inr .C=>(w e).1
  | .inr .D=>(w e).2

def test (m:Nat) (P:Index→K) (a:Role→K):K:=
  script m (fun i=>P (.inl i)) [a .C,a .B,a .A,P (.inr .A),P (.inr .B),P (.inr .C),P (.inr .D)]

theorem stable (m:Nat):Coupled (K:=K) (test m):=by
  intro P Q a b p q
  unfold test
  simp only [script]
  refine stripe_limit ?_ (q .C)
  intro i _
  refine stripe_limit ?_ (q .B)
  intro j _
  refine stripe_limit ?_ (q .A)
  intro l _
  refine stripe_limit ?_ (p (.inr .A))
  intro c _
  refine stripe_limit ?_ (p (.inr .B))
  intro d _
  refine stripe_limit ?_ (p (.inr .C))
  intro e _
  refine stripe_limit ?_ (p (.inr .D))
  intro g _
  exact p (.inl [i,j,l,c,d,e,g])

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem printed (f:ChartCoef K) (m:Nat) (θ:Role→K):
    test m (ink m f S w e) θ=
    script m f [θ .C,θ .B,θ .A,(S e).1,(S e).2,(w e).1,(w e).2]:=by
  let l:=[θ .C,θ .B,θ .A,(S e).1,(S e).2,(w e).1,(w e).2]
  let g i:=ink m f S w e (.inl i)
  have h:script m (fun i=>g i-f i) l=0:=by
    apply script_zero
    intro i b
    change i∈ilist m 7 at b
    unfold g
    rw [ink,if_pos b];grind
  rw [script_sub] at h
  change script m g l=script m f l
  grind

theorem feed (rp:1≤R) (u:bounded T w R) (v:bounded T S R)
    (a:diam L w δ) (b:diam L S δ) (h:L.Sublist T)
    (f:ChartCoef K) (p:∀i∈ilist m 7,Box 1 (f i))
    (d:0<δ) (j:e∈L) (l:g'∈L) (i:Index):
    Box R (ink m f S w e i) ∧ Box δ (ink m f S w g' i-ink m f S w e i):=by
  cases i with
  | inl i=>
    simp only [ink]
    have h:i∈ilist m 7→Box R (f i):=fun y=>(p _ y).widen rp
    by_cases m:i∈ilist m 7
    · exact ⟨by rw [if_pos m];exact h m,by unfold Box;grind⟩
    rw [if_neg m];unfold Box;grind
  | inr i=>
    cases i
    · exact ⟨(v _ (h.subset j)).1,(b _ l _ j).1⟩
    · exact ⟨(v _ (h.subset j)).2,(b _ l _ j).2⟩
    · exact ⟨(u _ (h.subset j)).1,(a _ l _ j).1⟩
    · exact ⟨(u _ (h.subset j)).2,(a _ l _ j).2⟩

end
end Array101.Reed
#print axioms Array101.Reed.stable