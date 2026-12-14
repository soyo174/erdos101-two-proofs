import ApertureBeamRates101
/- A single marked real scalar tests all bad places after one change of local prices. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Chime (Echoes unlock)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R:K} {d₀:Nat}

open Array101.Palette (RankGrid)
open Array101.Palette.Scale (Orchard rate)
open Aperture101.Burst.Meter (Boards)
open Array101.Palette.Scale (zeta stars)


open Net (rad)
variable {c₀:K}

variable {v₁:Dial S} {g₁:List (Dial S)} 

theorem sky (s:List V) (f:V→K) (g:s≠[]): ∃p∈s,∀q∈s,f q≤f p:=by
  induction s with
  | nil => contradiction
  | cons p s ih =>
    by_cases h:s=[]
    · exact ⟨p,by simp,by simp [h]⟩
    obtain ⟨q,m,a⟩:=ih h
    by_cases d:f p≤f q
    · exact ⟨q,by simp [m],fun _ n=>by grind⟩
    exact ⟨p,by simp,fun i n=>by grind⟩

def roomFee (m:Nat) (x:K):K:=1+2*(m:K)*x

def Dial.low (v:Dial S) (s:List V) (f:V→K) (h:K):List V :=
  s.filter fun p=>decide (∃q∈s,v.read (f p)+h<v.read (f q))

theorem Dial.scarce (a:Base S) (g:∀q∈l,S q)
    (j:Sheet s t X Z D l n) (m₀:s.length≤m) (f₀:Scalar t X f)
    (p₀:∀p∈s,S (Z p*f p)) (n₀:∀p∈s,Z p*f p≠0) (r:Prices v₁ l x):
    n*(v₁.low s (fun p=>Z p*f p) (roomFee m x)).length≤s.length:=by
  let h:=fun p=>Z p*f p
  let F:=v₁.low s h (roomFee m x)
  have w:F⊆s:=List.filter_sublist.subset
  apply Nat.le_of_not_lt
  intro c
  have k:=j.large F w (List.filter_sublist.nodup j.nd) c
  obtain ⟨u,L,d,i⟩:=j.fit F w k
  obtain ⟨o,m₁,p⟩:=sky s (fun q=>v₁.read (h q)) (by
    intro e;have:F=[]:=List.eq_nil_of_subset_nil (by rwa [←e])
    change s.length<n*F.length at c;simp [this] at c)
  have r₁:∀q∈u,v₁.bound (v₁.read (h o)-2*m*x-1) (h q):=by
    intro q g₁
    refine ⟨p₀ q (i.sub g₁),fun _=>?_⟩
    obtain ⟨z,r',u'⟩:=_root_.of_decide_eq_true (List.mem_filter.mp (show q∈F from d g₁)).2
    have :=p _ r'
    unfold roomFee at u'
    grind
  have u₀:=v₁.budget a r g (fun q n=>i.price q n o m₁) r₁
  have y:value u L h o=h o:=(i.iff f).mp f₀ _ m₁
  rw [y] at u₀
  have u₁:=u₀.2 (n₀ _ m₁)
  have x₀:0≤x:=Std.le_trans v₁.cp r.1
  have m₂:=OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le _ _ (Nat.le_trans (i.nd.length_le_of_subset i.sub) m₀)) x₀
  grind

def missed (g₁:List (Dial S)) (s:List V) (f:V→K) (h:K):List V :=
  g₁.flatMap fun v=>v.low s f h

theorem missed.short (a:Base S) (g:∀q∈l,S q)
    (j:Sheet s t X Z D l n) (m₀:s.length≤m) (f₀:Scalar t X f)
    (p₀:∀p∈s,S (Z p*f p)) (n₀:∀p∈s,Z p*f p≠0) (r:∀v∈g₁,Dial.Prices v l x):
    n*(missed g₁ s (fun p=>Z p*f p) (roomFee m x)).length≤g₁.length*s.length:=by
  induction g₁ with
  | nil => simp [missed]
  | cons v t ih =>
    unfold missed
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun _ m=>r _ (by simp [m]))
      (Dial.scarce a g j m₀ f₀ p₀ n₀ (r v (by simp)))

theorem missed.near (h₁:p∈s) (h₂:q∈s) (f₁:p∉missed g₁ s f x) (f₂:q∉missed g₁ s f x)
    (d:v₁∈g₁):rad (v₁.read (f p)-v₁.read (f q))≤x:=by
  have m:∀i∈s,i∉missed g₁ s f x→∀j∈s,v₁.read (f j)≤v₁.read (f i)+x:=by
    intro i a b j g
    apply Classical.byContradiction
    intro g₀
    have t:v₁.read (f i)+x<v₁.read (f j):=by grind
    exact b (List.mem_flatMap.mpr ⟨_,d,List.mem_filter.mpr ⟨a,decide_eq_true ⟨_,g,t⟩⟩⟩)
  have :=m _ h₁ f₁ _ h₂
  have :=m _ h₂ f₂ _ h₁
  unfold rad
  grind

end Beacon
end
end Aperture101.Motion
