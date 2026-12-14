import ApertureBeamHarvest101
/- Logarithmic modulus on the fixed field only. A loss for each summand suffices. -/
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

structure Dial (S:K→Prop) where
  read:K→K
  cost:K
  cp:0≤cost
  mult:∀{x y:K},S x→S y→x≠0→y≠0→read (x*y)=read x+read y
  tri:∀{x y h:K},S x→S y→x≠0→y≠0→x+y≠0→
    read x≤h→read y≤h→read (x+y)≤h+cost

namespace Dial
variable {v:Dial S} {g₁:List (Dial S)}
def Prices (v:Dial S) (l:List K) (h:K):Prop:=
  v.cost≤h ∧ ∀x∈l,x≠0→rad (v.read x)≤h
theorem rates (g₁:List (Dial S)) (l:List K):∃h:K,0<h ∧ ∀v∈g₁,Prices v l h:=by
  let t:=0::(g₁.map Dial.cost)++(g₁.flatMap fun v=>l.map fun x=>rad (v.read x))
  obtain ⟨a,_,e,b⟩:=beyond (Gen.base (Ground K) t) t
  refine ⟨a,e,?_⟩
  intro v m
  have j:∀q∈t,q≤a:=fun q g=>by
    exact Std.le_of_lt (b q g (fun _ _ _ h=>h _ g))
  refine ⟨j _ (by simp only [t,List.mem_append,List.mem_cons];grind),?_⟩
  intro x i _
  apply j
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨v,m,List.mem_map.mpr ⟨x,i,rfl⟩⟩))

theorem invert (v:Dial S) (b:Base S) (a:S x) (n:x≠0):v.read (x⁻¹)= -v.read x:=by
  have r:=v.mult b.one b.one (by grind) (by grind)
  have h:=v.mult a (b.inv a n) n (by grind)
  rw [Field.mul_inv_cancel n] at h
  grind

def bound (v:Dial S) (h x:K):Prop:=S x ∧ (x≠0→v.read x≤h)
theorem merge (a:Base S) (h:bound v z x) (r:bound v z y):bound v (z+v.cost) (x+y):=by
  refine ⟨a.add h.1 r.1,?_⟩
  intro m
  by_cases d:x=0
  · have :=v.cp;obtain ⟨_,r⟩:=r;grind
  by_cases u:y=0
  · have :=v.cp;obtain ⟨_,h⟩:=h;grind
  exact v.tri h.1 r.1 d u m (h.2 d) (r.2 u)

theorem budget (a:Base S) (p:Prices v l x) (g:∀q∈l,S q)
    (h:∀q∈u,L q r₀∈l) (r:∀q∈u,bound v y (f q)):
    bound v (y+2*u.length*x) (value u L f r₀):=by
  have z:=p.1
  have k:=v.cp
  induction u with
  | nil =>
    simp only [List.length_nil,value,Variation.tot]
    exact ⟨a.zero,by grind⟩
  | cons q u ih =>
    have d:=ih (fun _ i=>h _ (by simp [i])) (fun _ i=>r _ (by simp [i]))
    have v₀:=h q (by simp)
    have b:=g _ v₀
    have c:=r q (by simp)
    have pc:=p.2 _ v₀
    have nn:0≤(u.length:K)*x:=OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (by grind)
    have t:bound v (y+x+2*u.length*x) (L q r₀*f q):=by
      refine ⟨a.mul b c.1,?_⟩
      intro n
      have h₁:L q r₀≠0:=by grind
      have h₂:f q≠0:=by grind
      rw [v.mult b c.1 h₁ h₂]
      have p₁:=pc h₁
      have p₂:=c.2 h₂
      unfold rad at p₁
      grind
    have t₂:bound v (y+x+2*u.length*x) (value u L f r₀):=by
      exact ⟨d.1,fun n=>by have :=d.2 n;grind⟩
    have j:=merge a t t₂
    rw [value_cons,List.length_cons,Semiring.natCast_succ]
    exact ⟨j.1,fun n=>by have :=j.2 n;grind⟩
end Dial

end Beacon
end
end Aperture101.Motion
