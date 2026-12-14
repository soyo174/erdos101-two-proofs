import ApertureBeamLocal101
/- Only one bounded second template is needed: on it a single price-controlled row survives. -/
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

open Array101.Hol (count select_in)
open Array101.Wave (link singlemem)
open CapVal101 (attends)

theorem escape (r:Raw s t X Y W R) (u:Strong s t d₀) (m:2≤s.length)
    (sz:(2*d₀+1)*F.length<s.length):
    ∃e∈t,∀i:Role,name i e∉F:=by
  have short:F.length<s.length:=by rw [Nat.add_mul] at sz;omega
  have long:2*d₀*F.length<s.length:=by rw [Nat.add_mul] at sz;omega
  have good:∃p∈s,p∉F:=by
    apply Classical.byContradiction
    intro h
    have j:s⊆F:=fun p i=>Classical.byContradiction (fun a=>h ⟨_,i,a⟩)
    exact (Nat.not_le_of_lt short) (r.gr.nv.length_le_of_subset j)
  obtain ⟨p,mp,np⟩:=good
  let U:=Array101.Hol.select t (link (·=p))
  have a:=u (·=p)
  have j:=Array101.Abel.cntSplit s (·=p)
  rw [singlemem r.gr.nv mp,Nat.one_mul] at a
  rw [singlemem r.gr.nv mp] at j
  have b:s.length≤2*d₀*U.length:=by
    rw [Nat.mul_assoc];unfold U;change _≤2*(d₀*count _ _);omega
  apply Classical.byContradiction
  intro fail
  have one (e:Quad V) (m:e∈U):attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in m
    rw [←eq]
    exact chosen i e
  have pair (e:Quad V):∃q:V,e∈U→q∈F ∧ attends e q ∧ q≠p:=by
    by_cases k:e∈U
    · have d:¬∀i:Role,name i e∉F:=fun v=>fail ⟨_,(select_in k).1,v⟩
      obtain ⟨i,z⟩:=Classical.not_forall.mp d
      have h:name i e∈F:=Classical.byContradiction z
      exact ⟨_,fun _=>⟨h,chosen i e,by grind⟩⟩
    exact ⟨p,fun h=>(k h).elim⟩
  let f:=fun e=>(pair e).choose
  have y (e:Quad V) (he:e∈U):=(pair e).choose_spec he
  have r':U.length≤F.length:=by
    refine Array101.Abel.charge (f:=f) (r.gr.nd.sublist List.filter_sublist) (fun _ he=>(y _ he).1) ?_
    intro e he i hi eq
    have m:attends e (f i):=eq ▸ (show attends e (f e) from (y _ he).2.1)
    exact Variation.two_labels r.gr r.sh r.gp (select_in he).1 (select_in hi).1 m
      (y _ hi).2.1 (one _ he) (one _ hi) (y _ hi).2.2
  exact Nat.not_le_of_lt long (Nat.le_trans b (Nat.mul_le_mul_left _ r'))

theorem Renewed.witness (a:Base S) (g₀:∀q∈l,S q)
    (w:Renewed s t X Z S l ((2*d₀+1)*g₁.length+1)) (p:Cash t X Z S) (sz:s.length≤m)
    (r:∀v∈g₁,Dial.Prices v l x) (t₀:Raw s t X Y W R) (j:Scalar t X f)
    (h:∀i∈s,S (Z i*f i)) (nz:∀i∈s,Z i*f i≠0)
    (c:∀i∈s,∀v∈g₁,rad (v.read (Z i*f i))≤y) (u:Strong s t d₀) (ms:2≤s.length):
    ∃e∈t,quietPrice X Z g₁ (x+(roomFee m x+2*y)) e:=by
  have see:Hull.Seen s t:=by
    intro e k i
    have mem₀:=t₀.gr.g.vertices e k
    cases i <;> simp [name,mem₀]
  obtain ⟨F,_,bill,pay⟩:=w.control a g₀ p sz r see j h nz c
  have short:(2*d₀+1)*F.length<s.length:=by
    apply Nat.lt_of_not_ge
    intro v
    have q:=Nat.mul_le_mul_left g₁.length v
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2*d₀+1),Nat.mul_assoc] at bill
    have :0<F.length:=by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,Nat.mul_zero] at v
      omega
    omega
  obtain ⟨e,k,b⟩:=escape t₀ u ms short
  exact ⟨e,k,pay _ k b⟩

end Beacon
end
end Aperture101.Motion
