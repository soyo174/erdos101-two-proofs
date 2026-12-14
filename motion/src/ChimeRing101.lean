import ChimeCharge101
import ChimeCrop101
import ApertureReachBall101
namespace Array101.Chime
open Array101.Harp
open Array101.Wave
open Aperture101.Variation (tot tc tn Mesh mesh_of pencil Tangent)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {F G : List V} {L U : List (V→K)} {h₁ h₂ f g :V→K}
  {a₁ a₂ : (V→K)→K} {P:(V→K)→Prop}

variable {r₀ r₁ s₀ s₁:List V} {W W₀ W₁:List (Quad V)} 
  {ρ₀ ρ₁ :K} {𝔞 𝔟 D₀ D₁ D H₀ k₀ k₁ h₀ h₁ J₀ Q g₀ g₁ b₀ : Nat}

def collar {A:Type} (f:A→Nat) (r g:Nat) (e:A) := r<f e ∧ f e≤r+g

theorem belt {A:Type} (l:List A) (f:A→Nat) (r g:Nat):
    count l (fun i=>f i≤r)+count l (collar f r g)≤count l (fun i=>f i≤r+g):=by
  rw [count_total,count_total,count_total,←total_plus]
  apply total_mono;intro i _
  unfold collar yes;grind

theorem circle {A:Type} (l:List A) (f:A→Nat) (k g j:Nat) (p:0<j):
    ∃r:Nat,k≤r ∧ r+g≤k+j*g ∧ j*count l (collar f r g)≤count l (fun i=>f i≤k+j*g):=by
  apply Classical.byContradiction
  intro no
  let C:=count l (fun i=>f i≤k+j*g)
  have lower (n:Nat) (h:n≤j):
      n*(C+1)≤j*count l (fun i=>f i≤k+n*g):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have old:=ih (by omega)
      have add:C+1≤j*count l (collar f (k+n*g) g):=by
        apply Nat.lt_of_not_ge
        intro bad
        have:=Nat.mul_le_mul_right g h
        rw [Nat.succ_mul] at this
        exact no ⟨_,by omega,by omega,bad⟩
      have w:=Nat.mul_le_mul_left j (belt l f (k+n*g) g)
      rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc k]
      rw [Nat.mul_add] at w
      omega
  have z:=lower _ (Nat.le_refl j)
  change j*(C+1)≤j*C at z
  rw [Nat.mul_succ] at z;omega

def ringWidth (B:Nat):=8*(256*B)
def stretch (A H B:Nat):=1+Burst.toll A H*(2*ringWidth B)
def amp (A H B:Nat):=stretch A H B^2
def diameter (B:Nat):=4*ringWidth B

structure Yard (s:List V) (t:List (Quad V)) (x y:V→K) (w:Quad V→K×K)
    (A H:Nat):Prop where
  arena:Burst.Arena s t x y w A H
  thin:ThinLines s (point x y)

structure Venue (s:List V) (t:List (Quad V)) (x y:V→K) (w:Quad V→K×K)
    (A H:Nat) (W:List (Quad V)):Prop extends Yard s t x y w A H where
  sub:W.Sublist t
  good:∀e∈W,Burst.good s t x y w H e

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Venue.subset (a:Venue s t x y w 𝔞 H₀ W) (sub:W₀.Sublist W):
    Venue s t x y w 𝔞 H₀ W₀:=
  ⟨a.toYard,sub.trans a.sub,fun _ h=>a.good _ (sub.subset h)⟩

def near (s:List V) (x y:V→K) (w:Quad V→K×K)
    (W:List (Quad V)) (e:Quad V) (n:Nat):=
    Hol.select W (fun f=>Radar.dist s x y w e f≤n)

theorem Venue.thick (a:Venue s t x y w 𝔞 H₀ W)
    (p:0<k) (b:0<B) (j:256*B*k≤s.length) (m:s.length*s.length≤B*W.length):
    ∃e∈W,5*k*k≤(near s x y w W e (ringWidth B*k)).length:=by
  cases k with
  | zero=>omega
  | succ k=>
    have r:=a.arena
    have gr:=r.graph.restrict (List.Sublist.refl s) a.sub
      (fun _ h=>r.graph.g.vertices _ (a.sub.subset h))
    obtain ⟨e,h,F,u,nd,len,y⟩:=Burst.thick gr a.thin
      (fun _ h=>r.shines _ (a.sub.subset h))
      (fun _ h _ p=>r.gap _ (a.sub.subset h) _ (a.sub.subset p)) b j m
    refine ⟨e,h,Nat.le_trans len (nd.length_le_of_subset ?_)⟩
    intro i hi
    exact Abel.selected.mpr ⟨u hi,y i hi⟩

theorem Venue.shell (a:Venue s t x y w 𝔞 H₀ W) (h:e∈W) (c:r₀=Net.part s
    (Burst.Flash s t x y w e k)):
    r₀.Sublist s ∧ Raw r₀ (near s x y w W e k) x y w (𝔞:K) ∧
    r₀.length≤Burst.toll 𝔞 H₀*k:=by
  subst r₀
  let l:=Net.part s (Burst.Flash s t x y w e k)
  let C:=near s x y w W e k
  have m:l.Sublist s:=List.filter_sublist
  have b:C.Sublist t:=(show C.Sublist W from List.filter_sublist).trans a.sub
  have touch (f) (i:f∈C) (p) (j:attends f p):p∈l:=by
    have u:=b.subset i
    exact Net.mem.mpr ⟨incident_mem a.arena.graph u j,f,u,j,(select_in i).2⟩
  refine ⟨m,⟨a.arena.graph.restrict m b ?_,Burst.thin_down a.thin m,
    fun _ j=>a.arena.shines _ (b.subset j),
    fun _ i _ j=>a.arena.gap _ (b.subset i) _ (b.subset j),
    fun _ i=>a.arena.box _ (m.subset i)⟩,
    (a.arena.top (a.sub.subset h) (a.good e h)).halo a.arena.size k⟩
  intro f i
  exact ⟨touch f i _ (.inl rfl),touch f i _ (.inr (.inl rfl)),
    touch f i _ (.inr (.inr (.inl rfl))),touch f i _ (.inr (.inr (.inr rfl)))⟩

theorem Venue.ceiling (a:Venue s t x y w 𝔞 H₀ W) (p:e∈W)
    (r:n≤2*ringWidth B*k):
    (near s x y w W e n).length≤amp 𝔞 H₀ B*k^2:=by
  obtain ⟨_,g,l⟩:=a.shell (k:=n) p rfl
  refine Nat.le_trans (sides g.gr).2.2 ?_
  unfold amp
  rw [←Nat.mul_pow]
  apply Nat.pow_le_pow_left _ 2
  apply Nat.le_trans l
  have:=Nat.mul_le_mul_left (Burst.toll 𝔞 H₀) r
  unfold stretch;grind

theorem Venue.focus (a:Venue s t x y w 𝔞 H₀ W)
    (p:0<k) (b:0<B) (j:256*B*k≤s.length) (m:s.length*s.length≤B*W.length)
    (z:0<J) (u:J*g₀≤k):
    ∃e∈W,∃r:Nat, r≤2*ringWidth B*k ∧
    5*k*k≤(near s x y w W e r).length ∧
    J*count W (collar (Radar.dist s x y w e) r g₀)≤amp 𝔞 H₀ B*k^2:=by
  obtain ⟨e,h,f⟩:=a.thick p b j m
  obtain ⟨r,l,c,b₀⟩:=circle W (Radar.dist s x y w e) (ringWidth B*k) g₀ J z
  have v:=Nat.le_mul_of_pos_left k (show 0<ringWidth B by unfold ringWidth;omega)
  have w₁:ringWidth B*k+J*g₀≤2*ringWidth B*k:=by rw [Nat.mul_assoc];omega
  refine ⟨e,h,r,by omega,Nat.le_trans f ?_,Nat.le_trans b₀ (a.ceiling h w₁)⟩
  exact count_sub W (p:=fun i=>Radar.dist s x y w e i≤ringWidth B*k)
    (fun _ i=>Nat.le_trans i l)

end
end Array101.Chime

#print axioms Array101.Chime.Venue.shell