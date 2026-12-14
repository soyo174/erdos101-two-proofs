import ApertureOracles101
/- Poles in the first role gap, and bounded projective charts. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Net (dots Shines)
open Array101.Hol Array101.Hol.Physical
variable {s:List V} {x y:V→K} {Z:Quad V→K×K}
    {H R t a b c d u v w ε:K} {f₁ f₂ f₃:V→K}


def next (e:Quad V) : Quad V := ⟨e.b,e.c,e.d,e.a⟩
def prev (e:Quad V) : Quad V := ⟨e.d,e.a,e.b,e.c⟩

def roll : Nat→Quad V→Quad V
| 0,e => e
| k+1,e => roll k (next e)

theorem next_attends (e:Quad V) (i:V) : attends (next e) i ↔ attends e i := by
  simp only [next,attends]
  grind

theorem roll_attends (k:Nat) (e:Quad V) (i:V) : attends (roll k e) i ↔ attends e i := by
  induction k generalizing e with
  | zero=>rfl
  | succ k ih=>rw [roll,ih,next_attends]

def rr (R:K) := 4*R*(4*R)
def pole (d x:K) := d-2*x
def spin (H d x:K) := H/pole d x
def rise (H d:K) (x:V→K) := fun i=>spin H d (x i)
def liftY (d:K) (x y:V→K) := fun i=>2*y i/pole d (x i)
def liftZ (H d:K) (Z:Quad V→K×K) :=
  fun e:Quad V=>((d*(Z (prev e)).1+2*(Z (prev e)).2)/H,-(Z (prev e)).1)

structure Well (s:List V) (W:List (Quad V)) (x y:V→K) (Z:Quad V→K×K) (R:K) : Prop where
  graph : FrameGraph s W (point x y)
  thin : ThinLines s (point x y)
  shines : Shines W x y Z
  gap : Gap dots W x
  box : ∀i∈s,Box R (x i)
  used : ∀i∈s,∃e∈W,attends e i

structure North (x:V→K) (W:List (Quad V)) (R d:K) : Prop where
  bound : Box (2*R) d
  separate : ∀e∈W, 1≤pole d (x e.a) ∧ pole d (x e.b)≤ -1 ∧
                         pole d (x e.c)≤ -1 ∧ pole d (x e.d)≤ -1

theorem Well.north (h:Well s W x y Z R) (nz:W≠[]) : ∃d, North x W R d := by
  obtain ⟨e,u,top⟩:= Radar.high nz (fun f=>x f.a)
  obtain ⟨l,g,_⟩:=h.graph.g.vertices _ u
  have a:=h.box _ l
  have b:=h.box _ g
  have ab : x e.a+1≤x e.b := (h.gap e u e u).1
  refine ⟨2*x e.a+1,?_,?_⟩
  · unfold Box at *; grind
  intro f v
  have ef : x e.a+1≤x f.b := (h.gap e u f v).1
  have ff : x f.b+1≤x f.c ∧ x f.c+1≤x f.d := (h.gap f v f v).2
  have := top f v
  unfold pole
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Well.away (h:Well s W x y Z R) (p:North x W R d) (i:V) (m:i∈s) :
    1≤pole d (x i) ∨ pole d (x i)≤ -1 := by
  obtain ⟨e,v,g⟩:=h.used _ m
  have:=p.separate e v
  rcases g with rfl|rfl|rfl|rfl <;> grind

theorem Well.nonzero (h:Well s W x y Z R) (p:North x W R d) (i:V) (m:i∈s) :
    pole d (x i)≠0 := by have:=h.away p _ m;grind

theorem rr_big (r:1≤R) : 1≤rr R ∧ 4*R≤rr R := by
  have a:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤4*R by grind) (show 0≤4*R by grind)
  unfold rr
  grind

theorem pole_bound (p:Box (2*R) d) (h:Box R t) : Box (4*R) (pole d t) := by
  unfold Box at *
  unfold pole
  grind

theorem spin_data (r:1≤R) (b:Box (4*R) (pole d t))
    (p:1≤pole d t ∨ pole d t≤ -1) :
    spin (rr R) d t * pole d t=rr R ∧ Box (rr R) (spin (rr R) d t) ∧
    (1≤pole d t → 1≤spin (rr R) d t) ∧ (pole d t≤ -1 → spin (rr R) d t≤ -1) := by
  have eq : spin (rr R) d t * pole d t=rr R := Field.div_mul_cancel (by grind)
  have g:=rr_big r
  refine ⟨eq,?_,?_,?_⟩
  · have m := OrderedRing.mul_le_mul_of_nonneg_left
      (show 1≤Net.rad (pole d t) by unfold Net.rad; grind)
      (Burst.mag_nonneg (spin (rr R) d t))
    rw [Semiring.mul_one,←Burst.mag_mul,eq] at m
    apply (Net.rad_box _ _).mp
    have : Net.rad (rr R)=rr R := by unfold Net.rad;grind
    rwa [this] at m
  · intro p
    apply Classical.byContradiction
    intro no
    have m:=OrderedRing.mul_lt_mul_of_pos_right (show spin (rr R) d t<1 by grind) (show 0<pole d t by grind)
    unfold Box at b;grind
  intro p
  apply Classical.byContradiction
  intro no
  have m:=OrderedRing.mul_lt_mul_of_pos_right (show -1<spin (rr R) d t by grind) (show 0< -pole d t by grind)
  unfold Box at b;grind

theorem spin_gap (r:1≤R) (b:Box (4*R) (pole d t)) (c:Box (4*R) (pole d u))
    (p:pole d t≤ -1) (q:pole d u≤ -1) (h:t+1≤u) : spin (rr R) d t+1≤spin (rr R) d u := by
  have k := (spin_data r b (.inr p)).1
  have l := (spin_data r c (.inr q)).1
  have e := congrArg (fun x=>x*pole d u) k
  have f := congrArg (fun x=>x*pole d t) l
  have de : (spin (rr R) d u-spin (rr R) d t)*(pole d t*pole d u)=
      rr R*(2*(u-t)) := by
    have : pole d t-pole d u = 2*(u-t) := by unfold pole;grind
    grind
  have g := (b.prod c).2
  have v := rr_big r
  change pole d t*pole d u≤rr R at g
  have pp := OrderedRing.mul_pos (show 0< -pole d t by grind) (show 0< -pole d u by grind)
  have w := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤2*(u-t) by grind)
    (show 0≤rr R by grind)
  apply Classical.byContradiction
  intro no
  have a:=OrderedRing.mul_lt_mul_of_pos_right
    (show spin (rr R) d u-spin (rr R) d t<1 by grind)
    (show 0<pole d t*pole d u by grind)
  grind

theorem Well.new_gap (h:Well s W x y Z R) (r:1≤R) (p:North x W R d) :
    Gap dots (W.map next) (rise (rr R) d x) := by
  intro e u f v
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp u
  obtain ⟨f,n,rfl⟩ := List.mem_map.mp v
  obtain ⟨a,b,c,l⟩ := p.separate e m
  obtain ⟨a',b',c',l'⟩ := p.separate f n
  have w (i:V) (hi:i∈s) := pole_bound p.bound (h.box i hi)
  obtain ⟨_,eb,ec,ed⟩ := h.graph.g.vertices _ m
  obtain ⟨fa,_,fc,fd⟩ := h.graph.g.vertices _ n
  have g:=h.gap e m f n
  refine ⟨spin_gap r (w _ eb) (w _ fc) b c' g.2.1,
    spin_gap r (w _ ec) (w _ fd) c l' g.2.2,?_⟩
  have y:=(spin_data r (w _ ed) (.inr l)).2.2.2 l
  have z:=(spin_data r (w _ fa) (.inl a')).2.2.1 a'
  change spin (rr R) d (x e.d)+1≤spin (rr R) d (x f.a)
  grind
end
end Aperture101.Meridian
