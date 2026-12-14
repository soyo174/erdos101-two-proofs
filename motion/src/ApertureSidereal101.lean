import ApertureCockade101
/- Robust decoding of a missing angle from a prescribed cross ratio. -/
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

variable {δ:K} {Q m:Nat}

variable {q l:Role} {P U G:List (Quad V)} {L:V→Quad V→Prop}

theorem go_ne (h:q≠l) : go q≠go l := by
  cases q <;> cases l <;> simp_all [go]

theorem spin_ne (k:Nat) (h:q≠l) : spinRole k q≠spinRole k l := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact go_ne ih

theorem gap_apart (p:Gap dots W x) (m:e∈W) (d:q≠l) :
    x (name q e)+1≤x (name l e) ∨ x (name l e)+1≤x (name q e) := by
  have h : x e.a+1≤x e.b ∧ x e.b+1≤x e.c ∧ x e.c+1≤x e.d:=p _ m _ m
  cases q <;> cases l <;> simp only [name] <;> grind

theorem roll_apart (p:Gap dots W x) (m:e∈W) (k:Nat) (d:q≠l) :
    x (name q (roll k e))+1≤x (name l (roll k e)) ∨
    x (name l (roll k e))+1≤x (name q (roll k e)) := by
  rw [←spin_label,←spin_label]
  exact gap_apart p m (spin_ne _ d)

theorem near_inv (h:Box δ (u-d)) (p:δ+δ≤1) (m:a+1≤d ∨ d+1≤a) :
    u-a≠0 ∧ Box 2 ((u-a)⁻¹) := by
  have l : 1≤2*Net.rad (u-a) := by unfold Net.rad;unfold Box at h;grind
  have n:u-a≠0:=by unfold Box at h;grind
  have k:=OrderedRing.mul_le_mul_of_nonneg_left l (Burst.mag_nonneg (u-a)⁻¹)
  have g:Net.rad ((u-a)⁻¹)*Net.rad (u-a)=1 := by
    rw [←Burst.mag_mul,Field.inv_mul_cancel n]
    unfold Net.rad
    grind
  exact ⟨n,(Net.rad_box _ _).mp (by grind)⟩

def scar (t a b c d:K) := t*((b-a)*(d-c))-(c-a)*(d-b)
def signal (R:K) := (1+4*R)*2*2

theorem scar_shift (p:Box δ (scar t a b c d))
    (a0:Box R a) (b0:Box R b) (c0:Box R c)
    (h:Box δ (u-d)) (w:Box δ (t*(u-d))) : Box (δ*(1+4*R)) (scar t a b c u) := by
  have x:= (show Box (2*R) (b-a) by unfold Box at *;grind).prod w
  have y:= (show Box (2*R) (c-a) by unfold Box at *;grind).prod h
  unfold Box at p x y ⊢
  unfold scar at *
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem scar_identity (t:K) (p:u-a≠0) (q:u-b≠0) (z:u-c≠0) :
    (1-t)*(u-a)⁻¹+t*(u-b)⁻¹-(u-c)⁻¹=
      scar t a b c u*(u-a)⁻¹*(u-b)⁻¹*(u-c)⁻¹ ∧
    a*((1-t)*(u-a)⁻¹)+b*(t*(u-b)⁻¹)-c*(u-c)⁻¹=
      u*((1-t)*(u-a)⁻¹+t*(u-b)⁻¹-(u-c)⁻¹) := by
  have fa:=Field.inv_mul_cancel p
  have fb:=Field.inv_mul_cancel q
  have fc:=Field.inv_mul_cancel z
  have h : (1-t)*(u-a)⁻¹+t*(u-b)⁻¹-(u-c)⁻¹ =
      ((1-t)*(u-b)*(u-c)+t*(u-a)*(u-c)-(u-a)*(u-b))*(u-a)⁻¹*(u-b)⁻¹*(u-c)⁻¹ := by grind
  have m : (1-t)*(u-b)*(u-c)+t*(u-a)*(u-c)-(u-a)*(u-b) = scar t a b c u := by unfold scar;grind
  exact ⟨by rwa [m] at h, by grind⟩

def linked (t δ:K) (x:V→K) (l:Role) (k:Nat) (d₀:V→K) (e:Quad V) :=
  let z:=roll k e
  let w:=d₀ (name l e)-x z.d
  Box δ (scar t (x z.a) (x z.b) (x z.c) (x z.d)) ∧ Box δ w ∧ Box δ (t*w)

def matchesAt (t ε:K) (k:Nat) (x:V→K) (u:K) (e:Quad V) :=
  held x (fun i=>(1-t)*(u-x i)⁻¹) (fun i=>t*(u-x i)⁻¹)
    (fun i=>(u-x i)⁻¹) ε (roll k e)

theorem signal_scale (r:1≤R) (p:0<ε) :
    ∃δ:K,0<δ ∧ δ+δ≤1 ∧ (R+1)*(δ*signal R)≤ε := by
  obtain ⟨a,v,m,t⟩:= small p (show (0:K)<1 by grind)
  have l:2≤signal R := by unfold signal;grind
  have g:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤R+1 by grind) (show 0≤signal R by grind)
  obtain ⟨δ,w,e⟩:=scale_down (w:=(R+1)*signal R) (by grind) v
  have n:=OrderedRing.mul_le_mul_of_nonneg_left (show 2≤(R+1)*signal R by grind) (Std.le_of_lt w)
  exact ⟨δ,w,by grind,by grind⟩

theorem reads (r:1≤R) (p:0<δ) (j:δ+δ≤1) (scl:(R+1)*(δ*signal R)≤ε)
    (v:Gap dots W x) (bx:∀i,attends f i→Box R (x i)) (m:f∈W)
    (h:Box δ (scar t (x (roll k f).a) (x (roll k f).b) (x (roll k f).c) (x (roll k f).d)))
    (g:Box δ (u-x (roll k f).d)) (g':Box δ (t*(u-x (roll k f).d))) :
    matchesAt t ε k x u f := by
  let z:=roll k f
  have b (q:Role) := bx _ ((roll_attends k f _).mp (chosen q z))
  have c : Box R (x z.d):=b .D
  have o : Box (R+1) u := by unfold z at c;unfold Box at *;grind
  have ea:=near_inv g j (roll_apart v m k (show Role.A≠.D by intro e;cases e))
  have eb:=near_inv g j (roll_apart v m k (show Role.B≠.D by intro e;cases e))
  have ec:=near_inv g j (roll_apart v m k (show Role.C≠.D by intro e;cases e))
  have ex:=scar_shift h (b .A) (b .B) (b .C) g g'
  let y:=(u-x z.c)⁻¹
  have qr:=Burst.mag_nonneg y
  have hz:=((ex.prod ea.2).prod eb.2).prod ((Net.rad_box y _).mp (Std.le_refl _))
  rw [show δ*(1+4*R)*2*2=δ*signal R by unfold signal;grind] at hz
  have s:=OrderedRing.mul_nonneg (Std.le_of_lt p) (show 0≤signal R by unfold signal;grind)
  have sl:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤R+1 by grind) s
  have r₁:=OrderedRing.mul_le_mul_of_nonneg_right (show δ*signal R≤ε by grind) qr
  have r₂:=OrderedRing.mul_le_mul_of_nonneg_right scl qr
  obtain ⟨e1,e2⟩:=scar_identity t ea.1 eb.1 ec.1
  refine ⟨?_,?_,?_⟩
  · have h0:=Field.inv_mul_cancel ec.1
    change (u-x (name .C (roll k f)))⁻¹≠0
    grind
  · rw [show (roll k f).a=name .A (roll k f) by rfl,
        show (roll k f).b=name .B (roll k f) by rfl,
        show (roll k f).c=name .C (roll k f) by rfl,e1]
    exact hz.widen r₁
  rw [show (roll k f).a=name .A (roll k f) by rfl,
      show (roll k f).b=name .B (roll k f) by rfl,
      show (roll k f).c=name .C (roll k f) by rfl,e2,e1]
  exact (o.prod hz).widen (show _ ≤ ε*Net.rad y by grind)

theorem telescope (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (hd:0<D) (hq:0<Q) (k:Nat) :
    ∃m:Nat,0<m ∧ ∀R:K,1≤R→∃δ:K,0<δ∧
    ∀{s:List V} {W:List (Quad V)} {x y:V→K} {Z:Quad V→K×K},
      m≤s.length → s.length*s.length≤D*W.length →
      FrameGraph s W (point x y)→ThinLines s (point x y)→
      Shines W x y Z→Gap dots W x→ (∀i∈s,Box R (x i)) →
      ∀(l:Role),l≠spinRole k .D → ∀(t:K) (d₀:V→K),
      Q*count W (linked t δ x l k d₀)≤W.length := by
  have h:0<2*(D*Q):=Nat.mul_pos (by decide) (Nat.mul_pos hd hq)
  obtain ⟨m,j,g⟩:=spinning cg bar cp hd
    (show 0<starCost D Q from Nat.mul_pos (by decide) (Nat.mul_pos h h)) k
  refine ⟨m,j,?_⟩
  intro R r
  obtain ⟨ε,p,y⟩:=g _ r
  obtain ⟨δ,u,z,t⟩:=signal_scale r p
  refine ⟨δ,u,?_⟩
  intro s W x a Z sz dn gr th sh gp bx l v T d₀
  let P:=part W (linked T δ x l k d₀)
  let L:=fun i=>matchesAt T ε k x (d₀ i)
  have b : P.Sublist W := List.filter_sublist
  refine star_bound gr v b (L:=L) ?_ dn hd fun i=>y sz dn gr th sh gp bx
    (fun j=>(1-T)*(d₀ i-x j)⁻¹) (fun j=>T*(d₀ i-x j)⁻¹) (fun j=>(d₀ i-x j)⁻¹)
  intro e m f n eq
  rw [spin_label,spin_label] at eq
  change (roll k e).d=(roll k f).d at eq
  obtain ⟨_,_,a',b'⟩:=mem.mp m
  obtain ⟨f0,f1,_⟩:=mem.mp n
  rw [eq] at a' b'
  exact reads r u z t gp (fun i c=>bx _ (incident_mem gr f0 c)) f0 f1 a' b'
end
end Aperture101.Meridian
