import WaveWall101
import WaveMatch101
namespace Array101.Wave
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

theorem BigNear (r:Raw s t x y w R) (li:Lift t x z S T)
    (he:e∈t) (ij:i≠o) (bo:rad (z (name o e))≤C) (bi:rad (z (name i e))≤C)
    (j:Role) : rad (z (name j e))≤(4*R+1)*C:=by
  obtain ⟨ao,_⟩:=z_link r li he o i
  obtain ⟨bj,u⟩:=z_link r li he o j
  have q:rad (S e)≤2*C:=by
    have low:=OrderedRing.mul_le_mul_of_nonneg_left (rad_delta r.gp ij he) (mag_nonneg (S e))
    have t:=rad_add (z (name i e)) (-z (name o e))
    rw [show z (name i e)+ -z (name o e)=S e*(x (name i e)-x (name o e)) by grind,
      mag_mul,show rad (-z (name o e))=rad (z (name o e)) by unfold rad;grind] at t
    grind
  have y:=OrderedRing.mul_le_mul_of_nonneg_right q (mag_nonneg (x (name j e)-x (name o e)))
  have cp:=OrderedRing.mul_le_mul_of_nonneg_left u (show 0≤2*C by have:=mag_nonneg (S e);grind)
  have t:=rad_add (S e*(x (name j e)-x (name o e))) (z (name o e))
  rw [←bj,mag_mul] at t
  grind

theorem other (i:Role) : ∃a b:Role,a≠b ∧ a≠i ∧ b≠i:=by
  cases i with
  | A=> exact ⟨.B,.C,by simp⟩
  | B=> exact ⟨.A,.C,by simp⟩
  | C=> exact ⟨.A,.B,by simp⟩
  | D=> exact ⟨.A,.B,by simp⟩

theorem peer (r:Raw s t x y w R) (li:Lift t x z S T) (he:e∈t)
    (ep:∃j:Role,name j e=p):
    ∃q∈s,attends e q ∧ q≠p ∧ rad (z p)≤(4*R+1)*rad (z q):=by
  obtain ⟨i,rfl⟩:=ep
  obtain ⟨a,b,ab,ai,bi⟩:=other i
  by_cases h:rad (z (name a e))≤rad (z (name b e))
  · exact ⟨_,designate r.gr b _ he,chosen b e,role_distinct (r.gr.g.properE _ he) bi,
      BigNear r li he ab (by exact Std.le_refl _) h i⟩
  exact ⟨_,designate r.gr a _ he,chosen a e,role_distinct (r.gr.g.properE _ he) ai,
      BigNear r li he (Ne.symm ab) (by exact Std.le_refl _) (by grind) i⟩

theorem singlemem (nd:s.Nodup) (m:p∈s):count s (·=p)=1:=by
  let u:=Hol.select s (·=p)
  have a:0<u.length:=List.length_pos_of_mem (Abel.selected.mpr ⟨m,rfl⟩ : p∈u)
  have b:u.length≤[p].length:=
    List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      (fun _ h=>List.mem_singleton.mpr (select_in h).2)
  change u.length=1
  simp at b;omega

theorem launch (r:Raw s t x y w R) (li:Lift t x z S T) (g:Strong s t d)
    (sp:p∈s) (ns:2≤s.length) :
    s.length≤2*d*count s (fun q=>rad (z p)≤(4*R+1)*rad (z q)):=by
  let U:=Hol.select t (link (·=p))
  have a:=g (·=p)
  have j:=Abel.cntSplit s (·=p)
  rw [singlemem r.gr.nv sp,Nat.one_mul] at a
  rw [singlemem r.gr.nv sp] at j
  have b:s.length≤2*d*U.length:=by
    rw [Nat.mul_assoc];unfold U;change _≤2*(d*count _ _);omega
  let H:=Hol.select s (fun q=>rad (z p)≤(4*R+1)*rad (z q))
  have pair (e:Quad V) : ∃q:V,e∈U→q∈H ∧ attends e q ∧ q≠p:=by
    by_cases u:e∈U
    · obtain ⟨he,i,_,eq,_⟩:=select_in u
      obtain ⟨q,hq,v,n,t⟩:=peer r li he ⟨i,eq⟩
      exact ⟨q,fun _=>⟨Abel.selected.mpr ⟨hq,t⟩,v,n⟩⟩
    exact ⟨p,fun h=>False.elim (u h)⟩
  have info (e:Quad V) (he:e∈U): attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in he;rw [←eq];exact chosen i e
  let f:=fun e=>(pair e).choose
  have y (e:Quad V) (he:e∈U):= (pair e).choose_spec he
  refine Nat.le_trans b (Nat.mul_le_mul_left _ (Abel.charge (m:=H) (f:=f)
    (r.gr.nd.sublist List.filter_sublist) (fun _ h=>(y _ h).1) ?_))
  intro e he i hi eq
  have z₁:attends e (f i):=eq ▸ (show attends e (f e) from (y _ he).2.1)
  exact Variation.two_labels r.gr r.sh r.gp (select_in he).1 (select_in hi).1 z₁
    (y _ hi).2.1 (info _ he) (info _ hi) (y _ hi).2.2

end
end Array101.Wave
