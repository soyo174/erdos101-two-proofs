import ApertureMoon101
/- A fixed polynomial remains sparse even near zero in the two physical line coordinates and any three angular coordinates. -/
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


def rate (V:Type) (J D:Nat) (R:K) (F:ChartCoef K) (n m k a:Nat) (ε:K):Prop:=
  ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K},
    a=s.length→Raw s t x y W R→Strong s t J→Height s t x y W→Frame s t x Y J R→
    D*count t (fun e=>Box ε (script n F (row5 k x W e)))<s.length^2

theorem sparse_plane (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D) (k m:Nat) (f:∃i∈ilist n 5,F i≠0):
    ∃a:Nat,∃b:K,0<b ∧ ∀u≥a,∀c≤b,rate V J D R F n m k u c:=by
  apply Classical.byContradiction
  intro no
  let miss (l:Nat) (c:Code m→K):=
    (∀i,Box (budget J R i) (c i)) ∧ Screen c R ∧
    ∃(s:List V) (t:List (Quad V)) (x y:V→K) (W:Quad V→K×K) (Y:V→Fin (m+1)→K),
      l≤s.length ∧ Raw s t x y W R ∧ Strong s t J ∧ Frame s t x Y J R ∧
      (∀i∈s,y i=survey c (Y i)) ∧
      s.length^2≤D*count t (fun e=>Box (tiny K l) (script n F (row5 k x W e)))
  have each (l:Nat):∃c,miss l c:=by
    apply Classical.byContradiction
    intro empty
    apply no
    refine ⟨l,_,tiny_pos K l,?_⟩
    intro u a b p s t x y W Y u₀ r g h w
    obtain ⟨c,c₀,c₁⟩:=real_image r w h
    apply Nat.lt_of_not_ge
    intro z
    apply empty
    refine ⟨c,c₀,screening rp r w h c₁,s,t,x,y,W,Y,by omega,r,g,w,c₁,
      Nat.le_trans z (Nat.mul_le_mul_left _ (count_mono _ ?_))⟩
    exact fun _ _ h=>h.widen p
  let C l:=(each l).choose
  obtain ⟨c,h,v⟩:=gaze (C:=C) cp (fun l=>(each l).choose_spec.1)
    (fun l=>(each l).choose_spec.2.1)
  obtain ⟨N,_,ε,p,e⟩:=canvas law cg bar cp rp jp k (rack R)
    (fun i _=>hue_poly n F c i) (portrait_live v f) _ dp
  have lp:=Std.le_of_lt (rack_pos rp)
  obtain ⟨l,w,z⟩:=Ultra.exists_at (free.both (free.tails (P:=fun n=>N≤n) ⟨N,fun _ t=>t⟩)
    (Coupled.freeze cp (portrait_coupled n F) h (show 0≤R+rack R by grind) p))
  obtain ⟨s,t,x,y,W,Y,b,r,g,o,q,v⟩:=(each l).choose_spec.2.2
  obtain ⟨σ,τ,fit⟩:=studio r o rp
  refine Nat.not_lt_of_ge (Nat.le_trans v (Nat.mul_le_mul_left _ ?_))
    (e (by omega) r g o fit)
  apply count_mono
  intro i j u
  rw [←portrait_eval]
  apply z _ (face_bounds k r fit rp lp j)
  rw [portrait_row r o fit q j]
  exact u

theorem five (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D) (k:Nat) (f:∃i∈ilist n 5,F i≠0):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
      ∀{s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→
      D*count t (fun e=>Box ε (script n F (row5 k X W e)))<s.length^2:=by
  obtain ⟨a,b,p,f⟩:=marshal (P:=fun m=>rate V J D R F n m k) (4096*J)
    (fun m _=>sparse_plane law cg bar cp rp jp dp k m f)
  refine ⟨a+4*J,by omega,_,p,?_⟩
  intro s t X Y W v r g h
  obtain ⟨m,l,Z,fr⟩:=Array101.Harp.frame cp r g (by omega) jp
  exact f _ l s.length (by omega) b (Std.le_refl _) rfl r g h fr

end Ridge
end
end Aperture101.Motion
