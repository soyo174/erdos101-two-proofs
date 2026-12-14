import ApertureMeridians101
import PalmGrid101
/- An actual grid from a dense nearly parallel pair, without any separate cutting assumption. -/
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

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra}
    {E F G:List (Quad V)} {e₁ e₂:Quad V} {x y:V→K} {Z:Quad V→K×K}
    {L:List (Quad V→Prop)} {T:Quad V→Prop}
    {p w α β δ ε R:K}

open Array101.OrderCut
variable {i j:Role}

theorem grid_raw (cp:Supremum K) (g:Crowded V R D i j) :
    ∃J, 0<J ∧ ∀I N, 0<I → ∃s : List V, ∃t x y w,
      N<t.length ∧ Grid s t x y w R i j J I := by
  obtain ⟨n,hn⟩:=Sundial.arch cp R
  let B:=Burst.tax (n+1) (8*(D+1)) (2*(D+1))
  have big:Partition.Big (supply free dots (remain (V:=V) R i j)) (6*B):=by
    intro N
    let k:=B*N+1
    let q:=fun (s:List V) (t:List (Quad V))=>k≤s.length ∧ s.length^2≤B*t.length
    have windows (l:Nat) : ∃d:Snapshot V K, Raw d.s d.t d.x d.y d.z R ∧ q d.s d.t ∧
        d.s.length≤B*(k+1) ∧ Cluster i j d.t d.x (tiny K l):=by
      obtain ⟨d,p,a,sz,de⟩:=g (256*(2*(D+1))*(k+1)) _ (tiny_pos K l)
      have o:∀i∈d.s,Box ((n+1:Nat):K) (d.x i):=by
        intro z e
        have:=p.bx z e
        rw [Semiring.natCast_succ]
        unfold Box at *
        grind
      rw [Nat.pow_two] at de
      have den:=Nat.le_trans de (Nat.mul_le_mul_right _ (Nat.le_succ D))
      obtain ⟨P,h,pay⟩:=Burst.restrict (L:=0) (by omega) (by omega) (by decide : 0<1)
        p.gr p.sh p.gp o den [] (by simp)
      have ar:Burst.Arena d.s d.t d.x d.y d.z (n+1) (8*(D+1)):=
        ⟨p.gr,p.sh,p.gp,o,by omega,by omega⟩
      obtain ⟨u,t,u₀,t₀,gr,th,k₀,b,b',_⟩:=Burst.localize ar p.th h.1 h.2.1 (by omega) sz pay
      have r:= (t₀.trans h.1).subset
      have m:Raw u t d.x d.y d.z R:=⟨gr,th,fun _ e=>p.sh _ (r e),
        fun _ e _ f=>p.gp _ (r e) _ (r f),fun _ e=>p.bx _ (u₀.subset e)⟩
      refine ⟨⟨u,t,_,_,_⟩,m,⟨k₀,?_⟩,b',fun _ e _ f=>a _ (r e) _ (r f)⟩
      rw [Nat.pow_two];exact b
    obtain ⟨s,t,x,X,Y,Z,f,u,⟨sz,bd⟩,gr⟩:=anchored free cp q windows
    have pos:N<t.length:=by
      apply Nat.lt_of_not_ge
      intro low
      have:=Nat.le_trans bd (Nat.mul_le_mul_left B low)
      have h:1≤s.length:=by unfold k at sz;omega
      have le:s.length≤s.length^2:=by
        simpa only [Nat.mul_one,Nat.pow_two] using Nat.mul_le_mul_left s.length h
      unfold k at sz;omega
    refine ⟨_,_,_,_,_,⟨t,x,X,Y,Z,f,u,rfl,rfl,rfl,rfl,rfl⟩,pos,?_,?_⟩
    · have h:=capacity f.nd f.ac
      unfold ledger;omega
    rw [Nat.mul_assoc]
    exact Nat.le_trans (ambient (w:=fun _=>((0:K),(0:K))) gr) (Nat.mul_le_mul_left 6 bd)
  obtain ⟨J,h,z⟩:=harvest (A:=free) (r:=dots) (R:=remain (V:=V) R i j) cp (closed_remain R i j) big
  refine ⟨_,Nat.mul_pos (show 0<4*(6*(6*B))+2 by omega) h,?_⟩
  intro I N p
  exact flattened (z _ _ (Nat.mul_pos (by decide) p))

end
end Aperture101.Day
