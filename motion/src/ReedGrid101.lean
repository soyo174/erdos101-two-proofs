import ReedCount101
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

variable {I₀ J₀:Nat×Nat} {a₀ b₀:V} {M₀:List (Nat×Nat)}

def diam (L:List (Quad V)) (S:Quad V→K×K) (δ:K):=
  ∀e∈L,∀f∈L,Box δ ((S e).1-(S f).1) ∧ Box δ ((S e).2-(S f).2)

theorem grid (cp:Supremum K) (r:wide R<(B:K)) (p:0<δ) (H:K) (N D:Nat):
    ∃M:Nat,0<M ∧ ∀{s:List V} {T:List (Quad V)} {x y:V→K} {w S:Quad V→K×K},
    Raw s T x y w R→M≤s.length→s.length^2≤D*T.length→bounded T S H→Align T x S δ→
    ∃u:List V,u.Sublist s ∧ ∃L:List (Quad V),L.Sublist T ∧
      Raw u L x y w R ∧ N≤u.length ∧ u.length^2≤(2*price D B)^2*L.length ∧ diam L S (δ+δ):=by
  obtain ⟨n,z⟩:=within cp H p
  let l:=box (List.range n) (List.range n)
  refine ⟨load l.length N D,Nat.succ_pos _,?_⟩
  intro s T x y w S h size rich₀ b align
  let P:=code H δ S
  have seen (e) (m:e∈T) (_:True):∃j∈l,P j e:=by
    obtain ⟨i,u,v⟩:=z _ (b _ m).1
    obtain ⟨j,k,o⟩:=z _ (b _ m).2
    exact ⟨(i,j),mem_box.mpr ⟨u,k⟩,v,o⟩
  have u:=Meadow.charge (H:=P) seen
  rw [show count T (fun _=>True)=T.length by simp [count]] at u
  have z:=payments (H:=H) h p r align (show l.Nodup from cleanBox List.nodup_range List.nodup_range)
  obtain ⟨j,_,high,pay⟩:=choose l _ _ size (Nat.le_trans rich₀ (Nat.mul_le_mul_left _ u)) z
  let L:=select T (P j)
  have sub:L.Sublist T:=List.filter_sublist
  have t:=h.restrict sub
  obtain ⟨u,o,v,k⟩:=footprint t
  obtain ⟨a,c⟩:=space t
  have big:N≤u.length:=by
    have z:=Hol.Physical.sides v.gr
    apply Nat.le_of_not_gt
    intro no
    exact Nat.not_lt_of_le (Nat.le_trans z.2.2 (Nat.pow_le_pow_left (Nat.le_of_lt no) _)) high
  have den:=rich (i:=price D B) a c pay (Nat.lt_of_le_of_lt (Nat.zero_le _) high)
  refine ⟨_,o,_,sub,v,big,Nat.le_trans (Nat.pow_le_pow_left k _) den,?_⟩
  intro e he f hf
  obtain ⟨_,a,b⟩:=select_in he
  obtain ⟨_,u,v⟩:=select_in hf
  unfold Box at *;grind

end
end Array101.Reed
#print axioms Array101.Reed.grid