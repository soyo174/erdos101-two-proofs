import ApertureCompass101
/- A heavy p star and its q stars turn a sparse value test into a sparse conditional-prediction test. -/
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

theorem role_distinct (h:CapAD101.proper e) (u:l≠q) : name l e≠name q e := by
  simp [CapAD101.proper] at h
  cases l <;> cases q <;> simp [name] at * <;> grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem role_unique (g:FrameGraph s W (point x y)) (u:l≠q) (m:e∈W) (n:f∈W)
    (a:name l e=name l f) (b:name q e=name q f) : e=f := by
  have p:=role_distinct (g.g.properE _ m) u
  apply common_pair (a:=name l e) (b:=name q e) g m n
  · exact inner_of_attends (chosen _ _) (chosen _ _) p
  rw [a,b]
  exact inner_of_attends (chosen _ _) (chosen _ _) (role_distinct (g.g.properE _ n) u)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem slice_tally (g:FrameGraph s W (point x y)) (u:l≠q) (v:P.Sublist W)
    (o:U.Sublist P) (row:∀e∈U,name l e=i)
    (p:∀e∈P,∀f∈P,name q e=name q f→L (name l e) f) :
    total U (fun e=>frequency P (name q) (name q e))≤count W (L i) := by
  have flip : total U (fun e=>frequency P (name q) (name q e)) =
      total P (fun f=>count U (fun e=>name q f=name q e)) := by
    simp only [frequency,count_total]
    exact total_flip U P (fun e f=>yes (name q f=name q e))
  rw [flip,count_total]
  refine Nat.le_trans ?_ (total_sub v _)
  apply total_mono
  intro f b
  let M:=part U (fun e=>name q f=name q e)
  change M.length≤yes (L i f)
  by_cases em:M=[]
  · rw [em];exact Nat.zero_le _
  obtain ⟨e,r⟩:=List.exists_mem_of_ne_nil _ em
  obtain ⟨a,w⟩:=mem.mp r
  have le:=p _ (o.subset a) _ b w.symm
  rw [row e a] at le
  rw [show yes (L i f)=1 by simp [yes,le]]
  have h:M.Nodup:=cell (g.nd.sublist (o.trans v))
  apply h.length_le_of_subset (l₂:=[e])
  intro j c
  obtain ⟨y,m⟩:=mem.mp c
  exact List.mem_singleton.mpr (role_unique g u (v.subset (o.subset y))
    (v.subset (o.subset a)) ((row j y).trans (row e a).symm) (m.symm.trans w))

def starCost (D Q:Nat) := 2*((2*(D*Q))*(2*(D*Q)))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem star_bound (g:FrameGraph s W (point x y)) (u:l≠q) (v:P.Sublist W)
    (p:∀e∈P,∀f∈P,name q e=name q f→L (name l e) f)
    (den:s.length*s.length≤D*W.length) (hd:0<D)
    (t:∀i,starCost D Q*count W (L i)≤W.length) : Q*P.length≤W.length := by
  let k:=2*(D*Q)
  let G:=part P (fun e=>s.length≤k*frequency P (name q) (name q e))
  have gp:G.Sublist P:=List.filter_sublist
  have a : k*P.length≤s.length^2+k*G.length :=
    Array101.Hol.partition s P (name q) k fun e m=>incident_mem g (v.subset m) (chosen q e)
  let U:=part G fun e=>s.length≤k*frequency G (name l) (name l e)
  have b:k*G.length≤s.length^2+k*U.length :=
    Array101.Hol.partition s G (name l) k fun e m=>
      incident_mem g (v.subset (gp.subset m)) (chosen l e)
  by_cases d: U=[]
  · rw [d,List.length_nil,Nat.mul_zero] at b
    rw [Nat.pow_two] at a b
    have r : 2*D*(Q*P.length)≤2*D*W.length := by
      rw [show 2*D*(Q*P.length)=k*P.length by unfold k;grind,Nat.mul_assoc 2 D]
      omega
    exact Nat.le_of_mul_le_mul_left r (by omega)
  obtain ⟨e,m⟩:=List.exists_mem_of_ne_nil _ d
  obtain ⟨o,c⟩:=mem.mp m
  let H:=part G fun f=>name l f=name l e
  have cut:H.Sublist G:=List.filter_sublist
  have lhs:s.length≤k*H.length:=c
  have fee : H.length*s.length ≤ k*total H (fun f=>frequency P (name q) (name q f)) := by
    rw [←total_flat,←total_const]
    exact total_mono H fun f r=>(mem.mp (cut.subset r)).2
  have a0:=slice_tally g u v (cut.trans gp) (i:=name l e)
    (fun _ h=>(mem.mp h).2) p
  have up := Nat.le_trans (Nat.mul_le_mul_right s.length lhs)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _))
      (Nat.mul_le_mul_left k (Nat.le_trans fee (Nat.mul_le_mul_left _ a0))))
  have n:s.length*s.length≤k*(k*count W (L (name l e))) := up
  rw [←Nat.mul_assoc] at n
  have top:2*(k*k)*count W (L (name l e))≤W.length:=t _
  rw [Nat.mul_assoc] at top
  have ww:=chair_count g
  have pos:=List.length_pos_of_mem (incident_mem g (v.subset (gp.subset o)) (chosen l e))
  have p2:=Nat.mul_pos pos pos
  omega
end
end Aperture101.Meridian
