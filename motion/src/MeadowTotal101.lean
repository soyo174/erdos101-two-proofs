import MeadowBars101
namespace Array101.Meadow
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


open Hol (total select)
variable {s:List V} {l:List I} {P:V→Prop} {H:I→V→Prop}

theorem charge (h:∀v∈s,P v→∃i∈l,H i v):
    count s P≤total l (fun i=>count s (H i)):=by
  rw [Abel.flip,Hol.count_total]
  apply Hol.total_mono
  intro v m
  unfold Hol.yes
  split
  · next p=>
    obtain ⟨i,u,y⟩:=h _ m p
    exact List.length_pos_of_mem (Abel.selected.mpr ⟨u,y⟩)
  exact Nat.zero_le _

theorem priced (h:∀v∈s,P v→∃i∈l,H i v) (b:∀i∈l,n*count s (H i)≤m):
    n*count s P≤l.length*m:=by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (charge h))
  rw [←Hol.total_const];exact Hol.total_le _ _ _ b

theorem common (u:0<s.length) (h:∀v∈s,∃i∈l,H i v) (size:l.length≤k):
    ∃i∈l,s.length≤k*count s (H i):=by
  apply Classical.byContradiction
  intro no
  have q:∀i∈l,k*count s (H i)≤s.length-1:=fun i m=>
    Nat.le_sub_one_of_lt (Nat.lt_of_not_ge (fun x=>no ⟨i,m,x⟩))
  have v:=priced (P:=fun _=>True) (fun i e _=>h i e) q
  rw [show count s (fun _=>True)=s.length by simp [count]] at v
  obtain ⟨a,e⟩:=List.exists_mem_of_ne_nil _ (show s≠[] from List.ne_nil_of_length_pos u)
  obtain ⟨z,w,_⟩:=h a e
  have kp:=Nat.lt_of_lt_of_le (List.length_pos_of_mem w) size
  have j:=Nat.le_trans v (Nat.mul_le_mul_right _ size)
  exact Nat.not_le_of_lt (Nat.sub_lt u (by decide:0<1)) (Nat.le_of_mul_le_mul_left j kp)

variable {B:Role→List (V→K)} {t₀:List (Quad V)}
theorem charged (h:∀i,(B i).length=d) (u:rare B t₀ n d q r)
    (i:Role) {f:Knife K} (t:f.1≤r) (m:∃j∈ilist f.1 d,f.2 j≠0):
    q*count t₀ (fun e=>blade (berth d i) f (mark d B e)=0)≤n^2:=by
  let g:ChartCoef K:=fun j=>if j∈ilist f.1 d then f.2 j else 0
  obtain ⟨j,w,z⟩:=m
  apply Nat.le_trans _ (u i g ⟨j,i_bump w t,by simp [g,w,z]⟩)
  apply Nat.mul_le_mul_left
  apply Hol.count_mono
  intro e _ l
  unfold blade at l
  rw [read_back h] at l
  rw [script_pad (f:=f.2) t]
  · exact l
  · simp [read,h,g];grind
  · simp [read,h,g];grind


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {L:Role→List (Knife K)}
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem edge_fee (h:∀i,(B i).length=d) (u:rare B t₀ n d q r)
    (v:∀i,Split s (B i) (L i) r) (i:Role):
    q*count t₀ (fun e=>¬Opened ((L i).map (blade (berth d i))) (mark d B e))≤d*r*n^2:=by
  apply Nat.le_trans _ (Nat.mul_le_mul_right (n^2) (show (L i).length≤d*r by rw [←h i];exact (v i).2.2.1))
  apply priced (H:=fun f e=>blade (berth d i) f (mark d B e)=0)
  · intro e _ k
    apply Classical.byContradiction
    intro no
    apply k
    intro f m
    obtain ⟨a,j,rfl⟩:=List.mem_map.mp m
    exact fun w=>no ⟨a,j,w⟩
  intro f m
  obtain ⟨b,e⟩:=(v i).1 _ m
  rw [h] at e
  exact charged h u i b e


def roles:List Role:=[.A,.B,.C,.D]
theorem covers (i:Role):i∈roles:=by cases i <;>simp [roles]

def clean (B:Role→List (V→K)) (L:Role→List (Knife K)) (d:Nat) (e:Quad V):Prop:=
  ∀i,Opened ((L i).map (blade (berth d i))) (mark d B e)

def margin_cost (d r D:Nat):=2*(4*(d*r)+1)*D

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem excess {D:Nat} (h:n≤D*k) (g:m+b=k)
    (p:margin_cost d r D*b≤4*(d*r*n)): n≤2*D*m:=by
  have v:2*(D*b)≤n:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<4*(d*r)+1 by omega)
    rw [show (4*(d*r)+1)*(2*(D*b))=margin_cost d r D*b by unfold margin_cost;grind]
    apply Nat.le_trans p
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4];omega
  rw [←g,Nat.mul_add] at h
  rw [Nat.mul_assoc]
  omega

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem clean_dense {D:Nat}
    (h:∀i,(B i).length=d) (u:rare B t₀ s.length d (margin_cost d r D) r)
    (v:∀i,Split s (B i) (L i) r) (n:s.length^2≤D*t₀.length):
    s.length^2≤2*D*(select t₀ (clean B L d)).length:=by
  apply excess (d:=d) (r:=r) n (Abel.cntSplit _ _)
  apply priced (l:=roles) (H:=fun i e=>¬Opened ((L i).map (blade (berth d i))) (mark d B e))
  · intro e _ k
    apply Classical.byContradiction
    intro no
    exact k (fun i=>Classical.byContradiction fun m=>no ⟨i,covers i,m⟩)
  exact fun i _=>edge_fee h u v i

end
end Array101.Meadow
#print axioms Array101.Meadow.clean_dense