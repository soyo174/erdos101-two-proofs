import MeadowScript101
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


abbrev Knife (K:Type):=Nat×ChartCoef K
def blade (l:List (V→K)) (a:Knife K) (v:V):K:=script a.1 a.2 (read l v)
def budget (l:List (Knife K)) :Nat:=Hol.total l (·.1)
def Legal (r d:Nat) (L:List (Knife K)):Prop:=
  ∀a∈L,a.1≤r ∧ ∃j∈ilist a.1 d,a.2 j≠0

theorem fence_of {x:List (E→K)}
    (p:x⊆xs) (u:List (Knife K)):Fence xs (x.length*budget u) (u.map (blade x)):=by
  induction u with
  | nil=>simp [budget,Hol.total];exact .zero
  | cons a u ih=>
    rw [show budget (a::u)=a.1+budget u from rfl,Nat.mul_add]
    exact .join (Crop.write _ p _ _) ih


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

open Hol (select)
variable {s:List V} {l:List (V→K)} {L:List (Knife K)} {u:List (List V)}

def Fits (s:List V) (l:List (V→K)) (L:List (Knife K)) (p:List (List V)):Prop:=
  p.length≤2^L.length ∧ (∀b∈p,2^L.length*b.length≤s.length) ∧
    ∀v∈s,Opened (L.map (blade l)) v→∃b∈p,∀j∈s,Same (L.map (blade l)) v j→j∈b

def Prep (s:List V) (l:List (V→K)) (r k n:Nat):Prop:=
  ∃L:List (Knife K),L.length=k ∧ budget L≤n ∧ Legal r l.length L ∧ ∃u,Fits s l L u

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Prep.change {p q:Nat} (h:Prep s l r k n) (a:r≤p) (b:n≤q): Prep s l p k q:=by
  obtain ⟨L,u,v,c,d⟩:=h
  exact ⟨_,u,Nat.le_trans v b,fun i m=>⟨Nat.le_trans (c i m).1 a,(c _ m).2⟩,d⟩

theorem Prep.next (h:Prep s l r k n) (ham:Borsuk.Ham V K) (z:2^k<r^l.length):
    Prep s l r (k+1) (r+n):=by
  obtain ⟨L,rfl,v,c,u,f,g,t⟩:=h
  obtain ⟨a,w,p⟩:=bisect ham u l r (Nat.lt_of_le_of_lt f z)
  let B:Knife K:=(r,a)
  let F:=blade l B
  let hi:=fun s=>select s (fun i=>0<F i)
  let lo:=fun s=>select s (fun i=>F i<0)
  refine ⟨B::L,rfl,Nat.add_le_add_left v _,?_,u.map hi++u.map lo,?_,?_,?_⟩
  · intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Nat.le_refl _,w⟩
    exact c _ m
  · rw [List.length_cons,Nat.pow_succ,List.length_append,List.length_map,List.length_map];omega
  · intro b m
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    rcases List.mem_append.mp m with e|e
    · obtain ⟨j,o,rfl⟩:=List.mem_map.mp e
      exact Nat.le_trans (Nat.mul_le_mul_left _ (p j o).1) (g j o)
    obtain ⟨j,o,rfl⟩:=List.mem_map.mp e
    exact Nat.le_trans (Nat.mul_le_mul_left _ (p j o).2) (g j o)
  intro i m y
  obtain ⟨b,b₀,g⟩:=t i m (fun _ q=>y _ (List.mem_cons_of_mem _ q))
  have n₀:F i≠0:=y _ List.mem_cons_self
  by_cases a:0<F i
  · refine ⟨hi b,List.mem_append_left _ (List.mem_map.mpr ⟨_,b₀,rfl⟩),?_⟩
    intro j m k
    have e:Bend.Sign (F i) (F j):=meet (k _ List.mem_cons_self)
    exact Abel.selected.mpr ⟨g j m (fun _ r=>k _ (List.mem_cons_of_mem _ r)),by unfold Bend.Sign at e;grind⟩
  refine ⟨lo b,List.mem_append_right _ (List.mem_map.mpr ⟨_,b₀,rfl⟩),?_⟩
  intro j m k
  have e:Bend.Sign (F i) (F j):=meet (k _ List.mem_cons_self)
  exact Abel.selected.mpr ⟨g j m (fun _ r=>k _ (List.mem_cons_of_mem _ r)),by unfold Bend.Sign at e;grind⟩

theorem layer (ham:Borsuk.Ham V K) (h:Prep s l (2^(k+1)) (k*l.length) n)
    (p:j≤l.length):Prep s l (2^(k+1)) (k*l.length+j) (j*2^(k+1)+n):=by
  induction j with
  | zero=>simpa using h
  | succ j ih=>
    rw [Nat.succ_mul,Nat.add_comm (j*_),Nat.add_assoc]
    apply (ih (by omega)).next ham
    rw [←Nat.pow_mul,Nat.succ_mul]
    exact Nat.pow_lt_pow_of_lt (by omega) (by omega)

theorem slicing (ham:Borsuk.Ham V K) (s:List V) (l:List (V→K)) (k:Nat):
    Prep s l (2^k) (k*l.length) (2*l.length*2^k):=by
  induction k with
  | zero=>
    rw [Nat.zero_mul]
    refine ⟨[],rfl,Nat.zero_le _,by unfold Legal;simp,[s],by simp,by simp,?_⟩
    exact fun _ _ _=>⟨_,List.mem_cons_self,fun _ m _=>m⟩
  | succ k ih=>
    have t:=layer ham (ih.change (p:=2^(k+1)) (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.le_refl _)) (Nat.le_refl l.length)
    rw [Nat.succ_mul]
    exact t.change (Nat.le_refl _) (by rw [Nat.pow_succ];grind)


def Split (s:List V) (l:List (V→K)) (L:List (Knife K)) (r:Nat):Prop:=
  Legal r l.length L ∧ budget L≤2*l.length*r ∧ L.length≤l.length*r ∧
  ∀v∈s,Opened (L.map (blade l)) v→∃b:List V,r^l.length*b.length≤s.length ∧
      ∀j∈s,Same (L.map (blade l)) v j→j∈b

theorem divide (ham:Borsuk.Ham V K) (s:List V) (l:List (V→K)) (k:Nat):
    ∃L:List (Knife K),Split s l L (2^k):=by
  obtain ⟨L,o,p,w,_,_,g,t⟩:=slicing ham s l k
  refine ⟨L,w,p,?_,?_⟩
  · rw [o,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_two_pow_self))
  intro i h y
  obtain ⟨b,u,v⟩:=t i h y
  exact ⟨b,by rw [← Nat.pow_mul,← o];exact g _ u,v⟩

end
end Array101.Meadow
#print axioms Array101.Meadow.divide