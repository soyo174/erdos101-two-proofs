import MeadowTotal101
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


def knives (L:Role→List (Knife K)) (d:Nat) (l:List Role):List (Site d K→K):=
  l.flatMap (fun i=>(L i).map (blade (berth d i)))
def foci (d:Nat) (j:Fin d) (l:List K):List (Site d K→K):=l.map (fun u z=>dock .A j z-u)
def together (L:Role→List (Knife K)) (d:Nat) (j:Fin d) (x:List K):List (Site d K→K):=
  knives L d roles++foci d j x
def base (d:Nat) (K:Type):=chain (K:=K) (half d) (half d)


variable {s:List V} {B:Role→List (V→K)} {t₀:List (Quad V)} {L:Role→List (Knife K)} {D:Nat}

open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LT K]
  {A:Ultra} {U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {j₀:Fin d} {l₀:List K} {e f':Quad V} {x:V→K}
omit [LT K] in
theorem focused (d:Nat) (j:Fin d) (l:List K):
    Fence (base d K) l.length (foci d j l):=by
  rw [←Nat.mul_one l.length]
  exact Fence.uniform (f:=fun u z=>dock .A j z-u) fun u _=>
    (Crop.coord (inside .A (List.mem_map.mpr ⟨_,List.mem_finRange j,rfl⟩))).sub (Crop.const _)

theorem cut_fee (h:∀i,(B i).length=d) (v:∀i,Split s (B i) (L i) r) (u:List Role):
    Fence (base d K) (u.length*(d*(2*d*r))) (knives L d u):=by
  induction u with
  | nil=>simp [knives];exact .zero
  | cons i l ih=>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have t:=(v i).2.1
    rw [h i] at t
    have q:=fence_of (inside (K:=K) (d:=d) i) (L i)
    rw [berth_length] at q
    exact (q.more (Nat.mul_le_mul_left _ t)).mount ih

theorem all_fee (h:∀i,(B i).length=d) (v:∀i,Split s (B i) (L i) r)
    (n:l₀.length≤r):
    Fence (base d K) ((8*d*d+1)*r) (together L d j₀ l₀):=by
  have g:=(cut_fee h v roles).mount (focused _ j₀ l₀)
  apply g.more
  rw [show roles.length=4 from rfl,Nat.add_mul,Nat.one_mul,
    show 4*(d*(2*d*r))=8*d*d*r by grind];omega

omit [LT K] in
theorem opened (h:slots (B .A) j₀.val=x) (p:∀u∈l₀,u≠x (name .A e))
    (a:clean B L d e):Opened (together L d j₀ l₀) (mark d B e):=by
  intro z m
  rcases List.mem_append.mp m with v|q
  · obtain ⟨i,_,k⟩:=List.mem_flatMap.mp v
    exact a _ z k
  obtain ⟨u,m₀,rfl⟩:=List.mem_map.mp q
  change dock .A j₀ (mark d B e)-u≠0
  rw [sight_eq,h]
  have :=p _ m₀;grind

theorem narrowed (h:slots (B .A) j₀.val=x)
    (p:Same (together L d j₀ l₀) (mark d B e) (mark d B f')):
    ∀u∈l₀,0<(x (name .A e)-u)*(x (name .A f')-u):=by
  intro u m
  have q:=p (fun z=>dock .A j₀ z-u)
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  simpa only [sight_eq,h] using q

omit [LT K] in
theorem highlight (t:∀i,(B i).length=d) (a:clean B L d e) (i:Role):
    Opened ((L i).map (blade (B i))) (name i e):=by
  intro f w
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp w
  have q:=a _ _ (List.mem_map.mpr ⟨k,m,rfl⟩)
  simpa only [blade,read_back t] using q

theorem same_role (t:∀i,(B i).length=d)
    (p:Same (together L d j₀ l₀) (mark d B e) (mark d B f')) (i:Role):
    Same ((L i).map (blade (B i))) (name i e) (name i f'):=by
  intro f w
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp w
  have q:=p (blade (berth d i) k) (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i,covers i,List.mem_map.mpr ⟨k,m,rfl⟩⟩))
  simpa only [blade,read_back t] using q

end
end Array101.Meadow
#print axioms Array101.Meadow.same_role