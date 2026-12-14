import MeadowFence101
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


def margin (C:Plate I J K b d) (r:K):List (Tile I J K→K):=
  C.yl.map C.lead ++ C.yl.map C.den ++ C.all.map (fun f p=>(r-f p)*(r+f p))

def fee (b d m k:Nat):Nat:=(k*d+k*(d+b+1))+(k+m)*2

theorem price (C:Plate I J K b d) (r:K):
    Fence C.all (fee b d C.xl.length C.yl.length) (margin C r):=by
  have s:Fence C.all (C.all.length*2) (C.all.map (fun f p=>(r-f p)*(r+f p))):=
    Fence.uniform fun f m=>((Crop.const r).sub (Crop.coord m)).prod ((Crop.const r).plus (Crop.coord m))
  have u:C.all.length=C.yl.length+C.xl.length:=by simp [Plate.all,chain]
  rw [u] at s
  exact ((Fence.uniform (s:=C.yl) (f:=C.lead) fun j _=>C.seed_crop j (C.depth j)).mount
    (Fence.uniform (s:=C.yl) fun j _=>C.den_crop j)).mount s


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {C:Plate I J K b d} {p:Tile I J K} {Z:Tile I J K→K} {X:Nat→Tile I J K}


variable {l:List (Tile I J K→K)} {r₀:K} {q₀:Tile I J K}
theorem secured (p:C.Right q₀) (s:∀x∈C.all,Interior (-r₀) r₀ (x q₀)):
    Opened (margin C r₀) q₀:=by
  intro x h
  rcases List.mem_append.mp h with u|u
  · rcases List.mem_append.mp u with m|m
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp m;exact (p j).2.1
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp m;exact (p j).2.2
  obtain ⟨f,e,rfl⟩:=List.mem_map.mp u
  have :=s f e
  unfold Interior at this
  have a:r₀-f q₀≠0:=by grind
  have b:r₀+f q₀≠0:=by grind
  grind

theorem within (u:Chamber C r₀ (sector l q₀) p) (v:Opened l q₀)
    (s:Opened (margin C r₀++l) p):Habitat C r₀ (sector l q₀) p:=by
  refine ⟨?_,?_,?_⟩
  · intro x m
    have g:=u.1 _ m
    have k:(r₀-x p)*(r₀+x p)≠0:=
      s _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)))
    unfold Interval at g;unfold Interior
    have e:r₀-x p≠0:=by grind
    have e':r₀+x p≠0:=by grind
    grind
  · intro j
    exact ⟨u.2.1 j,s _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_,C.ye j,rfl⟩)))),
      s _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_,C.ye j,rfl⟩))))⟩
  intro z m
  have e:=u.2.2 _ m
  obtain ⟨f,j,rfl⟩:=List.mem_map.mp m
  have w:=v f j
  have k:=s f (List.mem_append_right _ j)
  have a:f p*f q₀≠0:=by grind
  grind

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inward (w:Habitat C r₀ (sector l q₀) p):Same l p q₀:=
  fun f j=>w.2.2 _ (List.mem_map.mpr ⟨f,j,rfl⟩)

theorem plenty (t:List K):∃r:K,0<r ∧ ∀x∈t,Interior (-r) r x:=by
  induction t with
  | nil=>exact ⟨1,OrderedRing.zero_lt_one,by simp⟩
  | cons x t ih=>
    obtain ⟨r,p,h⟩:=ih
    by_cases z:0<x
    · refine ⟨r+x,by grind,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|a
      · unfold Interior;grind
      have :=h _ a;unfold Interior at *;grind
    refine ⟨r-x,by grind,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|a
    · unfold Interior;grind
    have :=h _ a;unfold Interior at *;grind


def rate (b d m k n:Nat):Nat:=cost b d m k ((fee b d m k+n)+(fee b d m k+n))

theorem warren (cp:Supremum K)
    (t:List V) (x:V→Tile I J K) (ht:t.Nodup)
    (s:Fence C.all n l)
    (v:∀i∈t,C.Right (x i) ∧ Opened l (x i))
    (a:∀i∈t,∀j∈t,Same l (x i) (x j)→i=j):
    t.length≤rate b d C.xl.length C.yl.length n:=by
  obtain ⟨r,_,g⟩:=plenty (t.flatMap (fun i=>C.all.map (fun f=>f (x i))))
  have i₀:∀i∈t,∀z∈C.all,Interior (-r) r (z (x i)):=fun i e z m=>
    g _ (List.mem_flatMap.mpr ⟨i,e,List.mem_map.mpr ⟨z,m,rfl⟩⟩)
  obtain ⟨f,h,k⟩:=((price C r).mount s).combine
  refine cells cp (r₀:=r) t (fun i=>sector l (x i)) ht ?_ (h.prod h) ?_ ?_ ?_
  · intro i _ y q
    obtain ⟨F,j,rfl⟩:=List.mem_map.mp q
    obtain ⟨_,p,_⟩:=s.each _ j
    exact ⟨_,p.scale _⟩
  · intro i e
    obtain ⟨z,u⟩:=v i e
    have t:Habitat C r (sector l (x i)) (x i):=by
      refine ⟨i₀ i e,z,?_⟩
      intro a p
      obtain ⟨F,y,rfl⟩:=List.mem_map.mp p
      exact square_pos (u _ y)
    refine ⟨_,t.chamber,square_pos ((k _).mpr ?_)⟩
    intro F p
    rcases List.mem_append.mp p with m|m
    · exact secured z (i₀ _ e) _ m
    exact u _ m
  · intro i e y l z
    refine within l (v i e).2 ((k y).mp ?_)
    intro q;rw [q,Semiring.mul_zero] at z;exact Std.lt_irrefl z
  intro i m j w y e₁ e₂
  exact a _ m _ w ((inward e₁).switch.step (inward e₂).switch)

end
end Array101.Meadow
#print axioms Array101.Meadow.warren