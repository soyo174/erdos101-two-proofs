import MeadowStill101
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


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {C:Plate I J K b d} {p:Tile I J K} {Z:Tile I J K→K} {X:Nat→Tile I J K}


def cost (b d m k n:Nat):Nat:=b^k*((m*(n+toll b d k)+1)*(d+1)^k+1)^m

theorem cells (cp:Supremum K) {r₀:K}
    (t:List V) (l:V→List (Tile I J K→K)) (ht:t.Nodup)
    (m:∀v∈t,Formed C (l v))
    (a:Crop C.all n Z)
    (v:∀v∈t,∃p,Chamber C r₀ (l v) p ∧ 0<Z p)
    (bump:∀v∈t,∀p,Chamber C r₀ (l v) p→0<Z p→Habitat C r₀ (l v) p)
    (apart:∀v∈t,∀j∈t,∀p,Habitat C r₀ (l v) p→Habitat C r₀ (l j) p→v=j):
    t.length≤cost b d C.xl.length C.yl.length n:=by
  by_cases e:t=[]
  · simp [e]
  let E:={p//C.Right p}
  let F:E→Tile I J K:=Subtype.val
  let win:=fun i q y=>Chamber C r₀ (l i) y ∧ 0<Z y ∧
    ∀x,Chamber C r₀ (l i) x→Z x+Spur.dot C.xl q x.1≤Z y+Spur.dot C.xl q y.1
  obtain ⟨δ,h,r⟩:=each_near t (fun i q=>∃y,win i q y) (by
    intro i w
    obtain ⟨p,c,u⟩:=v i w
    exact high cp (m i w) c a u)
  obtain ⟨s,p,eq,c⟩:=small_tilts cp t.length h
  obtain ⟨W,q,w⟩:=gradient cp a
  let degree:=n+toll b d C.yl.length
  have d₀:Crop (C.all.map (fun g z=>g (F z))) degree (fun z=>C.mass (F z)):=
    (C.mass_crop.pull F).more (by unfold degree;omega)
  have d₁ (i:I):Crop (C.all.map (fun g z=>g (F z))) degree (fun z=>W i (F z)):=
    (q i).pull F
  simp only [Plate.all,chain,List.map_append] at d₀ d₁
  have z:=tilt (s:=s) (w:=fun i z=>W i (F z)) C.xn (by rw [List.length_map,List.length_map])
    p ht eq (C.restricted F fun z=>z.2) d₀ (fun i _=>d₁ i)
  simp only [List.length_map] at z
  apply z
  intro u z
  have i:=r u (fun i=>by
    have :=c _ (z i (C.xe i))
    unfold Box;grind)
  obtain ⟨v₀,p₀⟩:=List.exists_mem_of_ne_nil _ e
  obtain ⟨x₀,f₀,c₀,_⟩:=i v₀ p₀
  let X₀:E:=⟨x₀,(bump _ p₀ x₀ f₀ c₀).2.1⟩
  have choose (j:V):∃y:E,j∈t→win j u (F y):=by
    by_cases z:j∈t
    · obtain ⟨x,k⟩:=i j z
      exact ⟨⟨x,(bump j z x k.1 k.2.1).2.1⟩,fun _=>k⟩
    exact ⟨X₀,by grind⟩
  obtain ⟨f,g⟩:=Classical.axiomOfChoice choose
  have b₀ (j) (e:j∈t):Habitat C r₀ (l j) (F (f j)):=
    bump _ e _ (g j e).1 (g j e).2.1
  refine ⟨f,fun i e=>⟨C.mass_pos _ (f i).2,fun k _=>w u _ _ _ (m i e) (b₀ i e) (g i e).2.2 k⟩,?_⟩
  intro i z j a e
  have ne:F (f i)≠F (f j):=by
    intro o
    have t:=b₀ i z
    rw [o] at t
    exact e (apart i z j a _ t (b₀ j a))
  obtain ⟨x,n,w⟩:=C.separate ne
  refine ⟨fun i=>x (F i),?_,w⟩
  have e:(fun i=>x (F i))∈C.all.map (fun g i=>g (F i)):=List.mem_map.mpr ⟨_,n,rfl⟩
  simpa only [Plate.all,chain,List.map_append] using e

end
end Array101.Meadow
#print axioms Array101.Meadow.cells