import MeadowGrid101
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


open Array101.Abel (box mem_box cleanBox cleanMap)

theorem tilt {w:I→E→K} {G:E→K} {s:List K} {l:List I} {t:List V}
    (hl:l.Nodup) (hx:l.length=xs.length)
    (hs:s.Nodup) (ht:t.Nodup) (eq:s.length=t.length)
    (a:∀y∈ys,Bound xs y b d)
    (u:Crop (ys++xs) n G) (p:∀i∈l,Crop (ys++xs) n (w i))
    (lift:∀q:I→K,(∀i∈l,q i∈s)→∃f:V→E,
      (∀v∈t,G (f v)≠0 ∧ ∀i∈l,w i (f v)=q i*G (f v)) ∧
      ∀v∈t,∀j∈t,v≠j→∃x∈ys++xs,x (f v)≠x (f j)):
    t.length ≤ b^ys.length*((xs.length*n+1)*(d+1)^ys.length+1)^xs.length:=by
  by_cases zero:t.length=0
  · omega
  obtain ⟨g,r,f,h⟩:=grids s hs l hl
  have values (q) (m:q∈g) (i) (k:i∈l) : q i∈s:=by simpa only [if_pos k] using h q m i
  let F:=fun q:I→K=>if m:q∈g then choose (lift q (values q m)) else fun _=>Classical.choice
      (show Nonempty E by
        obtain ⟨q,m⟩:=List.exists_mem_of_ne_nil _ (show g≠[] from List.ne_nil_of_length_pos
          (by rw [f,eq];exact Nat.pow_pos (by omega)))
        obtain ⟨v,_⟩:=List.exists_mem_of_ne_nil _ (show t≠[] from List.ne_nil_of_length_pos (by omega))
        exact ⟨choose (lift q (values q m)) v⟩)
  have fr (q) (m:q∈g) : (∀v∈t,G (F q v)≠0 ∧ ∀i∈l,w i (F q v)=q i*G (F q v)) ∧
      ∀v∈t,∀j∈t,v≠j→∃x∈ys++xs,x (F q v)≠x (F q j):=by
    simp only [F,dif_pos m];exact choose_spec (lift q (values q m))
  let W:=fun (z:(I→K)×V)=>F z.1 z.2
  let c:=l.length*s.length*n+t.length
  have test (z) (m:z∈box g t) : ∃k,Crop (ys++xs) c k ∧ k (W z)≠0 ∧
      ∀q∈box g t,k (W q)≠0→z=q:=by
    rcases z with ⟨q,v⟩
    obtain ⟨a,d₀⟩:=mem_box.mp m
    obtain ⟨d,b⟩:=(fr q a).1 v d₀
    obtain ⟨e,j,r,k⟩:=interpolate (s:=s) u p _ d q b
    obtain ⟨t₁,t₂,t₃,t₄⟩:=individual (fr q a).2 v d₀
    refine ⟨_,j.prod t₂,?_,?_⟩
    · simp only [W];grind
    rintro ⟨w,y⟩ g₀ z
    obtain ⟨w₀,y₀⟩:=mem_box.mp g₀
    have xy:w=q:=by
      funext i
      by_cases i₀:i∈l
      · exact k _ (by simp only [W] at z;exact show e (F w y)≠0 by grind) w
          (values w w₀) ((fr w w₀).1 y y₀).2 i i₀
      exact (show w i=0 by simpa only [if_neg i₀] using h w w₀ i).trans
        (show q i=0 by simpa only [if_neg i₀] using h q a i).symm
    subst w
    have vy:=t₄ y y₀ (by simp only [W] at z;grind)
    rw [vy]
  have nod:((box g t).map W).Nodup:=by
    apply cleanMap (cleanBox r ht)
    intro x m y k e
    obtain ⟨_,_,u,h⟩:=test x m
    exact h y k (e ▸ u)
  have v:=isolated _ nod (ys:=ys) (xs:=xs) (n:=c) (by
    intro x m
    obtain ⟨i,m',rfl⟩:=List.mem_map.mp m
    obtain ⟨u,w,h,k⟩:=test i m'
    refine ⟨_,w,h,?_⟩
    intro y p e
    obtain ⟨j,p',rfl⟩:=List.mem_map.mp p
    exact Classical.byContradiction fun n=>e (congrArg W (k _ p' n).symm)) a
  rw [List.length_map,Abel.box_length,f,eq,hx] at v
  have s₀:c=t.length*(xs.length*n+1):=by unfold c;rw [hx,eq];grind
  have le:c*(d+1)^ys.length+1≤t.length*((xs.length*n+1)*(d+1)^ys.length+1):=by
    rw [s₀,Nat.mul_add t.length (_ * ((d+1)^ys.length)) 1, ←Nat.mul_assoc t.length (xs.length*n+1),Nat.mul_one];omega
  have a₀:=Nat.le_trans v (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
  rw [Nat.mul_pow,← Nat.mul_assoc, Nat.mul_comm (b^_), Nat.mul_assoc] at a₀
  exact Nat.le_of_mul_le_mul_left a₀ (Nat.pow_pos (by omega))

end
end Array101.Meadow
#print axioms Array101.Meadow.tilt