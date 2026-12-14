import MeadowAim101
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


variable {r₀:K} {l:List (Tile I J K→K)}

theorem flat_peak (cp:Supremum K)
    (w:∀s:Nat→K,Follows A s 0→A.p (fun n=>s n≠0)→
      ∃u:Nat→K,Turn A s u α β ∧ A.p (fun n=>u n≤α)):β=0:=by
  by_cases p:0<β
  · obtain ⟨u,⟨v,x,j⟩,q⟩:=w _ (tiny_follows cp) (A.all fun n=>by have :=tiny_pos K n;grind)
    obtain ⟨i,b,c,d⟩:=Ultra.exists_at
      (A.both (compare_steps (Follows.fixed A 0) x p) (A.both j q))
    have :=OrderedRing.mul_pos (tiny_pos K i) b
    grind
  by_cases n:β<0
  · have t:=(Follows.fixed A (0:K)).sub (tiny_follows cp)
    rw [show (0:K)-0=0 by grind] at t
    obtain ⟨u,⟨v,x,j⟩,q⟩:=w _ t (A.all fun n=>by have :=tiny_pos K n;grind)
    obtain ⟨i,b,c,d⟩:=Ultra.exists_at
      (A.both (compare_steps x (Follows.fixed A 0) n) (A.both j q))
    have :=OrderedRing.mul_pos (tiny_pos K i) (show 0< -v i by grind)
    grind
  grind

theorem gradient (cp:Supremum K) (a:Crop C.all n Z) :
    ∃W:I→Tile I J K→K, (∀i,Crop C.all (n+toll b d C.yl.length) (W i)) ∧
      ∀q:I→K,∀p r l,Formed C l→Habitat C r l p→
      (∀x,Chamber C r l x→Z x+Spur.dot C.xl q x.1≤Z p+Spur.dot C.xl q p.1)→
      ∀i,W i p=q i*C.mass p:=by
  obtain ⟨H,h⟩:=Classical.axiomOfChoice (fun i=>ridge free cp i a)
  refine ⟨fun i p=>0-H i p,fun i=>(Crop.const 0).sub (h i).1,?_⟩
  intro q p r l f u w i
  have z:H i p+C.mass p*q i=0:=by
    refine flat_peak (A:=free) (α:=Z p+Spur.dot C.xl q p.1) cp ?_
    intro s l₀ h₀
    obtain ⟨X,v,e,o,t⟩:=(h i).2 p u.2.1 s l₀ h₀
    have t₀:Turn free s (fun n=>Spur.dot C.xl q (X n).1) (Spur.dot C.xl q p.1)
        (C.mass p*q i):=by
      simp only [o,shift_dot _ q _ C.xn,if_pos (C.xe i),Semiring.mul_assoc]
      exact Turn.shift _ s (Follows.fixed _ _)
    exact ⟨_,t.add t₀,free.more (u.fresh f v e) fun n m=>w (X n) m⟩
  grind

theorem small_tilts (cp:Supremum K) (n:Nat) (p:0<α):
    ∃s:List K,s.Nodup ∧ s.length=n ∧ ∀u∈s,0<u ∧ u<α:=by
  induction n generalizing α with
  | zero=>exact ⟨[],by simp,by simp,by simp⟩
  | succ n ih=>
    obtain ⟨j,l⟩:=Ultra.exists_at (compare_steps (tiny_follows cp) (Follows.fixed free α) p)
    let x:=tiny K j
    have q:0<x:=tiny_pos K j
    obtain ⟨s,u,v,h⟩:=ih q
    exact ⟨x::s,List.nodup_cons.mpr ⟨fun e=>Std.lt_irrefl (h _ e).2,u⟩,
      by simp [v],by
        intro a m
        rcases List.mem_cons.mp m with rfl|g
        · exact ⟨q,l⟩
        have :=h _ g;grind⟩

theorem each_near (l:List V) (f:V→(I→K)→Prop)
    (h:∀v∈l,∃δ,0<δ ∧ ∀g:I→K,(∀i,Box δ (g i))→f v g):
    ∃δ,0<δ ∧ ∀g:I→K,(∀i,Box δ (g i))→∀v∈l,f v g:=by
  induction l with
  | nil=>exact ⟨1,OrderedRing.zero_lt_one,by simp⟩
  | cons v l ih=>
    obtain ⟨d,p,q⟩:=h v (by simp)
    obtain ⟨e,r,u⟩:=ih (fun i t=>h i (by simp [t]))
    obtain ⟨a,b,c,y⟩:=Aperture101.small p r
    refine ⟨a,b,fun g z=>List.forall_mem_cons.mpr ⟨q _ ?_,u _ ?_⟩⟩
    · exact fun i=>(z i).widen (by grind)
    exact fun i=>(z i).widen (by grind)

end
end Array101.Meadow
#print axioms Array101.Meadow.gradient