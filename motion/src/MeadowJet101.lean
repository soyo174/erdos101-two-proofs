import MeadowPlate101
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


theorem at_once (A:Ultra) (l:List I) (f:I→Nat→Prop) (h:∀i∈l,A.p (f i)):
    A.p (fun n=>∀i∈l,f i n):=by
  induction l with
  | nil=>exact A.all fun n=>by simp
  | cons i l ih=>
    apply A.more (A.both (h i (by simp)) (ih (fun j a=>h j (by simp [a]))))
    intro n p
    exact List.forall_mem_cons.mpr p

theorem Turn.rescale (h:Turn A (fun i=>s i*c) U a α):Turn A s U a (α*c):=by
  obtain ⟨v,w,k⟩:=h
  exact ⟨_,w.prod (Follows.fixed A _),A.more k fun n z=>by grind⟩

def bump (i:I) (p:Tile I J K) (t:K) (j:I):K:=p.1 j+t*(if j=i then 1 else 0)

def Straight (i:I) (p:Tile I J K) (s:Nat→K) (X:Nat→Tile I J K):Prop:=
  ∀n,(X n).1=bump i p (s n)

theorem prime (A:Ultra) (C:Plate I J K b d) (j:J) (i:I) :
    ∃H:Nat→Tile I J K→K,∀u:Nat,Crop C.all d (H u) ∧
        Speed A (Straight i) (fun p=>C.term j u p.1) (H u):=by
  refine Classical.axiomOfChoice (r:=fun m g=>Crop C.all d g ∧
    Speed A (Straight i) (fun p=>C.term j m p.1) g) ?_
  intro m
  have q:∀x∈C.xl.map (xSlot (J:=J) (K:=K)),∃g,Crop C.all 0 g ∧ Speed A (Straight i) x g:=by
    intro x p
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp p
    refine ⟨_,.const (if a=i then 1 else 0),?_⟩
    intro z s u _ t
    unfold Straight at t
    simp only [xSlot,t]
    exact Turn.shift (z.1 a) s (Follows.fixed A (if a=i then 1 else 0))
  exact (C.crop j m).drive q (by simp [Plate.all,chain])

theorem branch (cp:Supremum K) (A:Ultra) (C:Plate I J K b d) (j:J) (i:I) :
    ∃H,Crop C.all (d+b+1) H ∧ ∀p,C.Right p→∀s:Nat→K,Follows A s 0→A.p (fun n=>s n≠0)→
      ∃v:Nat→K, Turn A s v (p.2 j) (0-H p*(C.den j p)⁻¹) ∧
        A.p (fun n=>stripe (C.depth j+1) (fun m=>C.term j m (bump i p (s n))) (v n)=0):=by
  obtain ⟨H,w⟩:=prime A C j i
  refine ⟨_,(Crop.strand (C:=H) (C.depth j+1) (fun m _=>(w m).1)
      (C.ymem j)).more (by have:=C.cap j;omega),?_⟩
  intro p r s l h
  obtain ⟨z,_,b⟩:=r j
  let G:=fun n=>stripe (C.depth j+1) (fun m=>C.term j m (bump i p (s n)))
  apply implicit_step cp G s (p.2 j) h b (α:=stripe (C.depth j+1) (fun i=>H i p) (p.2 j))
  · have :=Field.mul_inv_cancel b;unfold ySlot;grind
  · intro n y u m
    exact stripe_limit (F:=fun _ m=>C.term j m (bump i p (s n))) (fun _ _=>Follows.fixed _ _) m
  intro v c u
  have a (t:Nat):Turn A s (fun n=>C.term j t (bump i p (s n))) (C.term j t p.1) (H t p):=
    (w t).2 p s (fun n=>(bump i p (s n),p.2)) l (fun _=>rfl)
  have q:=Turn.strand (k:=C.depth j+1) (B:=fun n t=>C.term j t (bump i p (s n)))
    (c:=fun t=>C.term j t p.1) (d:=fun t=>H t p) l (Turn.shift (p.2 j) s u) (fun t _=>a t)
  unfold Plate.eqn at z
  rw [z] at q
  exact q

end
end Array101.Meadow
#print axioms Array101.Meadow.branch