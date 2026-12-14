import MeadowCompact101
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


theorem shift_dot (h:List I) (q:I→K) (i:I) (n:h.Nodup) (p:Tile I J K) (t:K):
    Spur.dot h q (bump i p t)=Spur.dot h q p.1+t*(if i∈h then q i else 0):=by
  induction h with
  | nil=>simp only [Spur.dot,List.not_mem_nil,if_false];grind
  | cons j r ih=>
    obtain ⟨m,b⟩:=List.nodup_cons.mp n
    rw [Spur.dot,ih b,Spur.dot];unfold bump
    by_cases u:i=j
    · subst j;simp only [if_neg m,if_pos List.mem_cons_self];grind
    simp only [if_neg (Ne.symm u),List.mem_cons,u,false_or];grind

theorem dot_crop (C:Plate I J K b d) (q:I→K) (l:List I):
    Crop C.all 1 (fun p=>Spur.dot l q p.1):=by
  induction l with
  | nil=>simp only [Spur.dot];exact .const _
  | cons i l ih=>
    rw [show (fun p:Tile I J K=>Spur.dot (i::l) q p.1)=
      (fun p=>xSlot i p*q i+Spur.dot l q p.1) by funext;rw [Spur.dot];unfold xSlot;grind]
    exact ((Crop.coord (C.xmem i)).scale _).plus ih


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {C:Plate I J K b d} {p:Tile I J K} {Z:Tile I J K→K} {X:Nat→Tile I J K}


variable {r₀:K} {l:List (Tile I J K→K)}

theorem dot_zero (h:List I) (a:Nat→I→K) 
    (b:∀i,Follows A (fun n=>a n i) 0) (p:Near A C p X):
    Follows A (fun n=>Spur.dot h (a n) (X n).1) 0:=by
  induction h with
  | nil=>simp only [Spur.dot];exact .fixed _ _
  | cons i l ih=>
    have x:=approaching ((b i).prod (p _ (C.xmem i))) ih
    rw [Semiring.zero_mul,Semiring.add_zero] at x
    exact x

theorem high (cp:Supremum K) (b:Formed C l) (u:Chamber C r₀ l p) (h:Crop C.all n Z)
    (z:0<Z p):
    ∃δ:K,0<δ ∧ ∀q:I→K,(∀i,Box δ (q i))→∃y,Chamber C r₀ l y ∧ 0<Z y ∧
      ∀x,Chamber C r₀ l x→Z x+Spur.dot C.xl q x.1≤Z y+Spur.dot C.xl q y.1:=by
  apply Classical.byContradiction
  intro no
  have bad (n:Nat):∃q:I→K,(∀i,Box (tiny K n) (q i)) ∧
      ∀y,Chamber C r₀ l y→0<Z y→¬(∀x,Chamber C r₀ l x→
        Z x+Spur.dot C.xl q x.1≤Z y+Spur.dot C.xl q y.1):=by
    apply Classical.byContradiction
    intro e
    exact no ⟨_,tiny_pos K n,fun q t=>Classical.byContradiction (fun g=>e
      ⟨q,t,fun y w c m=>g ⟨y,w,c,m⟩⟩)⟩
  obtain ⟨q,g⟩:=Classical.axiomOfChoice bad
  have j:=fun t=>peak free cp b u ((h.more (show n≤n+1 by omega)).plus
      ((dot_crop C (q t) C.xl).more (by omega)))
  obtain ⟨x,k⟩:=Classical.axiomOfChoice j
  have m (t:Nat):Z (x t)≤0:=by
    have e:¬0<Z (x t):=fun r=>(g t).2 _ (k t).1 r (k t).2
    grind
  obtain ⟨e,_,w⟩:=chamber_limit cp b (X:=x) (free.all fun t=>(k t).1)
  have t (i:I):Follows free (fun n=>q n i) 0:=by
    apply Bend.convergent
    apply Bend.tiny_close free cp
    intro n
    rw [show q n i-0=q n i by grind]
    exact (g n).1 i
  have p' : Near free C p (fun _=>p):=fun _ _=>Follows.fixed _ _
  have l₁:=approaching (Follows.fixed free (Z p)) (dot_zero C.xl q t p')
  have l₂:=approaching (h.limit w) (dot_zero C.xl q t w)
  have i:=compare_limit l₁ l₂ (free.all fun t=>(k t).2 p u)
  have o:=compare_limit (h.limit w) (Follows.fixed free 0) (free.all m)
  grind

end
end Array101.Meadow
#print axioms Array101.Meadow.high