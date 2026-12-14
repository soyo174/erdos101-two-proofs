import HarpBasis101
namespace Array101.Harp
open Array101.Wave
open Aperture101.Variation (tot tc tn Mesh mesh_of pencil Tangent)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {F G : List V} {L U : List (V→K)} {h₁ h₂ f g :V→K}
  {a₁ a₂ : (V→K)→K} {P:(V→K)→Prop}

def Linear (f:(Fin m→K)→K):=∀u v c,f (fun i=>u i+c*v i)=f u+c*f v

def unit (i:Fin m) : Fin m→K := fun j=>if j=i then 1 else 0

def dot (q:Fin m→K) (v:Fin m→K) := tot (List.finRange m) (fun i=>q i*v i)

def index (L:List (V→K)) (g:V→K) : Fin L.length→K :=
  fun i=>if L.get i=g then 1 else 0

def chart (L:List (V→K)) (p:V) : Fin L.length→K := fun i=>L.get i p
open Aperture101.Variation (plus distribute diagonal same nn)

section
variable {J:Type} [Field J] {n:Nat} {f:(Fin n→J)→J}

theorem dot_linear (q:Fin n→J):Linear (dot q):=by
  intro u v c
  unfold dot
  rw [←distribute,←Variation.plus]
  apply Variation.same;intro i _;grind

theorem Linear.zero (h:Linear f):f (fun _=>0)=0:=by
  have:=h (fun _=>0) (fun _=>0) 1
  simp only [Semiring.mul_zero,Semiring.add_zero] at this
  grind

theorem Linear.scale (h:Linear f) (u:Fin n→J) (b:J):
    f (fun i=>b*u i)=b*f u:=by
  simpa only [h.zero,show ∀x:J,0+x=x by intro x;grind] using h (fun _=>0) u b

theorem Linear.sum (h:Linear f) (l:List (Fin n)) (w:Fin n→Fin n→J):
    f (fun i=>tot l (fun j=>w j i))=tot l (fun j=>f (w j)):=by
  induction l with
  | nil=>simpa only [tn] using h.zero
  | cons i l ih=>
    have:=h (w i) (fun k=>tot l (fun j=>w j k)) 1
    simp only [Semiring.one_mul,ih] at this
    simpa only [tc] using this

theorem Linear.dot_units (h:Linear f) (v:Fin n→J):f v=dot (fun i=>f (unit i)) v:=by
  have e:v=(fun j=>tot (List.finRange n) (fun i=>v i*unit i j)):=by
    funext j
    have t:=Variation.diagonal (List.nodup_finRange n) v j
    rw [if_pos (List.mem_finRange j)] at t
    refine t.symm.trans (Variation.same ?_)
    intro i _
    unfold unit
    split <;> grind
  calc
    _=f (fun j=>tot (List.finRange n) (fun i=>v i*unit i j)):=congrArg f e
    _=_:=by
      rw [h.sum (List.finRange n) (fun i j=>v i*unit i j)]
      apply Variation.same
      intro i _
      rw [h.scale (unit i)]
      grind

theorem index_unit {L:List (V→J)} (h:L.Nodup) (i:Fin L.length) : index L (L.get i) = unit i:=by
  funext j
  have aux:L.get j=L.get i↔j=i:=by
    refine ⟨fun x=>Fin.ext ((List.getElem?_inj (j:=i.val) j.isLt h).mp ?_),by rintro rfl;rfl⟩
    rw [List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem i.isLt];exact congrArg some x
  simp only [index,unit,aux]

theorem echo_get (L:List (V→J)) (a:(V→J)→J) (p:V):
    echo L a p=dot (fun i=>a (L.get i)) (chart L p):=by
  have q:(List.finRange L.length).map L.get=L:=by
    apply List.ext_getElem (by simp)
    intro i h h₀
    simp only [List.getElem_map,List.getElem_finRange,List.get_eq_getElem];rfl
  have s:=congrArg (fun l=>tot l (fun g=>a g*g p)) q
  simpa only [tot,List.map_map,Function.comp_def,dot,echo,chart] using s.symm

theorem echo_index {L:List (V→J)} (h:L.Nodup) (f:(Fin L.length→J)→J) (u:Linear f) (p:V):
    echo L (fun g=>f (index L g)) p=f (chart L p):=by
  rw [echo_get,u.dot_units (chart L p)]
  simp only [index_unit h]

end

def toll (d:Nat) (R:K) (q:Fin m→K):=rent d R*tot (List.finRange m) (fun i=>rad (q i))+1

theorem toll_pos (d:Nat) (h:0≤R) (q:Fin m→K):0<toll d R q:=by
  have a:=nn (s:=List.finRange m) (f:=fun i=>rad (q i)) (fun _ _=>mag_nonneg _)
  have w:=OrderedRing.mul_le_mul_of_nonneg_right (rent_big h d) a
  have:=OrderedRing.mul_le_mul_of_nonneg_right h a
  unfold toll;grind

theorem dot_test {q v:Fin n→K} {D:K} (y:0≤D)
    (c:∀i,rad (v i)≤rent d R*D):
    rad (dot v q)≤toll d R q*D:=by
  have m:∀l:List (Fin n),rad (tot l (fun i=>v i*q i))≤
      rent d R*D*tot l (fun i=>rad (q i)):=by
    intro l
    induction l with
    | nil=>rw [tn,tn];unfold rad;grind
    | cons i l ih=>
      rw [tc,tc]
      have t:=rad_add (v i*q i) (tot l (fun j=>v j*q j))
      rw [mag_mul] at t
      have:=OrderedRing.mul_le_mul_of_nonneg_right (c i) (mag_nonneg (q i))
      grind
  have:=m (List.finRange n)
  unfold dot toll;grind

end
end Array101.Harp

#print axioms Array101.Harp.dot_test