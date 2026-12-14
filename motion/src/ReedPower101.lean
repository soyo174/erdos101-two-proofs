import ReedTall101
namespace Array101.Reed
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


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Meridian (role_distinct)
open CapVal101 (attends)
open Hol (count_total total_plus yes total_mono)
open Wave (singlemem link)

theorem focus (q:Raw s T x y w R) (v:Height s T x y w)
    (c:compatible T x U V₀ w S) (g:Strong s T d) (ns:2≤s.length)
    (few:4*d*count s (fun i=>¬(Box ε (U i)∧Box ε (V₀ i)))<s.length)
    (p:V) (sp:p∈s) :
    s.length≤4*d*count s (fun i=>rad (cross x y p (U p) (V₀ p) i)≤drop R*ε):=by
  let E:=Hol.select T (link (·=p))
  have a:=g (·=p)
  have j:=Abel.cntSplit s (·=p)
  rw [singlemem q.gr.nv sp,Nat.one_mul] at a
  rw [singlemem q.gr.nv sp] at j
  have b:s.length≤2*d*E.length:=by
    rw [Nat.mul_assoc];unfold E;change _≤2*(d*count _ _);omega
  let bad:=fun i=>¬(Box ε (U i)∧Box ε (V₀ i))
  let P:=fun i=>rad (cross x y p (U p) (V₀ p) i)≤drop R*ε
  let H:=Hol.select s (fun i=>bad i ∨ P i)
  have pair (e:Quad V) : ∃r:V,e∈E→r∈H ∧ attends e r ∧ r≠p:=by
    by_cases u:e∈E
    · obtain ⟨he,i,_,eq,_⟩:=select_in u
      have nb (k:Role) (n:k≠i):name k e≠p:=eq ▸ role_distinct (q.gr.g.properE _ he) n
      by_cases B:∃k:Role,k≠i ∧ bad (name k e)
      · obtain ⟨k,n,ak⟩:=B
        exact ⟨_,fun _=>⟨selected.mpr ⟨Meadow.seen q he k,.inl ak⟩,Meridian.chosen k e,nb k n⟩⟩
      obtain ⟨k,_,_,n,_⟩:=Wave.other i
      have ck:=crossNear (ε:=ε) q v c he i eq.symm
        (fun k n=>Classical.byContradiction fun h=>B ⟨k,n,h⟩) k
      exact ⟨_,fun _=>⟨selected.mpr ⟨Meadow.seen q he k,.inr ck⟩,Meridian.chosen k e,nb k n⟩⟩
    exact ⟨p,fun h=>False.elim (u h)⟩
  have info (e:Quad V) (he:e∈E): attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in he;rw [←eq];exact Meridian.chosen i e
  let f:=fun e=>(pair e).choose
  have y (e:Quad V) (he:e∈E):= (pair e).choose_spec he
  have n:E.length≤H.length:=by
    refine Abel.charge (m:=H) (f:=f) (q.gr.nd.sublist List.filter_sublist)
      (fun _ h=>(y _ h).1) ?_
    intro e he i hi eq
    have z₁:attends e (f i):=eq ▸ (show attends e (f e) from (y _ he).2.1)
    exact Variation.two_labels q.gr q.sh q.gp (select_in he).1 (select_in hi).1 z₁
      (y _ hi).2.1 (info _ he) (info _ hi) (y _ hi).2.2
  have l:H.length≤count s bad + count s P:=by
    change count s (fun i=>bad i ∨ P i)≤_
    rw [count_total,count_total,count_total,←total_plus]
    apply total_mono;intro i _;unfold yes;grind
  have r:=Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_trans n l))
  change 4*d*count s bad<s.length at few
  change s.length≤4*d*count s P
  rw [Nat.mul_add] at r
  simp only [Nat.mul_assoc] at few r ⊢
  omega

theorem steadied {A:K} (q:Raw s T x y w R) (v:Height s T x y w)
    (c:compatible T x U V₀ w S) (g:Strong s T d) (ns:2≤s.length)
    (a:Normed s T x (4*d) A) (al:1≤A)
    (few:4*d*count s (fun i=>¬(Box ε (U i)∧Box ε (V₀ i)))<s.length):
    ∀p∈s,rad (U p)≤gain R*(A*(drop R*ε)) ∧ rad (V₀ p)≤gain R*(A*(drop R*ε)):=by
  intro p m
  apply tall (p:=p) q v
  exact a.control (crossLift q p _ _) _ (focus q v c g ns few p m) (by grind) (fun _ _ z=>z)

end
end Array101.Reed
#print axioms Array101.Reed.steadied