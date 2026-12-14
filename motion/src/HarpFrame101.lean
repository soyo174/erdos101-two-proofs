import HarpKeys101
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

structure Frame (s:List V) (t:List (Quad V)) (x:V→K) {m:Nat}
    (X:V→Fin (m+1)→K) (d:Nat) (R:K) : Prop where
  first:∀p,X p 0=x p
  lives:∀i,Scalar t x (fun p=>X p i)
  scale:∀i,i≠0→∀p∈s,rad (X p i)≤1
  spans:∀z,Scalar t x z→∃(b:K)(f:(Fin (m+1)→K)→K),Linear f ∧ ∀p∈s,z p=b+f (X p)
  test:∀q f,Linear f→∀b E:K,0≤E→(∀p∈s,rad (b+f (X p))≤E)→rad (f q)≤toll d R q*E
  intercept:∀f,Linear f→∀b E:K,0≤E→(∀p∈s,rad (b+f (X p))≤E)→rad b≤rent d R*E

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Basis.coef (h:Basis s t x L d R) {f:(Fin (x::L).length→K)→K} (lin:Linear f)
    {b E:K} (ep:0≤E) (on:∀p∈s,rad (b+f (chart (x::L) p))≤E):
    rad b≤rent d R*E ∧ ∀i,rad (f (unit i))≤rent d R*E:=by
  obtain ⟨n,j⟩:=List.nodup_cons.mp h.nd
  let a:=fun g=>f (index (x::L) g)
  let c:=overwrite a unity b
  have g:∀p∈s,rad (echo (unity::x::L) c p)≤E:=by
    intro p hp
    rw [include_head _ n]
    have k:=echo_index j f lin p
    change echo (x::L) a p=_ at k
    rw [k]
    simpa only [unity,Semiring.mul_one] using on p hp
  have k:=h.bound c E ep g
  refine ⟨?_,?_⟩
  · simpa only [c,overwrite,if_true] using k _ List.mem_cons_self
  intro i
  have u:(x::L).get i∈x::L:=List.get_mem _ _
  have t:(x::L).get i≠unity:=by intro eq;rw [eq] at u;exact n u
  simpa only [c,overwrite,if_neg t,a,index_unit j] using k _ (List.mem_cons_of_mem _ u)

theorem Basis.framed (h:Basis s t x L d R):Frame s t x (m:=L.length) (chart (x::L)) d R:=by
  refine ⟨fun _=>rfl,?_,?_,?_,?_,?_⟩
  · intro i
    exact h.lives _ (List.get_mem _ _)
  · rintro ⟨i,hi⟩ ne p hp
    cases i with
    | zero=>exact (ne rfl).elim
    | succ i=>
      exact h.scale (L.get ⟨i,Nat.lt_of_succ_lt_succ hi⟩) (List.get_mem _ _) _ hp
  · intro z hz
    obtain ⟨a,k⟩:=h.spans _ hz
    let q:=fun i=>a ((x::L).get i)
    refine ⟨a unity,dot q,dot_linear q,?_⟩
    intro p hp
    rw [k p hp,tail,echo_get]
    simp only [unity,Semiring.mul_one,q]
  · intro q f lin b E ep on
    rw [lin.dot_units q]
    exact dot_test ep (h.coef lin ep on).2
  exact fun _ lin _ _ ep on=>(h.coef lin ep on).1

theorem frame (cp:Supremum K) (r:Raw s t x y w R) (j:Strong s t d)
    (u:4*d≤s.length) (dp:0<d):
    ∃m:Nat,m≤4096*d ∧ ∃X:V→Fin (m+1)→K,Frame s t x X d R:=by
  obtain ⟨L,h⟩:=basis cp r j u dp
  exact ⟨L.length,h.len,chart (x::L),h.framed⟩

end
end Array101.Harp

#print axioms Array101.Harp.frame