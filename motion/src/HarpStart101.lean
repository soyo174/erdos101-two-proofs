import WaveForce101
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


def Scalar (t:List (Quad V)) (x z:V→K):=∃S T:Quad V→K,Lift t x z S T

def Dark {V K:Type} [Zero K] (F:List V) (z:V→K):=∀p∈F,z p=0

def Key {V K:Type} [Zero K] (P:(V→K)→Prop) (s F:List V):=
  ∀z,P z→Dark F z→Dark s z

structure Space {V K:Type} [Field K] (P:(V→K)→Prop):Prop where
  mul:∀{g},P g→∀c:K,P (fun i=>c*g i)
  erase:∀{g h},P g→P h→∀c:K,P (fun i=>g i-c*h i)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scalar (t:List (Quad V)) (x:V→K):Space (Scalar t x):=by
  constructor
  · rintro g ⟨S,T,l⟩ c
    refine ⟨fun e=>c*S e,fun e=>c*T e,fun e h j=>?_⟩
    simp only;rw [l e h j]
    grind
  rintro g h ⟨S,T,l⟩ ⟨U,W,n⟩ c
  refine ⟨fun e=>S e-c*U e,fun e=>T e-c*W e,fun e p j=>?_⟩
  simp only;rw [l e p j,n e p j]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Space.fix (a:Space P) (p:V) : Space (fun z=>P z∧z p=0):=by
  constructor
  · rintro g ⟨h,n⟩ c
    exact ⟨a.mul h _,by grind⟩
  rintro g h ⟨l,u⟩ ⟨t,v⟩ c
  exact ⟨a.erase l t _,by grind⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trade (a:Space P) (u:∀z,P z→Dark F z→z p=0)
    (w:P h₁) (h:h₁ p≠0):
    ∃G:List V,G.length<F.length ∧ ∀z,P z→z p=0→Dark G z→Dark F z:=by
  induction F with
  | nil=>exact False.elim (h (u _ w (fun i hi=>by simp at hi)))
  | cons i F ih=>
    by_cases y:∀z,P z→Dark F z→z p=0
    · obtain ⟨G,p₁,j⟩:=ih y
      refine ⟨i::G,by simp [p₁],?_⟩
      intro z hz m d v hv
      rcases List.mem_cons.mp hv with rfl|l
      · exact d _ List.mem_cons_self
      exact j z hz m (fun _ b=>d _ (List.mem_cons_of_mem i b)) v l
    obtain ⟨g,f⟩:=Classical.not_forall.mp y
    have pg:P g:=Classical.byContradiction (fun n=>f (fun b=>(n b).elim))
    have dg:Dark F g:=Classical.byContradiction (fun n=>f (fun _ b=>(n b).elim))
    have gp:g p≠0:=fun v=>f (fun _ _=>v)
    refine ⟨F,by simp,?_⟩
    intro z hz n d v hv
    rcases List.mem_cons.mp hv with rfl|j
    · apply Classical.byContradiction
      intro nz
      have u₀:=u _ (a.erase pg hz (g v*(z v)⁻¹)) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|b
        · grind
        simp only;rw [dg _ b,d _ b];grind)
      grind
    exact d _ j

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem enough (r:Raw s t x y w R) (j:Strong s t d)
    (u:4*d≤s.length) (p:V) (_h:p∈s):
    2*(s.length/(4*d))≤(pencil t p).length:=by
  have q:=j (·=p)
  have m:=Abel.cntSplit s (·=p)
  rw [singlemem r.gr.nv ‹p∈s›,Nat.one_mul] at q
  rw [singlemem r.gr.nv ‹p∈s›] at m
  have c:count t (link (·=p))≤(pencil t p).length:=by
    apply List.Nodup.length_le_of_subset (r.gr.nd.filter _)
    intro e h
    obtain ⟨a,i,_,eq,_⟩:=select_in h
    exact Net.mem.mpr ⟨a,eq ▸ chosen i e⟩
  by_cases pd:0<d
  · have v:=Nat.mul_div_le s.length (4*d)
    have z:=Nat.le_trans q (Nat.mul_le_mul_left _ c)
    apply Nat.le_of_mul_le_mul_left _ pd
    grind
  rw [show d=0 by omega];simp

theorem key (cp:Supremum K) (r:Raw s t x y w R) (j:Strong s t d)
    (u:4*d≤s.length) (dp:0<d):
    ∃F:List V,F.length≤4096*d ∧ Key (Scalar t x) s F:=by
  have p:0<4*d:=by omega
  have m:=Nat.div_pos u p
  have z:s.length≤8*d*(s.length/(4*d)):=by
    have q:=Nat.div_add_mod s.length (4*d)
    have h:=Nat.mod_lt s.length p
    have:=Nat.le_mul_of_pos_right (4*d) m
    grind
  obtain ⟨F,_,f,k⟩:=(mesh_of r.gr r.sh r.gp (enough r j u)).pins m cp z
  refine ⟨F,f,?_⟩
  rintro z ⟨S,T,a⟩ c i hi
  have tan:Tangent t x w (fun u=>(0,z u)):=by
    intro e he
    refine ⟨S e,T e,?_⟩
    intro p h
    have:=a.on he h;grind
  exact congrArg Prod.snd (k _ (Tangent.motion r.gr tan) (fun u h=>by simp only [c u h]) i hi)

end
end Array101.Harp
