import TiltLoom101
namespace Array101.Tilt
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

def tint (x y f:V→K) (i j:K) (p:V) := f p*(1+i*x p+j*y p)
def clean (s:List V) (f g:V→K) := ∀p∈s,∀q∈s,f p≠0→g p=g q→p=q

theorem away {I:Type} (l:List I) (f:I→K):∃q:K,∀i∈l,f i<q:=by
  induction l with
  | nil =>exact ⟨0,by simp⟩
  | cons a l ih=>
    obtain ⟨q,m⟩:=ih
    by_cases p:f a<q
    · refine ⟨q,fun i ri=>?_⟩
      rcases List.mem_cons.mp ri with rfl|h
      · exact p
      exact m _ h
    refine ⟨f a+1,fun i ri=>?_⟩
    rcases List.mem_cons.mp ri with rfl|h
    · grind
    have :=m _ h
    grind

theorem blend {I:Type} (l:List I) (f g:I→K):∃q:K,∀i∈l,f i+q*g i=0→f i=0 ∧ g i=0:=by
  obtain ⟨q,v⟩:=away l (fun i=>-(f i)*(g i)⁻¹)
  refine ⟨q,fun i h z=>?_⟩
  by_cases a:g i=0
  · grind
  have k:=v _ h
  have :=Field.mul_inv_cancel a
  have e:-(f i)*(g i)⁻¹=q:=by grind
  grind

theorem tinting (r:FrameGraph s t (point x y)) (l:List (V→K)):
    ∃i j:K,∀f∈l,clean s f (tint x y f i j):=by
  let Z:=Abel.box l (Abel.box s s)
  let F (p:(V→K)×V×V):=p.1 p.2.1-p.1 p.2.2
  let G (g:V→K) (p:(V→K)×V×V):=p.1 p.2.1*g p.2.1-p.1 p.2.2*g p.2.2
  obtain ⟨i,h⟩:=blend Z F (G x)
  obtain ⟨j,k⟩:=blend Z (fun p=>F p+i*G x p) (G y)
  refine ⟨i,j,?_⟩
  intro f l₀ p p₀ q q₀ nz same
  have z:(f,p,q)∈Z:=Abel.mem_box.mpr ⟨l₀,Abel.mem_box.mpr ⟨p₀,q₀⟩⟩
  have a:=k _ z (by unfold F G;unfold tint at same;dsimp;grind)
  obtain ⟨u,v⟩:=h _ z a.1
  have b:=a.2
  dsimp only [F,G] at u v b
  have e:f p=f q:=by grind
  rw [←e] at v b
  have o:f p*(x p-x q)=0:=by grind
  have o':f p*(y p-y q)=0:=by grind
  exact real_pair r p₀ q₀ (by grind) (by grind)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stain (l:Lift x y μ p q u) (i j:K):
    tint x y μ i j q-tint x y μ i j p=
    (μ q-μ p)*(1+i*x u+j*y u):=by
  have a:=l.dx;have b:=l.dy
  unfold tint;grind

def route (z b:V→K) (v:V):Map K :=
  ⟨if z v=0 then 1 else z v,b v,by split;grind;assumption⟩

theorem Loom.rides (l:Loom t x y μ α z k) (i j:K):
    Rides t (pick k .D) (pick k .B) (pick k .A) (tint x y α i j) (tint x y μ i j)
      (route z (tint x y μ i j)):=by
  intro e em
  have a:=l.tie _ em
  have b:=(l.lift _ em).side
  have h:z (pick k .A e)≠0:=by grind
  have d:=stain (l.lift _ em) i j
  rw [a] at d
  change (if z (pick k .A e)=0 then 1 else z (pick k .A e))*_+_ = _
  rw [if_neg h]
  change z (pick k .A e)*tint x y α i j (pick k .D e)+tint x y μ i j (pick k .A e) = tint x y μ i j (pick k .B e)
  unfold tint at *;grind

end
end Array101.Tilt
#print axioms Array101.Tilt.tinting
#print axioms Array101.Tilt.Loom.rides
