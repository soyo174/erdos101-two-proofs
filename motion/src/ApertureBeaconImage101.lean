import ApertureBeaconPivot101
/- Full homogeneous frame over a fixed finite algebraic menu. The label type and the true coordinates remain untouched. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}


def value (u:List V) (L:V→V→K) (f:V→K) (i:V):K:=tot u (fun p=>L p i*f p)
theorem value_cons (i:V):value (p::u) L f i=L p i*f p+value u L f i:=by
  simp only [value,tot,List.map_cons,List.sum_cons]

theorem outside {u':List V} (h:∀q∈u,∀p∈u',L q p=atom q p) {i:V}
    (a:i∈u') (n:i∉u):value u L f i=0:=by
  induction u with
  | nil=>simp [value,tot]
  | cons p u ih=>
    have j:i≠p∧i∉u:=by simpa using n
    rw [value_cons,h p List.mem_cons_self _ a,
      ih (fun _ m=>h _ (List.mem_cons_of_mem _ m)) j.2]
    simp [atom,j.1];grind only

theorem eye_value (h:∀q∈u,∀p∈u,L q p=atom q p) {i:V} (a:i∈u)
    (k:u.Nodup):value u L f i=f i:=by
  induction u with
  | nil=>simp at a
  | cons p u ih=>
    have j:=List.nodup_cons.mp k
    rw [value_cons,h _ List.mem_cons_self i a]
    by_cases b:i=p
    · subst i
      rw [outside (fun _ m=>h _ (List.mem_cons_of_mem _ m)) (List.mem_cons_self) j.1]
      simp [atom];grind only
    have t:i∈u:=(List.mem_cons.mp a).resolve_left b
    rw [ih (fun _ m _ n=>h _ (List.mem_cons_of_mem _ m) _ (List.mem_cons_of_mem _ n)) t j.2]
    simp [atom,b];grind only

theorem in_kernel (h:∀q∈u,Kernel t α β (L q)) (f:V→K):Kernel t α β (value u L f):=by
  intro e m i
  induction u with
  | nil=>simp [value,tot];grind only
  | cons p u ih=>
    have a:=h p List.mem_cons_self e m i
    have b:=ih (fun _ n=>h _ (List.mem_cons_of_mem _ n))
    simp only [value_cons]
    grind only

theorem kernel_sub (a:Kernel t α β f) (b:Kernel t α β g):
    Kernel t α β (fun p=>f p-g p):=by
  intro e m i
  have h:=a _ m i;have k:=b _ m i
  dsimp only
  grind only

theorem Span.iff (h:Span s (Kernel t α β) l u L) (a:Seen s t) (f:V→K):
    Kernel t α β f ↔ ∀i∈s,value u L f i=f i:=by
  have j:=in_kernel h.src f
  constructor
  · intro k
    have d:Dark u (fun i=>value u L f i-f i):=by
      intro i m
      simp only [eye_value h.eye m h.nd];grind only
    intro i m
    have w:=h.key _ (kernel_sub j k) d i m
    grind only
  intro g e m i
  have k:=j _ m i
  have c: e.a∈s:=a e m .A
  have d: e.b∈s:=a e m .B
  rw [g _ (a e m i),g _ c,g _ d] at k
  exact k

structure Image (s:List V) (t:List (Quad V)) (X:V→K) (l:List K)
    (Z:V→K) (u:List V) (L:V→V→K):Prop where
  sub:u⊆s
  nd:u.Nodup
  nonzero:∀i,Z i≠0
  eye:∀q∈u,∀p∈u,L q p=atom q p
  price:∀q∈u,∀p∈s,L q p∈l
  columns:∀q∈u,Scalar t X (fun i=>(Z i)⁻¹*L q i)
  iff:∀f:V→K,Scalar t X f ↔ ∀i∈s,value u L (fun q=>Z q*f q) i=Z i*f i

theorem image [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (cp:Supremum K) (M:Nat):
    ∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{V:Type} {s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
    s.length≤M→Hull.Chart s t X Y W→Hull.Full t X Y W→
    ∃Z u L,Image s t X l Z u L:=by
  obtain ⟨l,a,k⟩:=catalogue cp M
  have r:=closed (characteristic K)
  have c:∀x∈0::1::l,Algebraic K x:=by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact r.zero
    rcases List.mem_cons.mp m with rfl|m
    · exact r.one
    exact a _ m
  refine ⟨bill (0::1::l) M,bill_clean r c M,?_⟩
  intro V s t X Y W n g h
  obtain ⟨Z,α,β,b,p,q⟩:=k n g h
  obtain ⟨u,L,w⟩:=rows g.1 p n
  refine ⟨Z,u,L,w.sub,w.nd,b,w.eye,w.price,?_,fun f=>(q f).trans (w.iff g.1 _)⟩
  intro j m
  apply (q _).mpr
  have eq:(fun i=>Z i*((Z i)⁻¹*L j i))=L j:=by
    funext i
    have:=Field.inv_mul_cancel (b i)
    grind only
  rw [eq]
  exact w.src _ m

end Beacon
end
end Aperture101.Motion
