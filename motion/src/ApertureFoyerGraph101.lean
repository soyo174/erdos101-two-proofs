import ApertureFoyerClosed101
/- Encode a pair of mode coordinates as observations on two copies of the finite label list. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable {Z' : V→K} {g₀:V⊕V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def double (s:List V):List (V⊕V):=s.map Sum.inl ++ s.map Sum.inr
def unpack (g:V⊕V→K):Mode V K:=⟨g ∘ Sum.inl,g ∘ Sum.inr⟩
def pack (r:Mode V K):V⊕V→K:=Sum.elim r.u r.v

def Exact (t:List (Quad V)) (X Y:V→K) (g:V⊕V→K):Prop:=
  ∃Z,Rep t X X Y (unpack g) Z

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem Exact.space (t:List (Quad V)) (X Y:V→K):Space (Exact t X Y):=by
  constructor
  · rintro g ⟨z,h⟩ c
    exact ⟨_,h.scale c⟩
  rintro g u ⟨z,q⟩ ⟨v,w⟩ c
  have m:=q.combo w (-c)
  rw [show - -c=c by grind] at m
  exact ⟨_,m⟩

theorem Exact.zero (t:List (Quad V)) (X Y:V→K):Exact t X Y (fun _=>0):=
  ⟨_,Rep.nil t X X Y⟩

theorem front (m:p∈s) : (Sum.inl p)∈double s:=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)
theorem back (m:p∈s) : (Sum.inr p)∈double s:=
  List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem switch (a:Seen s t) (p:Scalar t X f) (m:∀i∈s,f i=g i):Scalar t X g:=by
  obtain ⟨u,v,q⟩:=p
  refine ⟨u,v,?_⟩
  intro e j i
  exact (m _ (a _ j i)).symm.trans (q _ j i)

theorem Exact.matching (a:Seen s t) (p:Exact t X Y g₀)
    (m:∀i∈double s,g₀ i=pack r i):∃Z,Rep t X X Y r Z:=by
  obtain ⟨Z,w,u,v⟩:=p
  refine ⟨Z,w,switch a u ?_,switch a v ?_⟩
  · intro i j
    have q:(unpack g₀).u i=r.u i:=m _ (front j)
    rw [q]
  intro i j
  have q:(unpack g₀).v i=r.v i:=m _ (back j)
  rw [q]
end

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem encoded (d:K):
    Close (double s) (Exact t X Y) (pack r) d ↔
      ∃h Z,Rep t X X Y h Z ∧ Size s (reset r h 1) d:=by
  constructor
  · rintro ⟨g,⟨z,h⟩,m⟩
    refine ⟨_,z,h,?_⟩
    intro i k
    simp only [reset,Semiring.one_mul]
    exact ⟨m _ (front k),m _ (back k)⟩
  rintro ⟨h,z,j,w⟩
  refine ⟨pack h,⟨z,j⟩,?_⟩
  intro p m
  rcases List.mem_append.mp m with a|a
  · obtain ⟨i,b,rfl⟩:=List.mem_map.mp a
    have f:= (w i b).1
    simp only [reset,Semiring.one_mul] at f
    exact f
  obtain ⟨i,b,rfl⟩:=List.mem_map.mp a
  have f:= (w i b).2
  simp only [reset,Semiring.one_mul] at f
  exact f

end Foyer
end
end Aperture101.Motion
