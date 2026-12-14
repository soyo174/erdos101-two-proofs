import ApertureForecast101
import ApertureSolstice101
/- Any per-label polynomial on an ordered row, with no coefficient bounds and unrestricted scale. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

def Rowwise (t:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K)
    (d:Nat) (g:Quad V→K):Prop:=
  ∃P:V→K→K,(∀i,RayPoly d (P i)) ∧ ∀e∈t,g e=P (q e) (w e).1

def borders (w:Quad V→K×K) (q:Quad V→V) (L:V→Nat→K) (k:Nat) :=
  ((List.range k).map (fun i e=>(w e).1≤L (q e) i))++
  ((List.range k).map (fun i e=>(w e).1<L (q e) i))

theorem borders_ordered {P:Quad V→Prop} (s:P∈borders w q L' d)
    (a:q e=q e') (b:P e) (c:¬P e') : (w e).1<(w e').1:=by
  rcases List.mem_append.mp s with j|j <;>
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp j <;> grind

omit [Field K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem borders_code (a:q e=q e') (b:together (borders w q L' d) e e') :
    profile (L' (q e)) d (w e).1 (w e').1:=by
  intro i h
  have j:=List.mem_range.mpr h
  have p:=b _ (List.mem_append_left _ (List.mem_map_of_mem j))
  have r:=b _ (List.mem_append_right _ (List.mem_map_of_mem j))
  rw [←a] at p r
  exact ⟨p,r⟩

theorem Rowwise.cuts (cp:Supremum K) (g₁:Rowwise t q w d g) :
    Informs t q w (d+d) [fun e=>g e≤0]:=by
  obtain ⟨u,p,a⟩:=g₁
  let L:=fun i=>((p i).mark cp).choose
  refine ⟨borders w q L d,by simp [borders],fun _ m _ _ _ _ z=>borders_ordered m z,?_⟩
  intro e m f j b h P s
  obtain rfl:=List.mem_singleton.mp s
  simp only [a _ m,a _ j,←b]
  exact ((p (q e)).mark cp).choose_spec _ _ (borders_code b h)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Rowwise.sub (m:Rowwise t q w d g) (b:Rowwise t q w d O) :
    Rowwise t q w d (fun e=>g e-O e):=by
  obtain ⟨P,p,r⟩:=m
  obtain ⟨Q,u,a⟩:=b
  exact ⟨fun i t=>P i t-Q i t,fun i=>(p i).sub (u i),
    fun _ i=>by simp only [r _ i,a _ i]⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Rowwise.scale (m:Rowwise t q w d g) (r:K):
    Rowwise t q w d (fun e=>r*g e):=by
  obtain ⟨P,p,a⟩:=m
  exact ⟨fun i t=>r*P i t,fun i=>(p i).scale _,fun _ i=>congrArg (r*·) (a _ i)⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Rowwise.restrict (m:Rowwise t q w d g) (b:v⊆t):Rowwise v q w d g:=by
  obtain ⟨P,p,a⟩:=m
  exact ⟨P,p,fun _ i=>a _ (b i)⟩

theorem relative_cut {z a r:K} (n:a≠0):
    z/a≤r ↔ ((a≤0→r*a-z≤0) ∧ (¬a≤0→z-r*a≤0)):=by
  have e:=Field.div_mul_cancel (x:=z) n
  by_cases b:0<a
  · constructor
    · intro m
      have:=OrderedRing.mul_le_mul_of_nonneg_right m (Std.le_of_lt b)
      grind
    intro p
    apply Variation.drop_right b
    grind
  have k:0< -a:=by grind
  constructor
  · intro m
    have:=OrderedRing.mul_le_mul_of_nonneg_right m (Std.le_of_lt k)
    grind
  intro p
  apply Variation.drop_right k
  grind

def allowance (d:Nat):=(d+d)+(d+d)+(d+d)

theorem Rowwise.quotient (cp:Supremum K) (m:Rowwise t q w d g) (b:Rowwise t q w d O)
    (n:∀e∈t,O e≠0) (r:K):
    Informs t q w (allowance d) [fun e=>g e/O e≤r]:=by
  have p:=b.cuts cp
  have u:=((b.scale r).sub m).cuts cp
  have v:=(m.sub (b.scale r)).cuts cp
  apply (p.append u).secondary v
  intro e m f k y l q' P i
  obtain rfl:=List.mem_singleton.mp i
  have a:=l _ (List.mem_cons_self ..)
  have b:=l _ (List.mem_cons_of_mem _ (List.mem_singleton_self ..))
  have c:=q' _ (List.mem_singleton_self ..)
  simp only [relative_cut (n _ m),relative_cut (n _ k),a,b,c]

theorem normalize_cuts (cp:Supremum K) (j:j₀<k)
    (a:∀i<k,Rowwise t q w d (M i)) (n:∀e∈t,M j₀ e≠0):
    Markers t q w (allowance d) k (fun i e=>M i e/M j₀ e):=
  fun _ s r=>(a _ s).quotient cp (a _ j) n r

end
end Aperture101.Glint
