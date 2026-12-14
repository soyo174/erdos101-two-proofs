import ApertureGrove101
/- Bounded observations ordered star-by-star, including every signed affine dual projection. -/
namespace Aperture101.Day
open Lean.Grind Classical Meridian Germ Array101.Hol Array101.Hol.Local Array101.Hol.Physical
open CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
open Net (part mem cell dots Shines)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {V I J K:Type} {q:V} {e f u v:I} {n D m k r:Nat} 
    {s s':List V} {l l':List I} {a b:I→V} {rank:I→Nat} {P:I→Prop} {H:List (I→Prop)}

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra}
    {E F G:List (Quad V)} {e₁ e₂:Quad V} {x y:V→K} {Z:Quad V→K×K}
    {L:List (Quad V→Prop)} {T:Quad V→Prop}
    {p w α β δ ε R:K}

variable {slot:Quad V→V} {M N:Quad V→K} {cuts:List K}

def OrderedFieldView (E:List (Quad V)) (Z:Quad V→K×K) (M:Quad V→K) :=
  ∀r:K, Ordered E Quad.a (ordinal E Z Quad.a) (fun e=>M e≤r) ∧
    Ordered E Quad.b (ordinal E Z Quad.b) (fun e=>M e≤r)

def imageOf (Z:Quad V→K×K) (α β δ:K) (e:Quad V) :=
  α*(Z e).1+β*(Z e).2+δ

theorem affine_order (h:Shines E x y Z) (u:∀e:Quad V,(CapBall101.convert e).Uses (slot e))
    (α β δ p:K) : Ordered E slot (ordinal E Z slot) (fun e=>imageOf Z α β δ e≤p) := by
  intro i
  have eq (e:Quad V) (m:e∈E) (s:slot e=i) :
      imageOf Z α β δ e=(α-β*x i)*(Z e).1+(β*y i+δ):=by
    have r:=h e m _ (u e);rw [s] at r
    unfold imageOf;grind
  by_cases n:0≤α-β*x i
  · left
    intro e em f fm a b t d
    have k:(Z e).1 < (Z f).1:=by
      apply Classical.byContradiction
      intro no
      have:=OrderedRing.mul_le_mul_of_nonneg_left (show (Z f).1≤(Z e).1 by grind) n
      rw [eq _ em a] at t
      change ¬imageOf Z α β δ f≤p at d
      rw [eq _ fm b] at d
      grind
    exact Nat.le_of_lt (before em (a.trans b.symm) k)
  · right
    intro e em f fm a b t d
    have k:(Z e).1 < (Z f).1:=by
      apply Classical.byContradiction
      intro no
      have:=OrderedRing.mul_le_mul_of_nonneg_left (show (Z f).1≤(Z e).1 by grind)
        (show 0≤β*x i-α by grind)
      change ¬imageOf Z α β δ e≤p at t
      change ¬¬imageOf Z α β δ f≤p at d
      rw [eq _ em a] at t
      rw [eq _ fm b] at d
      grind
    exact Nat.le_of_lt (before em (a.trans b.symm) k)

theorem affine_view (h:Shines E x y Z) (α β δ:K) :
    OrderedFieldView E Z (imageOf Z α β δ) :=
  fun p=>⟨affine_order h (fun _=>.inl rfl) _ _ _ p,affine_order h (fun _=>.inr (.inl rfl)) _ _ _ p⟩

theorem ladder (p:K) (n:Nat) (e:0<ε) :
    ∃l:List K, ∀x y:K,p≤x→x≤p+(n:K)*ε→(∀u∈l,(x≤u↔y≤u))→y-x≤ε := by
  induction n with
  | zero =>
    refine ⟨[p],?_⟩
    intro x y a b t
    rw [Semiring.natCast_zero] at b
    have:=t p (by simp);grind
  | succ n ih=>
    obtain ⟨l,h⟩:=ih
    refine ⟨(p+((n+1:Nat):K)*ε)::l,?_⟩
    intro x y a b t
    by_cases r:x≤p+(n:K)*ε
    · exact h x y a r (fun u m=>t _ (List.mem_cons_of_mem _ m))
    have f:=(t _ (List.mem_cons_self ..)).mp b
    rw [Semiring.natCast_succ] at f
    grind

theorem gauges (cp:Supremum K) (R:K) (e:0<ε) :
    ∃l:List K, ∀x y:K, Box R x→Box R y→(∀u∈l,(x≤u↔y≤u))→Box ε (x-y) := by
  obtain ⟨n,p⟩:=Sundial.arch cp ((R+R)*ε⁻¹)
  have a:=OrderedRing.mul_lt_mul_of_pos_right p e
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (show ε≠0 by grind),Semiring.mul_one] at a
  obtain ⟨l,h⟩:=ladder (-R) n e
  refine ⟨l,?_⟩
  intro x y m n r
  unfold Box at *
  have := h x y m.1 (by grind) r
  have := h y x n.1 (by grind) (fun _ i=>(r _ i).symm)
  grind

def tests (M N:Quad V→K) (cuts:List K) :=
  (cuts.map (fun r e=>M e≤r))++(cuts.map (fun r e=>N e≤r))

omit [Field K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tests_pair (p:OrderedFieldView E Z M) (q:OrderedFieldView E Z N) (cuts:List K) :
    orderedPair E Z (tests M N cuts) := by
  constructor <;> intro f i <;> rcases List.mem_append.mp i with a|a <;>
    obtain ⟨t,_,rfl⟩:=List.mem_map.mp a
  · exact (p t).1
  · exact (q t).1
  · exact (p t).2
  · exact (q t).2

theorem local_pair (cg:Cages V K) (cp:Supremum K) (R:K) (e:0<ε) (J D:Nat) (d:0<D) :
    ∃b:Nat,∀ {s:List V} {E:List (Quad V)} {x y:V→K} {Z:Quad V→K×K} {M N:Quad V→K},
      FrameGraph s E (point x y) → ThinLines s (point x y) → Shines E x y Z →
      s.length^2≤D*E.length → b≤s.length → OrderedFieldView E Z M → OrderedFieldView E Z N →
      (∀e∈E,Box R (M e) ∧ Box R (N e)) →
      ∃(U:List V) (F:List (Quad V)) (f:Quad V),U.Sublist s ∧ F.Sublist E ∧ f∈F ∧
        FrameGraph U F (point x y) ∧ ThinLines U (point x y) ∧
        J≤U.length ∧ U.length^2≤cost D*F.length ∧
        ∀e∈F,Box ε (M e-M f) ∧ Box ε (N e-N f) := by
  obtain ⟨l,h⟩:=gauges cp R e
  let m:=J+24*(2*D)*J+16
  refine ⟨m+4*D*(l.length+l.length)*(2*(16*m)+1),?_⟩
  intro s E x y Z M N g t sh n k p q w
  have len:(tests M N l).length=l.length+l.length:=by simp [tests]
  obtain ⟨U,F,u,r,a,b,y₀,z,j⟩:=grove cg g t sh n d (tests_pair p q l)
    (m:=m) (by unfold m;omega) (by omega) (by rw [len];omega)
  have o:0<U.length^2:=Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by unfold m;omega)) y₀)
  have ne:0<F.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le o z)
  have i:J≤U.length:=by
    apply Nat.le_of_not_gt
    intro low
    have b:U.length<m:=by unfold m;omega
    have c:24*(2*D)*U.length<m:=by
      have:=Nat.mul_le_mul_left (24*(2*D)) (Nat.le_of_lt low)
      unfold m;omega
    have r:=Nat.mul_lt_mul_of_lt_of_le c (Nat.le_of_lt b) (by unfold m;omega)
    rw [Nat.mul_assoc,←Nat.pow_two,←Nat.pow_two] at r
    omega
  obtain ⟨f,v⟩:=List.exists_mem_of_ne_nil F (by intro t;rw [t] at ne;simp at ne)
  refine ⟨U,F,f,u,r,v,a,b,i,z,?_⟩
  intro e c
  have e₀:=w e (r.subset c)
  have f₀:=w f (r.subset v)
  exact ⟨h _ _ e₀.1 f₀.1 (fun t m=>j e c f v _ (List.mem_append_left _ (List.mem_map_of_mem m))),
    h _ _ e₀.2 f₀.2 (fun t m=>j e c f v _ (List.mem_append_right _ (List.mem_map_of_mem m)))⟩

end
end Aperture101.Day
