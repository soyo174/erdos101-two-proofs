import ApertureLeaf101
/- Quantitative three-axis escape with all coefficients allowed to vary by ordered cuts. -/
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

variable {q':Quad V→V} {P₂:K→K→K} {p₀:K×K}
    {L₀ L₁':V→List (K×K)} {ℓ:List (K×K)}

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

open Array101.Abel Array101.Abel.Palette
variable {θ:Role→K} {α:Nat→Role→K} {S:K→Prop} {L:Nat→List K} {i₀ i₁ i₂:Nat}

variable {M₀:Index3→K} {C₀:Nat→Index3→K}

variable {M' : Index3→Quad V→K}

def barcode (k i:Nat) := (sectors k)[i]?.getD (Role.A,0,0,0)

theorem barcode_mem (m:i₀<(sectors k).length) : barcode k i₀∈sectors k:=by
  simpa only [barcode,List.getElem?_eq_getElem m,Option.getD_some] using List.getElem_mem m

theorem find_code {a:Index3} (m:a∈sectors k) : ∃i<(sectors k).length,barcode k i=a:=by
  obtain ⟨i,h,e⟩:=List.mem_iff_getElem.mp m
  exact ⟨i,h,by simp [barcode,h,e]⟩

def Stripewise (v:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K) (k h:Nat)
    (M:Index3→Quad V→K) :=
  ∀i∈sectors k,∀r:K,Informs v q w h [fun e=>M i e≤r]

def radiance (V:Type) (B D Q k h:Nat) (δ:K) (N:Nat):Prop:=
  ∀{A:Ultra} {I:Nat} {H:Signal K}
    {t v:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
    {M:Index3→Quad V→K},
    Spray A (B:K) H D I t x y w X Y W → N<t.length → v.Sublist t →
    Stripewise v Quad.a w k h M → Stripewise v Quad.b w k h M →
    (∀e∈v,Manifest k (fun i=>M i e) ∧ ∀p:Role,Box δ (surface k (fun i=>M i e) (anglesAt x e) p)) →
    Q*v.length<t.length

theorem anti_three (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (B D Q k h:Nat) (b:0<B) (d:0<D) (q:0<Q):
    ∃N:Nat,∃δ:K,0<δ ∧ radiance V B D Q k h δ N:=by
  have dq:=Nat.mul_pos d q
  obtain ⟨J,δ,p,g⟩:=wall_uniform law cg bar cp (Day.cost_pos dq) b k
  obtain ⟨N,i⟩:=isolate (T:=(B:K)) cg cp 1 p J (D*Q) (sectors k).length h dq
  refine ⟨N^2,δ,p,?_⟩
  intro A I H t v x y w X Y W M s a r mA mB o
  obtain ⟨S,α,β,Z,shot⟩:=s.flash p
  have low:N≤S.length:=by
    apply Nat.le_of_not_gt
    intro no
    have := Nat.pow_le_pow_left (Nat.le_of_lt no) 2
    have := Physical.sides shot.raw.gr
    omega
  apply Nat.lt_of_not_ge
  intro bad
  have dd:S.length^2≤D*Q*v.length:=by
    rw [Nat.mul_assoc]
    exact Nat.le_trans shot.den (Nat.mul_le_mul_left D bad)
  have pulse:Pulses v w h (sectors k).length (fun j=>M (barcode k j)):=
    ⟨fun _ a=>mA _ (barcode_mem a),fun _ a=>mB _ (barcode_mem a)⟩
  obtain ⟨U,F,f,_,sub,t',raw',j,c,close⟩:=i (shot.raw.restrict r) (shot.sweep.sub r.subset) dd low
    pulse (fun e h _ m=>(o e h).1.1 _ (barcode_mem m))
  apply g _ (o f (sub.subset t')).1 raw' j c
  intro e t₀
  have a':=sub.subset t₀
  have b':=r.subset a'
  refine ⟨(fun i=>M i e),anglesAt x e,?_,(o e a').2,?_,?_,?_,?_⟩
  · intro i n
    obtain ⟨j,h,rfl⟩:=find_code n
    exact close _ t₀ _ h
  · exact shot.near _ b' _ (.inl rfl)
  · exact shot.near _ b' _ (.inr (.inl rfl))
  · exact shot.near _ b' _ (.inr (.inr (.inl rfl)))
  · exact shot.near _ b' _ (.inr (.inr (.inr rfl)))

end
end Aperture101.Glint
