import ApertureFlute101
/- Active scores may vanish identically as functions of the report at individual child sites. -/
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

def original (k d:Nat) (F:V→Nat→K→K) :=
  (∀i j,j<k→RayPoly d (F i j)) ∧ ∀i,∃j<k,∃u,F i j u ≠ 0

def read_score (F:V→Nat→K→K) (q:Quad V→V) (w:Quad V→K×K) (i:Nat) (e:Quad V):=
  F (q e) i (w e).1

def resonance (F:V→Nat→K→K) (q:Quad V→V) (w:Quad V→K×K)
    (g:Quad V→K) (k:Nat) (δ:K) (e:Quad V):=
  ∃i<k, Box (δ*magnitude (read_score F q w i e))
    (stripe k (fun j=>read_score F q w j e) (g e))

def Scored (t:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K) (d k:Nat) (δ:K)
    (g:Quad V→K):=
  ∃F:V→Nat→K→K,original k d F ∧ ∀e∈t,resonance F q w g k δ e

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Scored.sub (u:Scored t q w d k δ g) (i:v⊆t) : Scored v q w d k δ g:=by
  obtain ⟨M,a,b⟩:=u
  exact ⟨M,a,fun _ m=>b _ (i m)⟩

theorem resonant (p:Spray A R H D I t x y w X Y W) (i:m*m*m≤I)
    (t':v.Sublist t) (a:Scored v q w d k δ g)
    (b:q=Quad.a ∨ q=Quad.b ∨ q=Quad.c ∨ q=Quad.d) (dp:0<δ):
    ∃l:List (Quad V),l.Sublist v ∧ Tuned l q w d k δ g ∧
      m*v.length≤m*l.length+(d+1)*D*t.length:=by
  obtain ⟨F,⟨c,n⟩,u⟩:=a
  have sel (i:V) : ∃L:List K,L.length≤d ∧
      ∀a:K,(∀j<k,F i j a=0)→a∈L:=by
    obtain ⟨j,e,w⟩:=n i
    obtain ⟨L,o,r⟩:=(c i j e).kernel w
    exact ⟨L,o,fun _ b=>r _ (b _ e)⟩
  let L:=fun i=>(sel i).choose.map (fun t=>(t,y i-t*x i))
  have lb:∀i,(L i).length≤d:=fun i=>by
    unfold L;rw [List.length_map]
    exact (sel i).choose_spec.1
  let M:=read_score F q w
  let P:=fun e=>∃j<k,M j e≠0
  let l:=part v P
  let r:=part v (fun e=>¬P e)
  have lv:l.Sublist v:=List.filter_sublist
  have rv:r.Sublist v:=List.filter_sublist
  have inc:∀e∈r,w e∈L (q e):=by
    intro e i
    have pt:Hit dots e (q e):=by rcases b with rfl|rfl|rfl|rfl <;> simp [Hit,dots]
    have z:=p.rows e (t'.subset (rv.subset i)) _ pt
    have h:∀j<k,F (q e) j (w e).1=0:=
      fun j d=>Classical.byContradiction fun no=>(mem.mp i).2 ⟨j,d,no⟩
    apply List.mem_map.mpr
    exact ⟨_,(sel (q e)).choose_spec.2 _ h,Prod.ext rfl (by dsimp only;unfold On at z;grind)⟩
  have count:=take_rows p i (rv.trans t') b lb inc
  refine ⟨l,lv,⟨M,?_,?_⟩,?_⟩
  · exact fun j m=>⟨fun i=>F i j,fun i=>c _ _ m,fun _ _=>rfl⟩
  · intro e t
    obtain ⟨i,r,s⟩:=u e (lv.subset t)
    obtain ⟨j,a⟩:=headroom (u₀:=fun i=>M i e) (mem.mp t).2
    exact ⟨j,a.1,a.2.1,s.widen
      (OrderedRing.mul_le_mul_of_nonneg_left (a.2.2 i r) (Std.le_of_lt dp))⟩
  have z:r.length=v.length-l.length:=opposite v P
  have u:=Nat.mul_le_mul_left m (show v.length≤l.length+r.length by omega)
  rw [Nat.mul_add] at u
  omega

end
end Aperture101.Glint
