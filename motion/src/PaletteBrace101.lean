import ApertureFoyerFinite101
import ApertureFoyerSelected101
import PaletteTwice101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101
open Variation hiding dot
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
open Array101.OrderCut (Raw)
variable {E:List V} {L T U B:List (Quad V)} {H₀ G r k' M : Nat}
    {δ:K} {h : Quad V→K} {c : Quad V→Point} {piles:Point→List (Piece V)}

open Array101.Palette (Book)
open Array101.Palette.Scale (zeta)
open Array101.Wave (Strong)
open Array101.Chime (Echoes)
open Aperture101.Motion.Ridge.Hull (Full)
open Aperture101.Motion.Beacon (quota Batch Dense OpeningOne)
variable {D d : Nat} {S:List V} {F:List (Piece V)}

open CapAD101 (mass_nil mass_cons)
variable {u v W Λ B₀ ρ:Nat} {C:Piece V} {event:Piece V→Prop} {grid:List Point}

variable {I:Type} {l:List I}
    {labels:I→List V} {marks:I→List (Quad V)} {cuts:I→Point→List (Piece V)}
    {take:I→Piece V→Prop} {price:I→Nat}

variable {z₀:I} {target gap fee throttle cost:Nat}

open Array101.Wave (link singlemem)
open Array101.Abel (cntSplit)
open Array101.Hol (count select select_in)
open Aperture101.Meridian (name Role)

variable {D₀:List (Quad V×I)} {page:Quad V×I→List (Quad V)} {badge:Quad V→I}
    {w:Quad V→K×K} {Y:V→K} {d₀ η ε : K} {l₀:Quad V×I}

open Array101.Harp (dot dot_linear Scalar)
variable {bb:Quad V→Piece V} {deck:List (Quad V×Piece V)}
    {card:Quad V×Piece V→List (Quad V)}
variable {G₁ G₂:V→Fin m→K} {β γ ζ ξ : K}

open Motion.Foyer (Shadow Pillars Thick Unwinds raw_chart rigid)
open Germ (Ultra)
variable {π:Motion.Beacon.Sample V K} {f:Nat→Ridgeway V K} {c₀:Nat→Piece V}
  {p₀:Nat→K} {YY:Nat→V→K} {WW:Nat→Quad V→K×K} {α:Ultra}

open Array101.Ripple (Soft)
open Germ (Follows bounded same_limit)
open Motion.Foyer (Reads Faint)
open Motion.Ridge.Hull (Chart Seen)
variable {XX:Nat→V→K} {Z₀:Nat→V→Fin m→K} {zz:Nat→V→K} {z₁:V→K}

open Motion.Ridge.Compression (Mode)
open Motion.Foyer (Flicker)
variable {seat:Nat→Quad V} {wave:Nat→Mode V K}
    {φ:Nat→Nat→V} {q₀:Mold K}

open Motion.Beacon (rename renamed)
open Motion.Ridge.Hull (move Size)
open Array101.Chime (depth)
variable {MM:Nat→Fin m→K} {η₁:K}



variable {Q P₀ M₀ b₀ i₀ v₀ : Nat} {value:Piece V→Nat}

variable {p : Point}

open Array101.Hol.Physical (Barrier Cages)
open Array101.Abel (NoCode)
open Motion.Foyer (independent pins_test soft_total)
variable {g₀ h₀:Nat}

variable {L₀ G₀:Nat}

variable {J₁ gross:Nat} {cuts₀:Piece V→Point→List (Piece V)} {take₀:Piece V→Piece V→Prop}

variable {w₀:Runway π A H Q H₀}

variable {Δ : Nat}

variable {β₀ η₀ ε₀:K} {c':Piece V}

open Meridian (tiny tiny_pos tiny_follows)
variable {Z₂:V→Fin (m+3)→K} {Z₃:Nat→V→Fin (m+3)→K} {cs:Nat→Piece V}

def Runway.site (w:Runway π A H Q H₀) : Ridgeway V K :=
  ⟨w.s,w.t,w.x,w.y,w.Z,fun _=>True⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Prize.site (q:Prize w₀ C G B₀ M v₀ v β η ε) :
    Native A H (G*G) H₀ w₀.side w₀.site C := by
  obtain ⟨i,j,k,_⟩:=w₀.paid.width _ q.member
  have a:=w₀.paid.sisters.raw C q.member
  exact ⟨i,(w₀.paid.sisters.sub _ q.member).subset,a,j,k,q.weight,Nat.le_trans
    (a.gr.nv.length_le_of_subset (fun _ h=>List.mem_flatMap.mpr ⟨_,q.member,h⟩)) w₀.paid.quota⟩

/-- A well-conditioned local normalization of a finite coupon. The
first three columns are exact; no condition is put on where the
remaining columns came from outside this particular sheet. -/
structure Braced (A m:Nat) (b:Ridgeway V K) (C:Piece V)
    (Z₃:V→Fin (m+3)→K) (β η ε:K) : Prop where
  built : ∃d Y W, Gauge C.1 C.2 b.x b.y b.Z (A:K) d Y W ∧
    Z₃ = facade b.x Y (extras Z₃)
  small : ∀i∈C.1,∀j,Box β (Z₃ i j)
  test : Checkpoint C.1 Z₃ η
  column : ∀j,∃S,Soft C.2 b.x (fun i=>Z₃ i j) S ε

theorem Braced.weaken {b:Ridgeway V K} (u:Braced A m b C Z₂ β η ε) (le:ε≤δ) :
    Braced A m b C Z₂ β η δ := by
  refine ⟨u.built,u.small,u.test,?_⟩
  intro j
  obtain ⟨S,g⟩:=u.column j
  exact ⟨S,g.widen le⟩

theorem Braced.damp (u:∀ε:K,0<ε→α.p (fun n=>Braced A m (f n) (cs n) (Z₃ n) β η ε)) :
    Damp α cs (fun n=>(f n).x) Z₃ β η := by
  have h:=u 1 (by grind only)
  exact ⟨fun j ε ep=>α.more (u ε ep) (fun _ k=>k.column j),
         α.more h (fun _ k=>k.small),α.more h (fun _ k=>k.test)⟩

theorem brace (V:Type) (m A:Nat) (ep:0<η) (bp:0<β) (cap:(A:K)+1≤β) :
    ∃γ:K,0<γ ∧
      ∀{B:Nat}{b:Ridgeway V K}{C:Piece V}{ε:K},
      (∃d Y W,Gauge C.1 C.2 b.x b.y b.Z (A:K) d Y W)→
      0<ε→Coupon B β η ε b.x C (m+3)→∃Z₃,Braced A m b C Z₃ β γ ε := by
  obtain ⟨γ,g,h⟩:=Motion.Foyer.finite_rebase V (A:K) m η β ep bp
  refine ⟨_,g,?_⟩
  rintro B b C ε ⟨d,Y,W,p⟩ pe ⟨_,z|⟨M,u,v,f⟩⟩
  · omega
  obtain ⟨ρ,q⟩:=h p u v
  let L:=fun i j=>M i (ρ j)
  refine ⟨facade b.x Y L,⟨d,Y,W,p,?_⟩,facade_bound p cap (fun _ t _=>u _ t _),q,?_⟩
  · have e:extras (facade b.x Y L)=L:=by
      funext i j
      simp only [extras,facade,trio,leadIn,Fin.cases_succ]
    rw [e]
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  refine ⟨⟨fun _=>(0,1),fun _ _ _=>by unfold Box;grind only⟩,
          ⟨fun _=>(1,0),fun _ _ _=>by unfold Box;grind only⟩,⟨W,?_⟩,fun j=>f (ρ j)⟩
  intro e me j
  dsimp only
  rw [p.raw.sh _ me (name j e) (by cases j <;> simp [CapRoles101.Quad.Uses, CapBall101.convert, name])]
  unfold Box
  grind only

def Offered (π:Motion.Beacon.Sample V K) (A H d G B M v₀:Nat) (β η:K)
    (r n:Nat) (m:Nat) (ε:K) : Prop :=
  ∃w:Runway π A H d d,∃C:Piece V,∃δ:K,w.side=r ∧ n≤w.slot ∧ 0<δ ∧ δ≤ε ∧
    Prize w C G B M v₀ 2 β η δ ∧ stamp_value B β η δ w.x C=m+3

def Rich (π:Motion.Beacon.Sample V K) (A H d G B M v₀:Nat) (β η:K) : Prop :=
  ∀N:Nat,∃r:Nat,N≤r ∧ ∀n:Nat,∀ε:K,0<ε→
    ∃w:Runway π A H d d,∃C:Piece V,∃δ:K,w.side=r ∧ n≤w.slot ∧ 0<δ ∧ δ≤ε ∧
      Prize w C G B M v₀ 2 β η δ

theorem Rich.classify (cp:Supremum K) (h:Rich π A H d G B₀ M v₀ β η) :
    ∃m:Nat,m+3<B₀ ∧ ∀N:Nat,∃r:Nat,N≤r ∧
      ∀n:Nat,∀ε:K,0<ε→Offered π A H d G B₀ M v₀ β η r n m ε := by
  let t:=Germ.free
  let best (r m:Nat):=m+3<B₀ ∧ ∀n:Nat,∀ε:K,0<ε→Offered π A H d G B₀ M v₀ β η r n m ε
  have step (N:Nat) : ∃r, N≤r ∧ ∃m∈List.range B₀,best r m := by
    obtain ⟨r,w,p⟩:=h N
    have initial (n:Nat) : ∃m∈List.range B₀,m+3<B₀ ∧
        Offered π A H d G B₀ M v₀ β η r n m (tiny K n) := by
      obtain ⟨u,C,δ,a,b,l,j,k⟩:=p n _ (tiny_pos K n)
      have f:=k.hi
      have g:=k.lo
      exact ⟨stamp_value B₀ β η δ u.x C-3,List.mem_range.mpr (by omega),
        by omega,u,C,δ,a,b,l,j,k,by omega⟩
    obtain ⟨m,v,i⟩:=t.some _ _ (t.all initial)
    obtain ⟨_,y,_⟩:=Ultra.exists_at i
    refine ⟨r,w,m,v,y,?_⟩
    intro n ε pe
    obtain ⟨_,⟨_,u,C,δ,a,b,l,j,k,f⟩,n',q⟩:= Ultra.exists_at
      (t.both i (t.both (t.tails (P:=fun j=>n≤j) ⟨n,fun _ z=>z⟩) (tiny_follows cp ε pe)))
    have g:=q.2
    exact ⟨u,C,δ,a,Nat.le_trans n' b,l,by grind only,k,f⟩
  let r:=fun n=>choose (step n)
  have a (n:Nat):=choose_spec (step n)
  obtain ⟨m,_,z⟩:=t.some (List.range B₀) (fun n m=>best (r n) m) (t.all (fun n=>(a n).2))
  obtain ⟨_,l,_⟩:=Ultra.exists_at z
  refine ⟨m,l,?_⟩
  intro N
  obtain ⟨n,b,w⟩:=Ultra.exists_at (t.both z (t.tails (P:=fun j=>N≤j) ⟨N,fun _ a=>a⟩))
  exact ⟨_,Nat.le_trans w (a n).1,b.2⟩

/-- Each inner trial is itself a real sheet with the same ambient
index support and a bounded integer bill for its entire family. -/
def Ticket (π:Motion.Beacon.Sample V K) (A H d G B M v₀ m:Nat) (β η γ:K)
    (j:Nat) (b:Ridgeway V K) (C:Piece V) (Z₃:V→Fin (m+3)→K) : Prop :=
  ∃w:Runway π A H d d,∃δ:K,j≤w.side ∧ j≤w.slot ∧ 0<δ ∧ δ≤tiny K j ∧ w.site=b ∧
    Prize w C G B M v₀ 2 β η δ ∧ stamp_value B β η δ w.x C=m+3 ∧
    Braced A m b C Z₃ β γ δ

theorem Rich.sample (cp:Supremum K) (h:Rich π A H d G B₀ M v₀ β η)
    (ap:0<A) (ep:0<η) (bp:0<β) (cap:(A:K)+1≤β) :
    ∃m:Nat,∃γ:K,0<γ ∧
    ∃tests:Nat→Trial V K A (m+3) β γ,
    ∀j n:Nat,let b:=tests j
    Ticket π A H d G B₀ M v₀ m β η γ j (b.line n) (b.piece n) (b.Z n) := by
  obtain ⟨m,_,p⟩:=h.classify cp
  obtain ⟨γ,g,sel⟩:=brace V m A ep bp cap
  let t:=Germ.free
  refine ⟨m,γ,g,?_⟩
  refine Classical.axiomOfChoice (r:=fun j (b:Trial V K A (m+3) β γ)=>∀n:Nat,
    Ticket π A H d G B₀ M v₀ m β η γ j (b.line n) (b.piece n) (b.Z n)) ?_
  intro j
  obtain ⟨r,rp,u⟩:=p (j+G*G+1)
  have d₁:G*G<r:=by omega
  have all (n:Nat):=u (j+n) _ (tiny_pos K (j+n))
  let v:=fun n=>choose (all n)
  let c:=fun n=>choose (choose_spec (all n))
  let l:=fun n=>choose (choose_spec (choose_spec (all n)))
  have slots (n:Nat) : (v n).side=r ∧ j+n≤(v n).slot ∧
      0<l n ∧ l n≤tiny K (j+n) ∧ Prize (v n) (c n) G B₀ M v₀ 2 β η (l n) ∧
      stamp_value B₀ β η (l n) (v n).x (c n)=m+3 :=
    choose_spec (choose_spec (choose_spec (all n)))
  have native (n:Nat) : Native A H (G*G) d r (v n).site (c n):=by
    have z:=(slots n).2.2.2.2.1.site
    rw [(slots n).1] at z
    exact z
  obtain ⟨φ,q,frozen⟩:=shutter cp t ap d₁ native
  have e (n:Nat):∃M,Braced A m (v n).site (c n) M β γ (l n):=by
    obtain ⟨_,_,l₀,_,_,eq⟩:=slots n
    apply sel (B:=B₀) ((native n).ready ap d₁).2.2 l₀
    have spec:=(stamp_spec B₀ β η (l n) (v n).x (c n)).1
    rw [eq] at spec
    exact spec
  let Z:=fun n=>choose (e n)
  have c₁ (n:Nat):Braced A m (v n).site (c n) (Z n) β γ (l n):=choose_spec (e n)
  have wet:Damp t c (fun n=>(v n).x) Z β γ:=by
    apply Braced.damp (f:=fun n=>(v n).site) (A:=A)
    intro ε pe
    obtain ⟨k,w⟩:=Sundial.arch cp ε⁻¹
    apply t.tails
    refine ⟨k,?_⟩
    intro n w'
    have a:=cast_le (K:=K) (Nat.le_trans w' (show n≤j+n by omega))
    have b:ε⁻¹<((j+n+1:Nat):K):=by rw [Semiring.natCast_succ];grind only
    exact (c₁ n).weaken (Std.le_trans (slots n).2.2.2.1 (Std.le_of_lt (Meridian.invsmall pe b)))
  refine ⟨⟨t,fun n=>(v n).site,c,φ,q,Z,frozen,wet⟩,?_⟩
  intro n
  obtain ⟨a,b,z,w,p,q⟩:=slots n
  have weak:tiny K (j+n)≤tiny K j:=by
    rcases Nat.eq_or_lt_of_le (show j≤j+n by omega) with eq|lt
    · rw [←eq];exact Std.le_refl _
    have y:=tiny_pos K j
    exact Std.le_of_lt (Meridian.invsmall y (by
      have bound:=cast_le (K:=K) (show j+1≤j+n by omega)
      unfold tiny
      rw [Field.inv_inv,Semiring.natCast_succ (j+n)]
      grind only))
  exact ⟨v n,l n,by omega,by omega,z,Std.le_trans w weak,
    rfl,p,q,c₁ n⟩

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.brace
#print axioms Aperture101.Burst.Meter.Rich.classify
#print axioms Aperture101.Burst.Meter.Rich.sample