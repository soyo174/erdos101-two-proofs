import PalettePay101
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

variable {ws:Nat→Runway π A H Q H₀} {tick₀:Nat→Piece V→Nat}
  {duty:K→Nat→Piece V→Piece V→Prop}

/-- The only motion hypothesis required by the ledger argument:
one extra unit may be charged on a bad sheet at all sufficiently
large fixed mesh sizes. No lower bound on the *number* of such
sheets is required. -/
def Extra (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀{π:Motion.Beacon.Sample V K} {A H Q H₀ G B M v₀ v m:Nat} {β η:K}
   {α:Ultra} {ws:Nat→Runway π A H Q H₀} {c:Nat→Piece V},
    0<Q→0<H₀→0<β→0<η→3≤m→Gallery α ws c G B M v₀ v m β η→
    ∀p:Nat→K,∀Y:Nat→V→K,∀W:Nat→Quad V→K×K,
    α.p (fun i=>let w:=ws i;let b:=c i;
      Gauge b.1 b.2 w.x w.y w.Z (A:K) (p i) (Y i) (W i))→
    ¬Thick α (fun i=>(c i).1) (fun i=>(c i).2) (fun i=>(ws i).x) (m+1)→
    ¬Unwinds α (fun i=>(c i).1) (fun i=>(c i).2) (fun i=>(ws i).x) Y W→
    ∀d:Nat,0<d→Exchange α ws d B (raised ws c) (FlatFee V K)

def Own (A m:Nat) (x y:V→K) (Z:Quad V→K×K) (M:V→Fin (m+3)→K)
    (b:Piece V) (γ:K):Prop :=
  ∃d Y W,Gauge b.1 b.2 x y Z (A:K) d Y W ∧ Reserved m M Y x b.1 γ

def Req (ws:Nat→Runway π A H Q H₀) (c:Nat→Piece V) (Z₃:Nat→V→Fin (m+3)→K)
    (γ:K) (n:Nat) (a b:Piece V) : Prop :=
  a=c n→Own A m (ws n).x (ws n).y (ws n).Z (Z₃ n) b γ

def Design (α:Ultra) (ws:Nat→Runway π A H Q H₀) (c:Nat→Piece V)
    (Z₃:Nat→V→Fin (m+3)→K) (β γ:K) :=
  ∀ε:K,0<ε→α.p (fun i=>Braced A m (ws i).site (c i) (Z₃ i) β γ ε)

def Preserve (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀{π:Motion.Beacon.Sample V K} {A H Q H₀ B m:Nat} {β η γ:K}
   {α:Ultra} {ws:Nat→Runway π A H Q H₀} {c:Nat→Piece V} {Z₃:Nat→V→Fin (m+3)→K},
    0<Q→0<H₀→0<β→0<η→0<γ→Growing α ws→Issued α ws B β η→
    (∀n,c n∈(ws n).F)→Design α ws c Z₃ β γ→
    ∀d:Nat,0<d→Exchange α ws d B (ordinary ws) (Req ws c Z₃)

theorem Gallery.clear (h:Gallery α ws c₀ G B₀ M v₀ v m β η)
    (cp:Supremum K) (u:Extra V K) (lid:Lid π A H B₀ M v₀) (speed:(v+3)*(G*G)<M)
    (a:0<Q) (b:0<H₀) (p:0<β) (q:0<η) (l:3≤m)
    (g:α.p (fun n=>Gauge (c₀ n).1 (c₀ n).2 (ws n).x (ws n).y (ws n).Z (A:K)
      (p₀ n) (YY n) (WW n))) :
    Unwinds α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) YY WW := by
  apply Classical.byContradiction
  have u₁:= (h.winning cp).press lid (Nat.le_trans
    (Nat.mul_le_mul_right _ (show v+1≤v+3 by omega)) (Nat.le_of_lt speed)) a b p q
  exact fun z=>h.reject lid speed (u a b p q l h _ _ _ g (u₁.blocks cp) z)

theorem Gallery.resolve (h:Gallery α ws c₀ G B₀ M v₀ v (m+3) β η)
    (cp:Supremum K) (u:Extra V K) (lid:Lid π A H B₀ M v₀) (speed:(v+3)*(G*G)<M)
    (a:0<Q) (b:0<H₀) (p:0<β) (q:0<η) (k:0<γ)
    (g:∀n,Own A m (ws n).x (ws n).y (ws n).Z (Z₃ n) (c₀ n) γ)
    (same:∀n,(f n).x=(ws n).x ∧ (f n).y=(ws n).y ∧ (f n).Z=(ws n).Z) :
    Readout A m f c₀ Z₃ := by
  have u₁:= (h.winning cp).press lid (Nat.le_trans
    (Nat.mul_le_mul_right _ (show v+1≤v+3 by omega)) (Nat.le_of_lt speed)) a b p q
  have eq:(fun n=>(f n).x)=(fun n=>(ws n).x):=funext (fun n=>(same n).1)
  have pe:Pressure π α (fun n=>(f n).x) c₀ (m+3):=by rw [eq];exact u₁
  let y:=fun n=>choose (choose_spec (g n))
  let w:=fun n=>choose (choose_spec (choose_spec (g n)))
  have z (n:Nat):Gauge (c₀ n).1 (c₀ n).2 (ws n).x (ws n).y (ws n).Z (A:K)
      (choose (g n)) (y n) (w n) ∧ Reserved m (Z₃ n) (y n) (ws n).x (c₀ n).1 γ :=
    choose_spec (choose_spec (choose_spec (g n)))
  apply pe.readout cp k (p₀:=fun n=>choose (g n)) (YY:=y) (WW:=w)
  · exact α.all fun n=>by rw [(same n).1,(same n).2.1,(same n).2.2];exact z n
  rw [eq]
  exact h.clear cp u lid speed a b p q (by omega) (α.all fun n=>(z n).1)

variable {idx:Nat→Nat}

theorem tickets {tests:Nat→Trial V K A (m+3) β γ}
    (t:∀n:Nat, let q:=tests n
      Ticket π A H d G B₀ M v₀ m β η γ n (q.line (idx n)) (q.piece (idx n)) (q.Z (idx n)))
    (cp:Supremum K) (α:Ultra) :
    ∃ws:Nat→Runway π A H d d,
      (∀n,(ws n).site=(tests n).line (idx n)) ∧
      Gallery α ws (fun n=>(tests n).piece (idx n)) G B₀ M v₀ 2 (m+3) β η ∧
      Design α ws (fun n=>(tests n).piece (idx n)) (fun n=>(tests n).Z (idx n)) β γ := by
  let w:=fun n=>choose (t n)
  let z:=fun n=>choose (choose_spec (t n))
  have g (n:Nat):=
    choose_spec (choose_spec (t n))
  have eq (n:Nat):(w n).site=(tests n).line (idx n):=(g n).2.2.2.2.1
  refine ⟨w,eq,⟨?_,?_⟩,?_⟩
  · intro n
    apply α.tails
    exact ⟨n,fun j p=>⟨Nat.le_trans p (g j).1,Nat.le_trans p (g j).2.1⟩⟩
  · intro n
    obtain ⟨_,_,a,b,_,c,e,_⟩:=g n
    exact ⟨z n,a,b,c,e⟩
  intro ε pe
  apply α.more (tiny_follows cp ε pe)
  intro n p
  obtain ⟨_,_,_,b,_,_,_,c⟩:=g n
  rw [eq]
  exact c.weaken (Std.le_trans b (by have:=p.2;grind only))

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Policy.fast (u:Policy π A H G cost throttle B₀ M v₀ Δ) :
    (2+3)*(G*G)<M :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add_right u.pos 3)
    (Nat.mul_le_mul u.later u.later)) u.boost

theorem Policy.optimal {tests:Nat→Trial V K A (m+3) β γ}
    {X₁ Y₁:Nat→Nat→K} {W₁:Nat→Quad Nat→K×K}
    (u:Policy π A H G cost throttle B₀ M v₀ Δ)
    (cp:Supremum K) (x:Extra V K)
    (t:∀n:Nat, let q:=tests n
      Ticket π A H d G B₀ M v₀ m β η γ n (q.line (idx n)) (q.piece (idx n)) (q.Z (idx n)))
    (q:0<d) (p:0<β) (e:0<η)
    (sel:Selected tests α idx X₁ Y₁ W₁) :
    Optimal tests α X₁ Y₁ W₁ := by
  obtain ⟨ws,eq,h,_⟩:=tickets t cp α
  apply sel.pressurized (π:=π) cp
  · have z:(fun n=>((tests n).line (idx n)).x)=(fun n=>(ws n).x):=
      funext fun n=>by rw [←eq];rfl
    rw [z]
    exact (h.winning cp).press u.reserve.limit (u.slack u.pos u.later) q q p e
  apply sel.unwinds
  intro p₀ Y W g
  have z:(fun n=>((tests n).line (idx n)).x)=(fun n=>(ws n).x):=
    funext fun n=>by rw [←eq];rfl
  rw [z]
  apply h.clear (p₀:=p₀) cp x u.reserve.limit u.fast q q p e (by omega)
  exact α.more g (fun n y=>by dsimp only at y;rw [←eq n] at y;exact y)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Gallery.resolve
#print axioms Aperture101.Burst.Meter.Policy.optimal