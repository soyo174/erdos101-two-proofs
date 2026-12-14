import PaletteGauge101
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

variable {J₀:Nat} {hot:Piece V→Prop}

open Array101
open Array101.Reed (Height low diff product linked lift_y tall gain crossLift room)
open Array101.Wave (Lift Normed z_link)
open Array101.Hol (yes total_plus total_mono count_total)
open Array101.Abel (selected)
open Meridian (role_distinct)
variable {U₁ V₁:V→K} {S₁:Quad V→K×K} {j₁:Role}

open Array101.Reed (altitude datum elevate)
variable {ss:Nat→List V} {tt:Nat→List (Quad V)}
  {YY₀:Nat→V→K} {WW₀:Nat→Quad V→K×K}
variable {coord₁ coord₂ coord₃:Nat→V→K} {ρ₁ ρ₂ ρ₃:V→K} {r₁:Mode V K}

def residue (x y:V→K) (r:Mode V K) (a b c:V→K):Mode V K:=
  ⟨fun i=>r.u i-(a i+x i*c i),fun i=>r.v i-(b i+y i*c i)⟩

theorem residue_near {S₂ S₃ S₄:Quad V→K×K}
    (g:Gauge s t x y Z R d₀ Y w)
    (r:Ripple.Near t x r₁.u r₁.v w S₁ δ)
    (a:Soft t x ρ₁ S₂ δ) (b:Soft t x ρ₂ S₃ δ) (c:Soft t x ρ₃ S₄ δ) :
    ∃S,Ripple.Near t x (residue x Y r₁ ρ₁ ρ₂ ρ₃).u (residue x Y r₁ ρ₁ ρ₂ ρ₃).v w S (4*δ):=by
  let f:=fun (e:Quad V) (j:(K×K)→K)=>
    j (S₁ e)-j (S₃ e)+(w e).1*j (S₂ e)-(w e).2*j (S₄ e)
  refine ⟨fun e=>(f e Prod.fst,f e Prod.snd),?_⟩
  intro e m i
  have u:=r _ m i
  have v:=b _ m i
  have h:=(g.bounded _ m).1.prod (a _ m i)
  have l:=(g.bounded _ m).2.prod (c _ m i)
  dsimp only [residue,f]
  rw [linked g.raw m i]
  unfold Box at *
  grind only

theorem residue_flicker (rp:1≤R)
    (q:α.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (p₀ n) (YY n) (WW n)))
    (r:Flicker α ss tt XX WW wave)
    (a:Faint α ss tt XX coord₁) (b:Faint α ss tt XX coord₂) (c:Faint α ss tt XX coord₃) :
    Flicker α ss tt XX WW
      (fun n=>residue (XX n) (YY n) (wave n) (coord₁ n) (coord₂ n) (coord₃ n)):=by
  obtain ⟨⟨A₁,i₁,b₁⟩,a⟩:=a
  obtain ⟨⟨A₂,i₂,b₂⟩,b⟩:=b
  obtain ⟨⟨A₃,i₃,b₃⟩,c⟩:=c
  obtain ⟨⟨E,e,o⟩,r⟩:=r
  have pm:=OrderedRing.mul_nonneg (show 0≤R by grind only) i₃
  constructor
  · refine ⟨E+A₁+A₂+(R+1)*A₃,by grind only,?_⟩
    apply α.more (α.both q (α.both o (α.both b₁ (α.both b₂ b₃))))
    rintro n ⟨g,q,a,b,c⟩ i m
    obtain ⟨t,u⟩:=q _ m
    have x:=(g.raw.bx _ m).prod (c _ m)
    have y:=(g.height _ m).prod (c _ m)
    have aa:=a _ m
    have bb:=b _ m
    dsimp only [residue]
    unfold Box at *
    grind only
  intro ε ep
  obtain ⟨δ,h,e⟩:=Aperture101.scale_down (show (0:K)<4 by grind only) ep
  apply α.more (α.both q (α.both (r _ h) (α.both (a _ h) (α.both (b _ h) (c _ h)))))
  rintro n ⟨g,⟨_,u⟩,⟨_,v⟩,⟨_,z⟩,_,f⟩
  rw [←e,show δ*4=4*δ by grind only]
  exact residue_near (r₁:=wave n) g u v z f

/-- Contrapositive in analytically convenient form: in a
non-expanding chart there is a single bounded infinitesimal motion
for which no triple of soft columns fits even one role on a positive
fraction of marks. -/
def Remote (α:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX YY:Nat→V→K) (wave:Nat→Mode V K):Prop:=
  ∀a b c:Nat→V→K, Faint α ss tt XX a→Faint α ss tt XX b→Faint α ss tt XX c→
    ¬Contact α ss tt (fun n=>residue (XX n) (YY n) (wave n) (a n) (b n) (c n))

theorem remote_motion
    (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:1≤R) (dp:0<d)
    (q:α.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (p₀ n) (YY n) (WW n)))
    (g:α.p (fun n=>Strong (ss n) (tt n) d)) (l:∀N:Nat,α.p (fun n=>N≤(ss n).length))
    (no:¬Unwinds α ss tt XX YY WW) :
    ∃wave,Flicker α ss tt XX WW wave ∧ Remote α ss tt XX YY wave:=by
  apply Classical.byContradiction
  intro not
  apply no
  intro r z
  have fail:¬Remote α ss tt XX YY r:=fun h=>not ⟨r,z,h⟩
  apply Classical.byContradiction
  intro miss
  apply fail
  intro a b c p t u h
  exact miss ⟨a,b,c,p,t,u,h.zero law cg bar cp rp dp q g l (residue_flicker rp q z p t u)⟩

theorem faint_join (u:Faint α ss tt XX coord₁) (v:Faint α ss tt XX coord₂) (c:K) :
    Faint α ss tt XX (fun n i=>coord₁ n i*c+coord₂ n i) := by
  obtain ⟨⟨M,p,k⟩,u⟩:=u
  obtain ⟨⟨N,q,l⟩,v⟩:=v
  have cp:=mag_nonneg c
  constructor
  · refine ⟨M*rad c+N,by have:=OrderedRing.mul_nonneg p cp;grind only,?_⟩
    apply α.more (α.both k l)
    intro n z i m
    exact (rad_box _ _).mp (Reed.plus (product ((rad_box _ _).mpr (z.1 _ m))
      (Std.le_refl _)) ((rad_box _ _).mpr (z.2 _ m)))
  intro ε ep
  obtain ⟨δ,p,h⟩:=Aperture101.scale_down (show 0<rad c+1 by grind only) ep
  apply α.more (α.both (u _ p) (v _ p))
  rintro n ⟨⟨_,z⟩,_,o⟩
  have q:=(z.smul c).add o
  rw [show rad c*δ+δ=ε by grind only] at q
  exact ⟨_,fun e m j=>by
    dsimp only
    rw [show coord₁ n (name j e)*c=c*coord₁ n (name j e) by grind only]
    exact q e m j⟩

theorem faint_sum (u:∀j,Faint α ss tt XX (fun n i=>Z₀ n i j)) (c:Fin m→K)
    (l:List (Fin m)) :
    Faint α ss tt XX (fun n i=>Variation.tot l (fun j=>Z₀ n i j*c j)) := by
  induction l with
  | nil=>
    simp only [Variation.tot,List.map_nil,List.sum_nil]
    refine ⟨⟨0,Std.le_refl _,α.all (fun _ _ _=>by unfold Box;grind only)⟩,?_⟩
    intro ε pe
    exact α.all (fun _=>⟨fun _=>(0,0),fun _ _ _=>by unfold Box;grind only⟩)
  | cons i l ih=>
    simp only [Variation.tc]
    exact faint_join (u i) ih (c i)

theorem faint_dot (u:∀j,Faint α ss tt XX (fun n i=>Z₀ n i j)) (c:Fin m→K) :
    Faint α ss tt XX (fun n i=>dot (Z₀ n i) c) :=
  faint_sum u c (List.finRange m)

theorem Remote.elim (u:Remote α ss tt XX YY wave)
    (v:∀j,Faint α ss tt XX (fun n i=>Z₀ n i j))
    (a b c:Fin m→K) :
    ¬Contact α ss tt (fun n=>residue (XX n) (YY n) (wave n)
      (fun i=>dot (Z₀ n i) a) (fun i=>dot (Z₀ n i) b) (fun i=>dot (Z₀ n i) c)) :=
  u _ _ _ (faint_dot v a) (faint_dot v b) (faint_dot v c)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.residue_near
#print axioms Aperture101.Burst.Meter.residue_flicker
#print axioms Aperture101.Burst.Meter.remote_motion
#print axioms Aperture101.Burst.Meter.faint_join
#print axioms Aperture101.Burst.Meter.faint_dot
#print axioms Aperture101.Burst.Meter.Remote.elim