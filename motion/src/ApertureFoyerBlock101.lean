import ApertureFoyerBalance101
/- The fixed half-unit obstruction holds against every triple of approximate lifts, without any cap on their coefficients or sizes. -/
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

open Array101.Harp (dot dot_linear Linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

variable {ss:Nat→List V} {tt:Nat→List (Quad V)} {XX YY:Nat→V→K}
  {WW:Nat→Quad V→K×K} {MM:Nat→V→Fin m→K} {rr₁:Nat→Mode V K}

open Array101.Ripple (Soft Near)
variable {XX' YY':Nat→V→K} {WW':Nat→Quad V→K×K}
  {U₁ U₂ V₁ V₂ Z₁ Z₂:V→K} {A₀ B₀ C₀ D₀:K} {w₁:Quad V→K×K}

variable {a₁:Fin m→K} {a₂:Fin (m+1)→K}

variable {η η' γ:K} {M' : V→Fin m→K}
open Net (rad_box)
open Beacon (rename renamed)
open Aperture101.Burst.Meter (Gauge)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Y₀:I→K} {W₁ W₀:Quad I→K×K}

open Meridian (tiny tiny_pos tiny_after)
variable {B:K}

open Array101.Wave (Strong link singlemem budget count_sub)
open Array101.Hol (count select_in)
open Array101.Hol.Physical (sides)
open Array101
open CapVal101 (attends)
variable {d₁ b₁:Nat}

def Courtyard (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX YY:Nat→V→K) (WW:Nat→Quad V→K×K) (R:K) (d:Nat):Prop:=
  A.p (fun n=>Raw (ss n) (tt n) (XX n) (YY n) (WW n) R ∧
    Strong (ss n) (tt n) d ∧ 2≤(ss n).length ∧
    ∀i∈ss n,Box (R+1) (YY n i))

structure Block (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX YY:Nat→V→K) (WW:Nat→Quad V→K×K) (rr:Nat→Mode V K) (θ ε:K):Prop where
  half:θ+θ=1
  size:A.p (fun n=>Size (ss n) (rr n) 2)
  near:Flicker A ss tt XX WW rr
  pos:0<ε
  fail:A.p (fun n=>¬Loose (ss n) (tt n) (XX n) (YY n) (rr n) ε θ)

theorem Rift.block (p:Rift A ss tt XX YY WW rr₁ θ)
    (u:Courtyard A ss tt XX YY WW R d₁):
    ∃ε:K,Block A ss tt XX YY WW rr₁ θ ε:=by
  have h:0≤R:=by
    obtain ⟨i,q,_,n,_⟩:=Ultra.exists_at u
    obtain ⟨p,j⟩:=List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
      (show 0<(ss i).length by omega))
    have:=q.bx _ j;unfold Box at *;grind
  have c:=Std.le_trans (spread_nonneg d₁ h) (charge d₁ h)
  obtain ⟨δ,dp,v⟩:=p.breach _ c
  obtain ⟨ε,ep,k,l⟩:=small_fee dp
  refine ⟨ε,p.half,p.size,p.near,ep,?_⟩
  apply A.more (A.both u (A.both p.size v))
  rintro n ⟨⟨q,j,b,r⟩,z,a⟩ g
  apply a
  obtain ⟨f,g,x,⟨i,_,i₀⟩,⟨w,_,w₀⟩,⟨y,_,y₀⟩,v⟩:=
    balance q j b r z p.half (show ε≤1 by grind) g
  have eh:ε≤δ:=by grind
  exact ⟨f,g,x,⟨i,_,i₀.widen eh⟩,⟨w,_,w₀.widen eh⟩,⟨y,_,y₀.widen eh⟩,v⟩

theorem blockage (cp:Supremum K) (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:Pillars A ss tt XX MM C η) (b:¬Thick A ss tt XX' (m+1))
    (u:Courtyard A ss tt XX' YY' WW' B d₁)
    (no:¬A.p (fun n=>Full (tt n) (XX n) (YY n) (WW n) ∧ depth (ss n) (tt n) (XX n)=m)):
    ∃rr:Nat→Mode V K,∃θ ε:K,Block A ss tt XX' YY' WW' rr θ ε ∧
      A.p (fun n=>Fits (tt n) (XX n) (WW n) (rr n) ∧
        (∀h Z,Rep (tt n) (XX n) (XX n) (YY n) h Z→
          ¬Size (ss n) (reset (rr n) h 1) 1) ∧
        ¬Opens (ss n) (MM n) (XX n) (YY n) (rr n) 1):=by
  obtain ⟨r,θ,l,y⟩:=rift cp q p b no
  obtain ⟨ε,h⟩:=l.block u
  exact ⟨r,θ,ε,h,y⟩

def Unblocked (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX YY:Nat→V→K) (WW:Nat→Quad V→K×K):Prop:=
  ∀rr θ ε,¬Block A ss tt XX YY WW rr θ ε

theorem Unwinds.unblocked (u:Unwinds A ss tt XX YY WW):Unblocked A ss tt XX YY WW:=by
  intro rr θ ε b
  obtain ⟨f,g,z,q,w,h,k⟩:=u _ b.near
  have v:=A.both (q.2 _ b.pos) (A.both (w.2 _ b.pos) (h.2 _ b.pos))
  obtain ⟨n,j,⟨a,c,d⟩,y⟩:=Ultra.exists_at
    (A.both b.fail (A.both v (k θ (by have:=b.half;grind))))
  exact j ⟨_,_,_,a,c,d,y⟩

theorem local_rigid (cp:Supremum K) (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:Pillars A ss tt XX MM C η) (b:¬Thick A ss tt XX' (m+1))
    (u:Courtyard A ss tt XX' YY' WW' B d₁) (l:Unblocked A ss tt XX' YY' WW'):
    A.p (fun n=>Full (tt n) (XX n) (YY n) (WW n) ∧ depth (ss n) (tt n) (XX n)=m):=by
  apply Classical.byContradiction
  intro no
  obtain ⟨r,θ,ε,w,_⟩:=blockage cp q p b u no
  exact l r θ ε w

end Foyer
end
end Aperture101.Motion
