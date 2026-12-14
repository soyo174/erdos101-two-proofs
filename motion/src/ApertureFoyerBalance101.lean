import ApertureFoyerBend101
/- Remove all coefficient bounds in the decomposition test by subtracting one vertical gauge constant. -/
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

def Loose (s:List V) (t:List (Quad V)) (X Y:V→K)
    (r:Mode V K) (ε θ:K):Prop:=
  ∃f g z:V→K, (∃S,Soft t X f S ε) ∧ (∃S,Soft t X g S ε) ∧ (∃S,Soft t X z S ε) ∧
  ∀i∈s,Box θ (r.u i-(f i+X i*z i)) ∧ Box θ (r.v i-(g i+Y i*z i))

theorem Loose.more (h:Loose s t X Y r ε θ) (d:ε≤δ):Loose s t X Y r δ θ:=by
  obtain ⟨f,g,z,⟨_,u⟩,⟨_,v⟩,⟨_,w⟩,b⟩:=h
  exact ⟨f,g,z,⟨_,u.widen d⟩,⟨_,v.widen d⟩,⟨_,w.widen d⟩,b⟩

def fee (d:Nat) (R:K):K:=spread_cap d (row_fee R)*(R+1)+3

theorem spread_nonneg (d:Nat) (l:0≤R):0≤spread_cap d (row_fee R):=by
  have:=OrderedRing.mul_nonneg (show 0≤4*(R+4) by grind) l
  have k:0≤row_fee R:=by unfold row_fee;grind
  apply Std.le_trans _ (pace_mono k (Nat.zero_le _))
  exact k

theorem charge (d:Nat) (l:0≤R):spread_cap d (row_fee R)≤fee d R:=by
  have:=OrderedRing.mul_nonneg (spread_nonneg d l) l
  unfold fee
  grind

theorem balance (q:Raw s t X Y W R) (j:Strong s t d₁) (n:2≤s.length)
    (h:∀i∈s,Box (R+1) (Y i)) (v:Size s r 2) (y:θ+θ=1) (sm:ε≤1)
    (l:Loose s t X Y r ε θ):Deflated s t X Y r (fee d₁ R) ε θ:=by
  obtain ⟨f,g,z,⟨U,a⟩,⟨V₀,b⟩,⟨T,w⟩,k⟩:=l
  obtain ⟨p,m⟩:=List.exists_mem_of_ne_nil s (List.ne_nil_of_length_pos (by omega))
  have rp:0≤R:=by have:=q.bx _ m;unfold Box at *;grind
  have nz:0≤row_fee R:=by
    have:=OrderedRing.mul_nonneg (show 0≤4*(R+4) by grind) rp
    unfold row_fee;grind
  have osc:=row_control q v y sm a w (fun i u=>(k i u).1)
  have c:=fun i u=>spread_all q j n nz m (q:=i) u osc
  refine ⟨fun i=>f i+X i*z p,fun i=>g i+Y i*z p,fun i=>z i-z p,⟨?_,?_⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i u
    have e:=q.bx _ u
    have t:Box (R+1) (X i):=by unfold Box at *;grind
    have o:=(c i u).prod t
    have:= (v i u).1
    have d:= (k i u).1
    unfold fee
    unfold Box at *
    grind only
  · refine ⟨fun e=>((U e).1+z p,(U e).2),?_⟩
    intro e u i
    have:=a _ u i
    dsimp only
    unfold Box at *
    grind only
  · intro i u
    have o:=(c i u).prod (h i u)
    have:= (v i u).2
    have d:= (k i u).2
    unfold fee
    unfold Box at *
    grind only
  · refine ⟨fun e=>((V₀ e).1+(W e).1*z p,(V₀ e).2+(W e).2*z p),?_⟩
    intro e u i
    have r:=q.sh _ u _ (Meridian.chosen i e)
    have d:=b _ u i
    dsimp only
    rw [r]
    unfold Box at *
    grind only
  · intro i u
    have o:=c i u
    have:=charge d₁ rp
    unfold Box at *
    grind
  · refine ⟨fun e=>((T e).1,(T e).2-z p),?_⟩
    intro e u i
    have:=w _ u i
    dsimp only
    unfold Box at *
    grind only
  intro i u
  have:=k _ u
  dsimp only
  unfold Box at *
  grind only

end Foyer
end
end Aperture101.Motion
