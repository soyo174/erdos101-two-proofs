import ApertureBeamRibbon101
/- Delete every possible finite-ticket row before the second extraction; no disjoint second cover required. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Chime (Echoes unlock)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R:K} {d₀:Nat}

open Array101.Palette (RankGrid)
open Array101.Palette.Scale (Orchard rate)
open Aperture101.Burst.Meter (Boards)
open Array101.Palette.Scale (zeta stars)


open Net (rad)
variable {c₀:K}

variable {J J₁ J₂:KeysOf l} {v₁:Dial (Home l)}

open CapViewAD101 (point)
open CapVal101 (XYZ wedge)

open Array101.Hol (count select select_in)

def shade (r:List K):List (K×K):=(0::r).flatMap fun v=>(0::r).map fun w=>(v,w)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Ticket.shade (p:Ticket X Z r e):label X Z e∈Beacon.shade r:=by
  have h (i j:Role):charge X Z (name .C e) (name i e) (name j e)∈(0::r):=by
    by_cases z:charge X Z (name .C e) (name i e) (name j e)=0
    · exact List.mem_cons.mpr (.inl z)
    exact List.mem_cons_of_mem _ (p _ _ _ z)
  exact List.mem_flatMap.mpr ⟨_,h .A .B,List.mem_map.mpr ⟨_,h .B .A,rfl⟩⟩

theorem all_colors (law:NoCode V K) (n:Nat) (np:0<n):∃N:Nat,
    ∀(L:List (K×K)) {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {R:K},
    Raw s t X Y W R→N<s.length→(∀p,Z p≠0)→
      (∀e∈t,label X Z e∈L)→n*t.length≤L.length*(s.length*s.length):=by
  obtain ⟨N,p⟩:=stripe law n np
  refine ⟨N,?_⟩
  intro L
  induction L with
  | nil =>
    intro s t X Y Z W R _ _ _ h
    have :t=[]:=List.eq_nil_iff_forall_not_mem.mpr (fun e k=>List.not_mem_nil (h e k))
    simp [this]
  | cons d L ih =>
    intro s t X Y Z W R r y z h
    let f:=fun e=>label X Z e=d
    have a:=p (d:=d) (rerow r (show (select t f).Sublist t from List.filter_sublist))
      y z (fun _ i=>(select_in i).2)
    have b:=ih (rerow r (show (select t (fun e=>¬f e)).Sublist t from List.filter_sublist))
      y z (fun e i=>(List.mem_cons.mp (h _ (select_in i).1)).resolve_left (select_in i).2)
    have j:(select t f).length+(select t (fun e=>¬f e)).length=t.length:=
      Array101.Abel.cntSplit t f
    rw [←j,Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add b (Nat.le_of_lt a)

theorem vacancy (law:NoCode V K) (r:List K) (d:Nat) (hd:0<d):∃N:Nat,
    ∀{s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {R:K},
    Raw s t X Y W R→N<s.length→s.length*s.length≤d*t.length→(∀p,Z p≠0)→
    ∃t₁:List (Quad V),t₁.Sublist t ∧ Raw s t₁ X Y W R ∧
        s.length*s.length≤2*d*t₁.length ∧ ∀e∈t₁,¬Ticket X Z r e:=by
  let L:=shade r
  obtain ⟨N,p⟩:=all_colors law ((L.length+1)*(2*d)) (Nat.mul_pos (by omega) (by omega))
  refine ⟨N,?_⟩
  intro s t X Y Z W R v m y z
  let f:=fun e=>label X Z e∈L
  let u:=select t f
  let g:=select t (fun e=>¬f e)
  have h:u.length+g.length=t.length:=Array101.Abel.cntSplit t f
  have b:=p L (rerow v (show u.Sublist t from List.filter_sublist)) m z
    (fun _ j=>(select_in j).2)
  have q:2*d*u.length≤s.length*s.length:=by
    rw [Nat.mul_assoc] at b
    apply Nat.le_of_mul_le_mul_left _ (show 0<L.length+1 by omega)
    exact Nat.le_trans b (Nat.mul_le_mul_right _ (by omega))
  refine ⟨g,List.filter_sublist,rerow v List.filter_sublist,?_,
    fun _ i k=>(select_in i).2 k.shade⟩
  rw [←h,Nat.mul_add] at y
  rw [Nat.mul_assoc] at q ⊢
  omega

end Beacon
end
end Aperture101.Motion
