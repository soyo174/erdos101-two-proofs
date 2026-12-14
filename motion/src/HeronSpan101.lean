import PipitDouble101
import ApertureDeck101
namespace Array101.Heron
open Array101.Wave Array101.Bird
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
open Aperture101.Motion
open Aperture101.Trace Aperture101.Drift Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K]
  {s : List V} {t l : List (Quad V)} {a b c : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
  {e f:Quad V} {i j:Role} {p q r:V}
  {S:K→Prop} {D P:Pen K}


def bar (d:Nat):= 2*Moss.fee (12*d)+1

def shared (t:List (Quad V)) (a b c:Quad V→V) (e:Quad V) (r:V):Prop:=
  ∃f∈t,∃g∈t,a e=a f ∧ b e=b g ∧ c f=r ∧ c g=r ∧ f≠g

theorem pin_pairs (r:Sail.Ready s t a b c) (ss:s.Nodup) (dp:0<d)
    (den:s.length^2≤d*t.length) (sz:2*Moss.fee (12*d)<s.length):
    ∃e∈t,s.length≤bar d*count s (shared t a b c e):=by
  let g:=Moss.graph t a b
  let h:=Moss.graph t a c
  let m:=Moss.graph t b c
  let f (p:V×V) (i:V):=Moss.both g h m p.1 (p.2,i)
  have u:Moss.billable s t a b c=total (box s s) (fun p=>count s (f p)):=by
    rw [Moss.in_box];unfold Moss.billable Moss.tri
    apply Moss.agree
    intro x _
    rw [Moss.row_count]
  have p:=Moss.plenty r ss (by omega) dp den
  rw [u] at p
  apply Classical.byContradiction; intro no
  let z:=Moss.fee (12*d)
  have bound:∀p∈box s s,2*z*count s (f p)≤s.length+2*z:=by
    rintro ⟨x,y⟩ _
    by_cases e:g (x,y)
    · obtain ⟨e,j,ex,ey⟩:=e
      have cap:count s (f (x,y))≤count s (shared t a b c e)+1:=by
        have n:(select s (f (x,y))).Nodup:=ss.sublist List.filter_sublist
        refine n.length_le_of_subset (l₂:=c e::select s (shared t a b c e)) ?_
        intro v hv
        obtain ⟨_,⟨e₁,h₁,l₁,m₁⟩,e₂,h₂,l₂,m₂⟩:=
          (show g (x,y) ∧ h (x,v) ∧ m (y,v) from (select_in hv).2)
        by_cases a₀:e₁=e₂
        · subst e₂
          have y₀:=r.ab e₁ h₁ e j (l₁.trans ex.symm) (l₂.trans ey.symm)
          exact List.mem_cons.mpr (.inl (m₁.symm.trans (congrArg c y₀)))
        exact List.mem_cons.mpr (.inr (selected.mpr ⟨(select_in hv).1,
          e₁,h₁,e₂,h₂,ex.trans l₁.symm,ey.trans l₂.symm,m₁,m₂,a₀⟩))
      have q:=Nat.le_of_not_ge (fun a=>no ⟨e,j,a⟩)
      have ef:=Nat.mul_le_mul_left (2*z) cap
      change (2*z+1)*_≤_ at q
      rw [Nat.add_mul,Nat.one_mul] at q
      rw [Nat.mul_add,Nat.mul_one] at ef
      omega
    have empty:select s (f (x,y))=[]:=by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv;exact e ((select_in hv).2.1)
    rw [show count s (f (x,y))=0 by exact congrArg List.length empty,Nat.mul_zero]
    exact Nat.zero_le _
  have m₀:=total_le _ _ _ bound
  rw [total_const,box_length] at m₀
  change 2*z<s.length at sz
  change s.length^3≤z*_ at p
  have hu:=Nat.mul_lt_mul_of_pos_left
    (show s.length+2*z<2*s.length by omega) (Nat.mul_pos (show 0<s.length by omega) (show 0<s.length by omega))
  grind

end
end Array101.Heron

#print axioms Array101.Heron.pin_pairs