import ApertureCeramic101
/- Convert the next scalar lift into a vertical motion. Reordering the polynomial moves the new coefficient pair into the motion slots. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

namespace Slurry
open Array101.Reed (wide grid tax tax_pos diam blank printed)
open Array101.Ripple (Soft)
open Burst (mag_mul)
variable {ℓ ℓ':List ι} {Y₂:V→ι→K} {σ₂ τ₂:Quad V→ι→K} {ϑ μ:K} {Γ:Nat}

def chart (q:Nat):List (Weft.Index q):=
  [.inl 0,.inl 1,.inl 2]++((([.inl 5,.inl 6]++(thread (List.finRange q)).map Sum.inr))++
    [.inl 4,.inl 3])

theorem chart_perm (q:Nat):(Weft.axes q).Perm (chart q):=by
  let x:Weft.Index q:=.inl 3
  let y:Weft.Index q:=.inl 4
  let Z:List (Weft.Index q):=[.inl 5,.inl 6]++(thread (List.finRange q)).map Sum.inr
  have f:([x,y]++Z).Perm (Z++[y,x]):=
    List.perm_append_comm.trans ((List.Perm.swap y x []).append_left Z)
  exact f.append_left [.inl 0,.inl 1,.inl 2]

theorem chart_len (q:Nat):(chart q).length=5+2*(q+1):=by
  rw [←(chart_perm q).length_eq,Weft.axes_len];omega

theorem rearrange (u:∃i∈ilist m (5+2*(q₀+1)),F i≠0):
    ∃G:ChartCoef K,(∃i∈ilist (Weft.grade q₀ m) (7+2*q₀),G i≠0) ∧
      ∀x:Weft.Index q₀→K,script (Weft.grade q₀ m) G (Weft.book x)=
        script m F ((chart q₀).map x):=by
  let l:List ((Weft.Index q₀→K)→K):=(chart q₀).map fun i=>fun x=>x i
  have d:l.length=7+2*q₀:=by simp only [l,List.length_map,chart_len];omega
  have z:Tint ((7+2*q₀)*(m*2)) (fun x:Weft.Index q₀→K=>script m F ((chart q₀).map x)):=by
    have v:=Mast.tint_list m F l (by
      intro f v
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp v
      exact (Tint.coord _).raise (by decide))
    rw [d] at v
    simpa only [l,List.map_map,Function.comp_def] using v
  obtain ⟨G,h⟩:=z.inked (Weft.axes_all q₀)
  refine ⟨G,?_,h⟩
  obtain ⟨x,p⟩:=ink_nonzero (n:=m) (f₄:=F)
    ((chart_perm q₀).nodup (Weft.axes_nd q₀)) (by rwa [chart_len])
  apply Classical.byContradiction
  intro no
  apply p
  change script m F ((chart q₀).map x)=0
  rw [←h]
  unfold ink
  apply script_zero
  rw [List.length_map,Weft.axes_len]
  exact fun i m=>Classical.byContradiction (fun e=>no ⟨i,m,e⟩)

def front {q:Nat} (σ τ:Quad V→Fin (q+1+1+1)→K) (e:Quad V):K×K:=
  (first σ e,first τ e)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem tail_axes (k:Nat) (X:V→K) (W:Quad V→K×K)
    (σ τ:Quad V→Fin (q₀+1+1+1)→K) (e:Quad V):
    (chart q₀).map (Weft.pack k X W (front σ τ) (rest σ) (rest τ) e)=
      long5 k X W σ τ e:=by
  simp only [chart,Weft.pack,extra,thread,rest,front,first,Sum.elim_inl,Sum.elim_inr,
    List.map_append,List.map_cons,List.map_nil,List.map_map,List.map_reverse,List.map_flatMap,
    long5,row5,Atrium.keys,outlines,List.flatMap_map,Function.comp_def]
  rw [List.finRange_succ]
  simp [point7,List.flatMap_map]
  exact ⟨rfl,rfl,rfl⟩

end Slurry
end Ridge
end
end Aperture101.Motion
