import ApertureChimes101
/- Convert per-role sparseness to sparseness on the entire vertex set using singleton expansion. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

open Array101.Wave (Strong Lift Normed force full slice strong)
open Net (rad)
variable {c₁ d₁:Quad V→K} {z₁:V→K} {L:K}


open Array101.Wave (Safe slide pick_small)
open Day (local_pair cost OrderedFieldView)
open Net (Shines)
variable {ι:Type} {ℓ:List ι} {U':List V} {σ τ:Quad V→ι→K} {Y':V→ι→K}

variable {F':ViewTest ι K} {p q:ι→K} {fn:(ι→K)→K} {grd:(ι→K)→(ι→K)→K}
    {Q:Nat} {o:Role} {β:ι→K} {a₁ b₁:Nat→ι→K} {u₁:Nat→K}

open Array101.Harp (Frame Linear toll toll_pos)
open Array101.Abel (charge selected)
open Net (rad_box)
open Burst (mag_mul mag_nonneg)
variable {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K} {j':Role}
  {q₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K} {G₀:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

open Array101.Wave (link singlemem)
open Array101.Hol (total total_flip total_const total_flat total_plus)
omit [Field K] in
theorem one_vote {p:V→Prop} {q:V} (nd:s.Nodup) (v:q∈s):
    count (Array101.Hol.select s p) (·=q) ≤ yes (p q):=by
  by_cases h:p q
  · rw [singlemem (s:=Array101.Hol.select s p) (nd.sublist List.filter_sublist) (selected.mpr ⟨v,h⟩)]
    simp [yes,h]
  rw [count_zero (p:=(·=q)) (t:=Array101.Hol.select s p) (fun i hi m=>h (m ▸ (select_in hi).2))]
  omega

omit [Field K] in
theorem vote_sum (nd:s.Nodup) (st:Strong s t J) (ns:2≤s.length)
    (use:∀e∈t,∀i,name i e∈s) (P:V→Prop):
    count s P*s.length≤2*J*(
      count t (fun e=>P (name .A e))+count t (fun e=>P (name .B e))+
      count t (fun e=>P (name .C e))+count t (fun e=>P (name .D e))) := by
  let u:=Array101.Hol.select s P
  have deg (p:V) (hp:p∈u):s.length≤2*J*count t (link (·=p)):=by
    have q:=singlemem nd (select_in hp).1
    have w:=st (·=p)
    have j:=Array101.Abel.cntSplit s (·=p)
    rw [q,Nat.one_mul] at w
    rw [q] at j
    rw [Nat.mul_assoc]
    omega
  have s₁:=total_mono u deg
  rw [total_flat,total_const] at s₁
  refine Nat.le_trans s₁ (Nat.mul_le_mul_left _ ?_)
  simp only [count_total]
  rw [total_flip u t (fun p e=>yes (link (·=p) e)),←total_plus,←total_plus,←total_plus]
  apply total_mono
  intro e he
  rw [←count_total]
  have h (i:Role) :count u (·=name i e)≤yes (P (name i e)):=one_vote nd (use _ he _)
  have a:=h .A
  have b:=h .B
  have c:=h .C
  have d:=h .D
  apply Nat.le_trans _ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d)
  simp only [count_total]
  rw [←total_plus,←total_plus,←total_plus]
  apply total_mono
  intro p _
  by_cases hl:link (·=p) e
  · obtain ⟨i,_,r,_⟩:=hl
    cases i <;> unfold yes <;> grind
  simp [yes,hl]

theorem four_cup (a:0<x) (b:0<y) (c:0<z) (d:0<w):
    ∃ε:K,0<ε ∧ ε≤x ∧ ε≤y ∧ ε≤z ∧ ε≤w:=by
  let g:=fun i j:K=>if i≤j then i else j
  exact ⟨g (g x y) (g z w),by unfold g;grind⟩

def Faint (V:Type) (R:K) (J:Nat) (f:(Fin (m+1)→K)→K):Prop:=
  ∀D:Nat,0<D→∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      D*count s (fun p=>Box ε (f (Y p)))<s.length

theorem faint (h:∀o:Role,Pale V R J o f₀) (j:0<J):Faint V R J f₀:=by
  intro D d
  have g:0<4*(D*(2*J)):=Nat.mul_pos (by decide) (Nat.mul_pos d (by omega))
  obtain ⟨a,_,u,u',a'⟩:=h .A _ g
  obtain ⟨b,_,v,v',b'⟩:=h .B _ g
  obtain ⟨c,_,w,w',c'⟩:=h .C _ g
  obtain ⟨e,_,z,z',e'⟩:=h .D _ g
  obtain ⟨ε,p,l₁,l₂,l₃,l₄⟩:=four_cup u' v' w' z'
  refine ⟨a+b+c+e+2,by omega,_,p,?_⟩
  intro s t x y W Y n r st fr
  let P:=fun i=>Box ε (f₀ (Y i))
  have lower (i:Role) (v:K) (q:ε≤v)
      (c:4*(D*(2*J))*count t (fun e=>Box v (f₀ (Y (name i e))))<s.length^2):
      4*(D*(2*J))*count t (fun e=>P (name i e))<s.length^2:=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono t (fun _ _ l=>Box.widen l q))) c
  have A:=lower .A _ l₁ (a' (by omega) r st fr)
  have B:=lower .B _ l₂ (b' (by omega) r st fr)
  have C:=lower .C _ l₃ (c' (by omega) r st fr)
  have E:=lower .D _ l₄ (e' (by omega) r st fr)
  have z:=Nat.mul_le_mul_left D (vote_sum r.gr.nv st (by omega)
    (fun _ u i=>designate r.gr i _ u) P)
  rw [←Nat.mul_assoc,←Nat.mul_assoc D (2*J),Nat.mul_add,Nat.mul_add,Nat.mul_add] at z
  rw [Nat.mul_assoc 4,Nat.pow_two] at A B C E
  apply Nat.lt_of_mul_lt_mul_right (c:=s.length)
  change D*count s P*s.length<_
  omega

end
end Aperture101.Motion
