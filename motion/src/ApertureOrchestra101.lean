import ApertureProngs101
import HarpFrame101
/- Combine the normalized real lift frame with ordered simultaneous windows and an explicit large star. -/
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

def rack (R:K):= (R+R+2)*(R+1)

theorem rack_pos (rp:0≤R):0<rack R:=by
  exact OrderedRing.mul_pos (by grind) (by grind)

theorem room (r:Raw s t g h w' R) (f:Frame s t g Y₀ J R)
    (rp:0≤R) (i:Fin (m+1)) (p:V) (a:p∈s) : Box (R+1) (Y₀ p i):=by
  by_cases e:i=0
  · rw [e,f.first]
    exact (r.bx _ a).widen (by grind)
  exact ((rad_box ..).mp (f.scale i e p a)).widen (by grind)

theorem studio (r:Raw s t g h w' R) (f:Frame s t g Y₀ J R)
    (rp:0≤R) :
    ∃σ τ:Quad V→Fin (m+1)→K, ArrayLift t g (List.finRange (m+1)) Y₀ σ τ (rack R):=by
  let c:=fun i=>(f.lives i).choose
  let d:=fun i=>(f.lives i).choose_spec.choose
  have l (i:Fin (m+1)):Lift t g (fun p=>Y₀ p i) (c i) (d i):=
    (f.lives i).choose_spec.choose_spec
  refine ⟨fun e i=>c i e,fun e i=>d i e,⟨fun i _=>l i,?_⟩⟩
  intro i _ e he
  have u:=room r f rp i _ (r.gr.g.vertices _ he).1
  have v:=room r f rp i _ (r.gr.g.vertices _ he).2.1
  have a:Y₀ e.a i=c i e*g e.a+d i e:=l i _ he .A
  have b:Y₀ e.b i=c i e*g e.b+d i e:=l i _ he .B
  have x:g e.a+1≤g e.b:=(r.gp _ he _ he).1
  have y:Box (R+R+2) (c i e):=by
    by_cases k:0≤c i e
    · have:=OrderedRing.mul_le_mul_of_nonneg_left x k
      unfold Box at *;grind
    have:=OrderedRing.mul_le_mul_of_nonneg_left x (show 0≤ -c i e by grind)
    unfold Box at *;grind
  have z:=OrderedRing.mul_le_mul_of_nonneg_left rp (show 0≤R+R+2 by grind)
  have w:=y.prod (r.bx _ (r.gr.g.vertices _ he).1)
  exact ⟨y.widen (by unfold rack;grind),by unfold rack Box at *;grind⟩

def Meeting (t:List (Quad V)) (i j:Role) (p r:V):= ∃e∈t,name i e=p ∧ name j e=r

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem audience (r:Raw s t g h w' R) (j:i'≠j') (np:0<s.length) (size:s.length^2≤D*t.length):
    ∃p∈s,s.length≤D*count s (Meeting t i' j' p):=by
  rw [Nat.pow_two] at size
  obtain ⟨p,pm⟩:=Array101.Band.peak (designate r.gr i') size np
  let l:=block t (name i') p
  have sub:l.Sublist t:=List.filter_sublist
  obtain ⟨e,he⟩:=List.exists_mem_of_length_pos (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np pm))
  have a:p∈s:=(select_in he).2 ▸ (designate r.gr i' _ (sub.subset he))
  refine ⟨_,a,Nat.le_trans pm (Nat.mul_le_mul_left _ ?_)⟩
  apply charge (l:=l) (m:=Array101.Hol.select s (Meeting t i' j' p))
    (f:=name j') (r.gr.nd.sublist sub)
  · intro e he
    exact selected.mpr ⟨designate r.gr j' _ (sub.subset he),_,sub.subset he,(select_in he).2,rfl⟩
  intro e he f hf b
  exact role_unique r.gr j (sub.subset he) (sub.subset hf)
    ((select_in he).2.trans (select_in hf).2.symm) b

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem LinearStroke (o:Linear f₀) (p q:Fin (m+1)→K) (a:K):
    f₀ (stroke p q a)=f₀ q+a*f₀ p:=by
  rw [show stroke p q a=(fun i=>q i+a*p i) by funext;unfold stroke;grind]
  exact o _ _ _

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lit_from (l:ArrayLift t g (List.finRange (m+1)) Y₀ σ₀ τ₀ L)
    (o:Linear f₀) (b:K):
    Lift t g (fun i=>b+f₀ (Y₀ i)) (fun e=>f₀ (σ₀ e)) (fun e=>b+f₀ (τ₀ e)):=by
  intro e he i
  simp only [l.hit List.mem_finRange he i,LinearStroke o]
  grind

theorem resonant (r:Raw s t g h w' R) (l:ArrayLift t g (List.finRange (m+1)) Y₀ σ₀ τ₀ L)
    (f:Frame s t g Y₀ J R) (z:Normed s t g D δ)
    (rp:0≤R) (dp:1≤δ) (ep:0<η) (o:Linear f₀) {u:List (Quad V)} (a:u.Sublist t)
    (p:V) (a₀:s.length≤D*count s (Meeting u i' j' p))
    (small:∀e∈u,name i' e=p→Box η (f₀ (σ₀ e))) (q:Fin (m+1)→K):
    rad (f₀ q) ≤ toll J R q*(δ*((R+R)*η)):=by
  have d:0≤(R+R)*η:=by
    have:=OrderedRing.mul_le_mul_of_nonneg_left (show 0≤η by grind) (show 0≤R+R by grind)
    grind
  apply f.test q _ o (-(f₀ (Y₀ p))) _
  · have:=OrderedRing.mul_le_mul_of_nonneg_right (show 0≤δ by grind) d
    grind
  apply z.control (lit_from l o _) _ a₀ (by grind)
  rintro x _ ⟨e,he,hp,b⟩
  subst x
  subst p
  have he':e∈t:=a.subset he
  have diff:Box (R+R) (g (name j' e)-g (name i' e)):=by
    have:=r.bx _ (designate r.gr i' _ he')
    have:=r.bx _ (designate r.gr j' _ he')
    unfold Box at *;grind
  rw [rad_box,l.hit List.mem_finRange he' i',l.hit List.mem_finRange he' j',
    LinearStroke o,LinearStroke o]
  have w:=diff.prod (small e he rfl)
  rw [show -(f₀ (τ₀ e)+g (name i' e)*f₀ (σ₀ e))+(f₀ (τ₀ e)+g (name j' e)*f₀ (σ₀ e))=
    (g (name j' e)-g (name i' e))*f₀ (σ₀ e) by grind]
  exact w

end
end Aperture101.Motion
