import ApertureRigging101
/- The linear compression descends to horizontal data alone and is identity modulo at most the wasted directions. -/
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

namespace Compression
open Burst (mag_nonneg mag_mul)
open Array101.Reed (product)
open Array101.Wave (rad_add)
open Array101.Ripple (Soft)
variable {p:V} {F₀ G₀:List V} {U₀ V₀:V→K} {W₀:Quad V→K×K}

variable {P:Mode V K→Prop} {r h:Mode V K}

variable {l₀:Sheet V K}

def waste (s:List V):Sheet V K→List (Mode V K)
  | []=>[]
  | (_,h)::l=>if Quiet s h then waste s l else h::waste s l

def Functional (s:List V) (f:(V→K)→K):Prop:=
  (∀u v:V→K,∀a:K,f (fun i=>u i-a*v i)=f u-a*f v) ∧
  (∀u:V→K,(∀i∈s,u i=0)→f u=0)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem waste_len (s:List V) (l:Sheet V K):(waste s l).length=spent s l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    obtain ⟨p,h⟩:=a
    rw [waste,spent]
    split <;> simp [ih]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem waste_sub (v:∀a∈l₀,P a.2):
    ∀h∈waste s l₀,P h:=by
  induction l₀ with
  | nil=>simp [waste]
  | cons a l ih=>
    obtain ⟨p,h⟩:=a
    have j:=ih (fun i m=>v i (List.mem_cons_of_mem _ m))
    rw [waste]
    split
    · exact j
    intro r m
    rcases List.mem_cons.mp m with e|e
    · rw [e];exact v (p,h) (by simp)
    exact j r e

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem same_test {f:(V→K)→K} (φ:Functional s f)
    (h:∀v∈waste s l₀,f v.u=0) (r:Mode V K):
    f (play l₀ r).u=f r.u:=by
  induction l₀ generalizing r with
  | nil=>rfl
  | cons a l ih=>
    obtain ⟨p,v⟩:=a
    have q:f v.u=0 ∧ ∀w∈waste s l,f w.u=0:=by
      rw [waste] at h
      split at h
      · rename_i z
        exact ⟨φ.2 v.u z,h⟩
      exact ⟨h v (by simp),fun i m=>h i (List.mem_cons_of_mem _ m)⟩
    rw [play,ih q.2]
    change f (fun i=>r.u i-r.v p*v.u i)=f r.u
    rw [φ.1,q.1]
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem play_linear (l:Sheet V K) (r h:Mode V K) (a:K):
    play l (reset r h a)=reset (play l r) (play l h) a:=by
  induction l generalizing r h with
  | nil=>rfl
  | cons p l ih=>
    obtain ⟨i,j⟩:=p
    have z:reset (reset r h a) j ((reset r h a).v i)=
        reset (reset r j (r.v i)) (reset h j (h.v i)) a:=by
      unfold reset
      congr <;> funext u <;> grind
    rw [play,z,ih,play,play]

theorem Register.descends (q:Register s F₀ (Fits t X W) l₀) (d:Detects s t X F₀ L)
    (raw:Raw s t X Y W R) (m:Fits t X W r) (n:Fits t X W h) (eq:∀i∈s,r.u i=h.u i):
    ∀i∈s,(play l₀ r).u i=(play l₀ h).u i ∧ (play l₀ r).v i=(play l₀ h).v i:=by
  let f:=reset r h 1
  have k:Fits t X W f:=(fits_linear t X W).reset_ok m n _
  have u:Small s f 0:=by
    intro i o
    simp only [f,reset,eq i o]
    unfold rad
    grind
  obtain ⟨⟨S,g⟩,w,z⟩:=q.paid _ k 0 (by grind) u
  have a:Quiet s (play l₀ f):=by
    intro i o
    have j:=(rad_box _ _).mp (z i o)
    unfold Box at j
    grind
  have b:Lift t X (play l₀ f).v (fun e=>(S e).1) (fun e=>(S e).2):=by
    intro e o i
    have j:=g e o i
    rw [a _ (Array101.Meadow.seen raw o i)] at j
    grind
  have v:=d.clean _ _ _ b w
  intro i o
  have y:=v i o
  have z:=a i o
  unfold f at y z
  rw [play_linear] at y z
  simp only [reset] at y z
  grind


theorem quotient (cp:Supremum K) (g:Raw s t X Y W R) (h:Height s t X Y W)
    (d:Detects s t X F₀ L):
    ∃G:List V,∃E:List (Mode V K),G.Sublist F₀ ∧ Controls s t X G ∧
    E.length+G.length≤F₀.length ∧ (∀a∈E,Fits t X W a) ∧
    ∃π:Mode V K→Mode V K,
    (∀r h:Mode V K,∀a:K,π (reset r h a)=reset (π r) (π h) a) ∧
    (∀r h:Mode V K,Fits t X W r→Fits t X W h→(∀i∈s,r.u i=h.u i)→
      ∀i∈s,(π r).u i=(π h).u i ∧ (π r).v i=(π h).v i) ∧
    (∀f:(V→K)→K,Functional s f→(∀v∈E,f v.u=0)→∀r:Mode V K,f (π r).u=f r.u) ∧
    ∀r:Mode V K,Fits t X W r→Small s r 1→
      Fits t X W (π r) ∧ Small s (π r) (3^E.length) ∧
      ∀i∈s,Box (L*(2*3^E.length)) ((π r).v i):=by
  obtain ⟨l,q⟩:=register cp (fits_linear t X W) s F₀
  refine ⟨_,waste s l,q.trail,q.controls d,by rw [waste_len];exact q.count,
    waste_sub q.inside,play l,play_linear l,fun _ _=>q.descends d g,
    fun _ φ z=>same_test φ z,?_⟩
  intro r v z
  obtain ⟨k,f,a⟩:=q.paid r v 1 (by grind) z
  rw [Semiring.mul_one] at a
  rw [waste_len]
  refine ⟨k,a,?_⟩
  obtain ⟨S,b⟩:=k
  have p:Soft t X (play l r).v S (2*3^(spent s l)):=by
    intro e u i
    have h₁:=b e u i
    have h₂:=product (Array101.Reed.slope g h u) (a _ (Array101.Meadow.seen g u i))
    rw [←rad_box,←h₁]
    rw [show (play l r).v (name i e)-((play l r).v (name i e)-
      (W e).1*(play l r).u (name i e))=(W e).1*(play l r).u (name i e) by grind]
    exact h₂
  have o:=scale_pos (K:=K) (spent s l)
  exact d p (by grind) (fun i x=>by rw [f i x];unfold Box;grind)

theorem full (cp:Supremum K) (g:Raw s t X Y W R) (h:Height s t X Y W)
    (d:Detects s t X F₀ L)
    (tight:∀G:List V,G.Sublist F₀→Controls s t X G→F₀.length≤G.length)
    (u:compatible t X U₀ V₀ W W₀) (b:∀i∈s,Box 1 (U₀ i)):
    ∃V₁:V→K,∃W₁:Quad V→K×K,compatible t X U₀ V₁ W W₁ ∧ ∀i∈s,Box (L*2) (V₁ i):=by
  obtain ⟨G,E,q,c,n,_,π,_,_,f,v⟩:=quotient cp g h d
  have z:E.length=0:=by have:=tight G q c;omega
  let a:Mode V K:=⟨U₀,V₀⟩
  obtain ⟨⟨w,k⟩,_,p⟩:=v a ⟨W₀,u⟩ (fun i m=>(rad_box _ _).mpr (b i m))
  rw [z,Semiring.pow_zero,Semiring.mul_one] at p
  refine ⟨_,w,?_,p⟩
  intro e j i
  let o:=name i e
  have l:Functional (K:=K) s (fun y=>y o):=⟨fun _ _ _=>rfl,fun _ b=>b o (Array101.Meadow.seen g j i)⟩
  have h₀:(π a).u (name i e)=U₀ (name i e):=
    f _ l (by rw [List.eq_nil_of_length_eq_zero z];simp) a
  rw [←h₀]
  exact k e j i

end Compression
end Ridge
end
end Aperture101.Motion
