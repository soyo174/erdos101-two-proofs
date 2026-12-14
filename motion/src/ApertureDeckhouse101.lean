import ApertureLoggia101
/- Evaluate augmented rows in the true-first scalar frame. -/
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

def extra (m:Nat):List (Fin (m+1)) := (List.finRange m).map Fin.succ
def thread (l:List ι):List (ι×Bool) :=
  (l.flatMap (fun i=>[(i,true),(i,false)])).reverse

def shelves (m:Nat):List (Fin (m+1)×Bool) :=
  (0,true)::(0,false)::thread (extra m)

theorem thread_len (l:List ι):(thread l).length=2*l.length:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    have u:thread (i::l)=thread l++[(i,false),(i,true)]:=by
      simp [thread]
    rw [u,List.length_append,ih]
    simp;omega

theorem mem_thread (l:List ι) (u:ι×Bool) (h:u∈thread l):u.1∈l:=by
  simp only [thread,List.mem_reverse,List.mem_flatMap] at h
  obtain ⟨i,hi,a⟩:=h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl <;> exact hi

theorem thread_nd (l:List ι) (h:l.Nodup):(thread l).Nodup:=by
  induction l with
  | nil=>exact List.nodup_nil
  | cons i l ih=>
    have u:thread (i::l)=thread l++[(i,false),(i,true)]:=by simp [thread]
    rw [u,List.nodup_append]
    have p:=List.nodup_cons.mp h
    refine ⟨ih p.2,by simp,?_⟩
    intro a ha b hb e
    subst b
    have m:=mem_thread l a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;>exact p.1 m

theorem shelves_nd (m:Nat):(shelves m).Nodup:=by
  have a:(extra m).Nodup:=by
    unfold extra
    have h:=List.nodup_finRange m
    generalize List.finRange m=l at *
    induction l with
    | nil=>simp
    | cons i l ih=>
      have p:=List.nodup_cons.mp h
      apply List.nodup_cons.mpr
      refine ⟨?_,ih p.2⟩
      intro h
      obtain ⟨j,g,e⟩:=List.mem_map.mp h
      exact p.1 ((Fin.succ_inj.mp e) ▸ g)
  have b (j:Bool):(0,j)∉thread (extra m):=by
    intro h
    have w:(0:Fin (m+1))∈extra m:=mem_thread _ _ h
    obtain ⟨_,_,e⟩:=List.mem_map.mp w
    exact Fin.succ_ne_zero _ e
  exact List.nodup_cons.mpr ⟨by simp [b],List.nodup_cons.mpr ⟨b _,thread_nd _ a⟩⟩

theorem shelves_len (m:Nat):(shelves m).length=2+2*m:=by
  simp only [shelves,List.length_cons,thread_len,extra,List.length_map,List.length_finRange]
  omega

def outlines (a b:Fin (q₀+1+1)→K):List (K×K):=
  (extra q₀).map fun i=>(a i.succ,b i.succ)
def tones (p:Fin (q₀+1+1)→K):List K:=(extra q₀).map fun i=>p i.succ

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem outlines_len (a b:Fin (q₀+1+1)→K):(outlines a b).length=q₀:=by
  simp [outlines,extra]
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tones_len (p:Fin (q₀+1+1)→K):(tones p).length=q₀:=by
  simp [tones,extra]

structure Facet (s:List V) (t:List (Quad V)) (x:V→K) (W:Quad V→K×K)
    (Y:V→Fin (q₀+1+1)→K) (σ τ:Quad V→Fin (q₀+1+1)→K) (J:Nat) (R:K):Prop where
  frame:Frame s t x Y J R
  lines:ArrayLift t x (List.finRange (q₀+1+1)) Y σ τ (rack R)
  front:∀e∈t,σ e (Fin.succ 0)=(W e).1 ∧ τ e (Fin.succ 0)=(W e).2

theorem facet_y (cp:Supremum K) (r:Raw s t X Y W R) (j:Strong s t J)
    (u:4*J≤s.length) (jp:0<J) (rp:0≤R) (v:Height s t X Y W):
    ∃m:Nat,m+1≤4096*J ∧ ∃Z:V→Fin (m+1+1)→K,∃σ τ:Quad V→Fin (m+1+1)→K,
      Facet s t X W Z σ τ J R ∧ ∀p,Z p (Fin.succ 0)=Y p:=by
  obtain ⟨m,mh,Z,f,a⟩:=Loggia.frame_y cp r j u jp v
  obtain ⟨σ,τ,l⟩:=studio r f rp
  refine ⟨_,mh,_,_,_,⟨f,l,?_⟩,a⟩
  intro e v
  apply dual_single r v
  intro o
  rw [←l.lines _ (List.mem_finRange _) e v o]
  exact (a _).trans (r.sh _ v _ (chosen o e))

variable {μ:Facet s t X W Y₁ σ₁ τ₁ J R}
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Facet.line (μ:Facet s t X W Y₁ σ₁ τ₁ J R) (v:e₁∈t) (i:Role):
    tones (Y₁ (name i e₁))=aug (outlines (σ₁ e₁) (τ₁ e₁)) (X (name i e₁)):=by
  simp only [tones,aug,outlines,List.map_map]
  apply List.map_congr_left
  intro j _
  exact μ.lines.lines j.succ (List.mem_finRange _) _ v i

def long5 (k:Nat) (x:V→K) (W:Quad V→K×K)
    (σ τ:Quad V→Fin (q₀+1+1)→K) (e:Quad V):List K:=
  row5 k x W e ++ (keys (outlines (σ e) (τ e))).reverse

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Facet.ink (μ:Facet s t X W Y₁ σ₁ τ₁ J R) (v:e₁∈t) (k n:Nat) (F:ChartCoef K):
    Motion.ink n (fingers (shelves q₀)) F (face k X σ₁ τ₁ e₁)=
      script n F (long5 k X W σ₁ τ₁ e₁):=by
  obtain ⟨p,q⟩:=μ.front _ v
  simp only [Motion.ink,fingers,shelves,thread,face,List.map_cons,List.map_reverse,
    List.map_flatMap,List.map_nil,Sum.elim_inl,Sum.elim_inr,bundle,if_true,Bool.false_eq_true,
    if_false,p,q,long5,row5,List.cons_append,List.nil_append,Atrium.keys,outlines,List.flatMap_map]


theorem panorama (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D) (k:Nat) (g:∃i∈ilist n (5+2*q₀),F i≠0):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
        {Y:V→Fin (q₀+1+1)→K} {σ τ:Quad V→Fin (q₀+1+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Facet s t x W Y σ τ J R→
      D*count t (fun e=>Box ε (script n F (long5 k x W σ τ e)))<s.length^2:=by
  have q:∃i∈ilist n ((shelves q₀).length+3),F i≠0:=by
    rw [show (shelves q₀).length+3=5+2*q₀ by rw [shelves_len];omega]
    exact g
  obtain ⟨N,p,ε,h,y⟩:=canvas_ink law cg bar cp rp jp k (rack R) (shelves_nd q₀) q dp
  refine ⟨N,p,ε,h,?_⟩
  intro s t x z W Y σ τ f r j a
  have u:=y f r j a.frame a.lines
  unfold count at *
  have eq:=List.filter_congr (l:=t)
    (p:=fun e=>decide (Box ε (script n F (long5 k x W σ τ e))))
    (q:=fun e=>decide (Box ε (ink n (fingers (shelves q₀)) F (face k x σ τ e))))
    (fun e v=>by rw [a.ink v])
  rwa [eq]

end Ridge
end
end Aperture101.Motion
