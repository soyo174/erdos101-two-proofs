import ApertureWallet101
/- Moving a rational-function origin away from all actual labels and lines in an affine envelope. -/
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

variable {κ:Type} {f₂:(ι→K)→(κ→K)→K} {P₂:Nat→ι→K} {Q₂:Nat→κ→K}
  {a₂:ι→K} {b₂:κ→K} {p₀:Fin (m+1)→K} {f₁:(ι→K)→(Fin (m+1)→K)→K}
  {Φ:(ι→K)→Prop} {o₀:Role} {x₀ y₀:K}

variable {f₃ g₃:(ι→K)→K} {g₂:(ι→K)→(κ→K)→K}
    {ψ:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ':Type} {sk:(Fin m×Bool→K)→K} {Y₁ Y₂:Fin (m+1)→K}

variable {A₂:Trio→(ι→K)→K} {H₂:Trio→(Fin m×Bool→K)→K} {j₂:Trio} {c₂:Trio→K} {b₀:Role→K}

variable {f₄ g₄:ChartCoef K} {ℓ₀:List (Fin m×Bool)} {ℓ₂:List (ι⊕Role)}
  {v₀:Nat→(ι→K)→K}

variable {F₁:(Fin m→K)→K} {x₁ y₁:Fin m→K} {q₁:Nat}

variable {p₁:(Register (Fin m)→K)→K} {C₁ D₁:Quad V→Fin m→K}
  {Ξ:(Fin m→K)→Prop} {Z₁:V→Fin q₁→K} {ell₁ μ₁:Fin q₁→K}
  {Y₃:Fin (m+1)→K} {w₁:Fin q₁→(Fin (m+1)→K)→K}

variable {C₂ D₂:Quad V→Fin q₁→K} {p₂:(Register (Fin q₁)→K)→K}
    {U₂:Register (Fin m)→K} {e₂:Quad V}

open Sundial (Grad stays approaching)
variable {a₃ b₃:Fin q₁} {P₃ Q₃ R₃:(Fin q₁→K)→K} {O₃ P₄ Q₄:Fin q₁→K}
  {U₃ V₃ T₃:(Fin q₁→K)→(Fin q₁→K)→K}
  {L₀:List ((Fin q₁→K)→K)}

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def inline (u v:ι→K) (t:K):ι→K := fun i=>u i+t*(v i-u i)

def visor (f:(ι→K)→K) : Prop :=
  ∀u v:ι→K,∀t:K,f (inline u v t)=f u+t*(f v-f u)

theorem minus_linear (a:Linear F₁) (u v:Fin m→K):
    F₁ (fun i=>u i-v i)=F₁ u-F₁ v:=by
  rw [show (fun i=>u i-v i)=(fun i=>u i+(0-1)*v i) by funext;grind,a]
  grind

theorem row_mix (a:affineRows g s Z₁ (O₃ a₃) 1 O₃) (b:affineRows g s Z₁ (P₄ a₃) 1 P₄)
    (v:K):affineRows g s Z₁ (inline O₃ P₄ v a₃) 1 (inline O₃ P₄ v):=by
  intro f u c d h
  unfold inline
  rw [u,minus_linear u,a f u c d h,b f u c d h]
  grind

theorem row_vertex (v:V) (z:v∈s) (a:∀i∈s,Z₁ i a₃=g i):affineRows g s Z₁ (Z₁ v a₃) 1 (Z₁ v):=by
  intro f u c d h
  rw [a v z,h _ z]
  grind

end algebra

theorem dodge (cp:Supremum K) (h:Tint n R₃) (a:∀i∈s,Z₁ i a₃=g i)
    (off:∃i∈s,R₃ (Z₁ i)≠0) (set:∀f∈L₀,visor f ∧ ∃i∈s,f (Z₁ i)≠0):
    ∃u:Fin q₁→K,affineRows g s Z₁ (u a₃) 1 u ∧ R₃ u≠0 ∧ ∀f∈L₀,f u≠0:=by
  induction L₀ with
  | nil=>
    obtain ⟨i,b,c⟩:=off
    exact ⟨_,row_vertex i b a,c,by simp⟩
  | cons f l ih=>
    obtain ⟨o,b,r,v⟩:=ih (fun g k=>set _ (List.mem_cons_of_mem _ k))
    by_cases x:f o=0
    · obtain ⟨j,q⟩:=set _ (List.mem_cons_self ..)
      obtain ⟨i,mem,non⟩:=q
      let Y:=fun n=>inline o (Z₁ i) (tiny K n)
      have s₀:Follows free (tiny K) 0:=tiny_follows cp
      have fit (a:K) (b:K):Follows free (fun n=>a+tiny K n*(b-a)) a:=by
        simpa only [Semiring.zero_mul,Semiring.add_zero] using
          approaching (Follows.fixed free a) (s₀.prod (Follows.fixed free (b-a)))
      have y:free.p (fun n=>∀g∈l,g (Y n)≠0):=by
        apply Array101.Sail.every
        intro g z
        apply stays _ (v g z)
        have hl:= (set _ (List.mem_cons_of_mem f z)).1
        unfold visor at hl
        simp only [Y,hl]
        exact fit _ _
      obtain ⟨_,z⟩:=h
      have e:free.p (fun n=>R₃ (Y n)≠0):=
        stays (z.limit (P:=Y) (fun a=>fit _ _) (fun _=>Follows.fixed free (0:K))).1 r
      apply Classical.byContradiction
      intro no
      apply free.no
      apply free.more (free.both e y)
      intro n k
      apply no
      refine ⟨Y n,row_mix b (row_vertex _ mem a) _,k.1,?_⟩
      intro g m
      rcases List.mem_cons.mp m with rfl|m
      · unfold Y
        rw [j,x]
        have w:=tiny_pos K n
        grind
      exact k.2 _ m
    refine ⟨o,b,r,?_⟩
    intro g m
    rcases List.mem_cons.mp m with rfl|m
    · exact x
    exact v _ m

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem no_wall (d:ThinLines s (point g h)) (nd:s.Nodup)
    (sz:5≤s.length) (u v:K) :
    (∃z∈s,h z≠u*g z+v) ∧ ∃z∈s,g z≠v:=by
  have m (a b:V) (ha:a∈s) (hb:b∈s) (j:a≠b)
      (t:∀p∈s,orient3 (point g h p) (point g h a) (point g h b)=0):False:=by
    have n:=d a ha b hb j
    rw [pop_filter] at n
    rw [List.filter_eq_self.mpr (fun p h=>decide_eq_true (t p h))] at n
    omega
  cases s with
  | nil=>simp at sz
  | cons a l=>
    cases l with
    | nil=>simp at sz
    | cons b t=>
      have ab:a≠b:=by intro p;apply (List.nodup_cons.mp nd).1;simp [p]
      have q:=m a b (by simp) (by simp) ab
      constructor
      · apply Classical.byContradiction
        intro neg
        have l (i:V) (p:i∈a::b::t):h i=u*g i+v:=Classical.byContradiction (fun n=>neg ⟨i,p,n⟩)
        apply q
        intro i p
        rw [coord_expr,l a (by simp),l b (by simp),l i p]
        grind
      · apply Classical.byContradiction
        intro neg
        have l (i:V) (p:i∈a::b::t):g i=v:=Classical.byContradiction (fun n=>neg ⟨i,p,n⟩)
        apply q
        intro i p
        rw [coord_expr,l a (by simp),l b (by simp),l i p]
        grind

theorem clean_origin (cp:Supremum K) (h₀:Tint n R₃) (r:Raw s t g h w' R)
    (sz:5≤s.length) (a:∀i∈s,Z₁ i a₃=g i) (b:∀i∈s,Z₁ i b₃=h i)
    (off:∃i∈s,R₃ (Z₁ i)≠0):
    ∃u:Fin q₁→K,affineRows g s Z₁ (u a₃) 1 u ∧ R₃ u≠0 ∧
       (∀i∈s,g i≠u a₃) ∧ ∀e∈t,u b₃≠(w' e).1*u a₃+(w' e).2:=by
  let vx (p:V) (u:Fin q₁→K):=g p-u a₃
  let vy (e:Quad V) (u:Fin q₁→K):=u b₃-((w' e).1*u a₃+(w' e).2)
  let W:=s.map vx++t.map vy
  have k (f) (p:f∈W):visor f ∧ ∃i∈s,f (Z₁ i)≠0:=by
    rcases List.mem_append.mp p with p|p
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp p
      obtain ⟨q,hq,h⟩:=(no_wall r.th r.gr.nv sz 0 (g i)).2
      refine ⟨?_,q,hq,?_⟩
      · intro u v t;unfold vx inline;grind
      · unfold vx;rw [a _ hq];grind
    · obtain ⟨e,_,rfl⟩:=List.mem_map.mp p
      obtain ⟨q,hq,l⟩:=(no_wall r.th r.gr.nv sz (w' e).1 (w' e).2).1
      refine ⟨?_,q,hq,?_⟩
      · intro u v t;unfold vy inline;grind
      · unfold vy;rw [a _ hq,b _ hq];grind
  obtain ⟨u,h,m,f⟩:=dodge cp h₀ a off k
  refine ⟨u,h,m,?_,?_⟩
  · intro i hi
    have n:=f _ (List.mem_append_left _ (List.mem_map_of_mem (f:=vx) hi))
    unfold vx at n;grind
  · intro e he
    have n:=f _ (List.mem_append_right _ (List.mem_map_of_mem (f:=vy) he))
    unfold vy at n;grind

end
end Aperture101.Motion
