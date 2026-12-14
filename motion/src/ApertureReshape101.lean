import ApertureBlossom101
/- Order a lift by a generic infinitesimal adjustment of the vertical axis. -/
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem exchange_lift (p:Safe s h g z₁) (i:V) (a:i∈s) (j:V) (b:j∈s) (l:V) (c:l∈s)
    (r:orient3 (point g z₁ i) (point g z₁ j) (point g z₁ l)=0) :
    orient3 (point g h i) (point g h j) (point g h l)=0:=by
  have v:=p.2 _ a _ b _ c
  simp only [coord_expr] at v r ⊢
  exact (by have:=v (by grind); grind)

theorem spun (r:Raw s t g h w' R) (l:Lift t g z₁ c₁ d₁) (p:Safe s h g z₁):
    Raw s t g z₁ (fun e=>(c₁ e,d₁ e)) R:=by
  have pts:DistinctPoints s (point g z₁):=by
    refine ⟨fun i _=>⟨2,by simp [point];grind⟩,?_⟩
    intro i hi j hj nij
    by_cases eq:z₁ i=z₁ j
    · by_cases a:g i=g j
      · obtain ⟨f,g',ne⟩:=r.gr.g.points.distinct _ hi _ hj nij
        have h':point g h i=point g h j:=by
          funext l
          simp only [point,p.1 i hi j hj eq,a]
        exact False.elim (ne (by rw [h'];unfold wedge;grind))
      exact ⟨0,2,by simp [wedge,point];grind⟩
    exact ⟨1,2,by simp [wedge,point];grind⟩
  have sh:Shines t g z₁ (fun e=>(c₁ e,d₁ e)):=fun _ he _ hi=>l.on he hi
  have th:ThinLines s (point g z₁):=by
    intro i hi j hj n
    refine Nat.le_trans ?_ (r.th i hi j hj n)
    rw [pop_filter,pop_filter]
    apply List.Nodup.length_le_of_subset (r.gr.nv.filter _)
    intro z hv
    obtain ⟨a,b⟩:=List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨a,decide_eq_true (exchange_lift p _ a _ hi _ hj (of_decide_eq_true b))⟩
  refine ⟨⟨⟨pts,r.gr.g.properE,r.gr.g.vertices⟩,?_,r.gr.nv,r.gr.nd,r.gr.uq,?_⟩,th,sh,r.gp,r.bx⟩
  · intro e he i hi
    have a:g e.a+1≤g e.b:=(r.gp _ he _ he).1
    exact graph_line (sh _ he e.a (.inl rfl)) (sh _ he e.b (.inr (.inl rfl)))
      (sh _ he i hi) (by grind)
  intro e he f hf ne
  obtain ⟨i,u,q⟩:=r.gr.apart _ he _ hf ne
  have d:=r.gr.g.vertices f hf
  exact ⟨i,u,fun m=>q (exchange_lift p i (incident_mem r.gr he u) _ d.1 _ d.2.1 m)⟩

theorem serial_lift (cp:Supremum K) (r:Raw s t g h w' R) (l:Lift t g z₁ c₁ d₁):
    ∃y W,Raw s t g y W R ∧ serial t (fun e=>(c₁ e,d₁ e)) W:=by
  let p:=fun n=>pick_small s h g z₁ (tiny_pos K n)
  let v:=fun n=>(p n).choose
  have h₁:Follows free v 0:=by
    intro δ pos
    apply free.more (tiny_follows cp δ pos)
    intro n a
    have b:0<v n ∧ v n<tiny K n:=⟨(p n).choose_spec.1,(p n).choose_spec.2.1⟩
    unfold Box at *;grind
  let C:=fun n e=>c₁ e+v n*(w' e).1
  let D:=fun n e=>d₁ e+v n*(w' e).2
  have a (e:Quad V):Follows free (fun n=>C n e) (c₁ e):=by
    have:=follows_add (Follows.fixed free (c₁ e)) (h₁.prod (Follows.fixed free (w' e).1))
    rw [Semiring.zero_mul,Semiring.add_zero] at this
    exact this
  have b:free.p (fun n=>∀e∈t,∀f∈t,c₁ e<c₁ f→C n e<C n f):=by
    apply free.every;intro e _
    apply free.every;intro f _
    by_cases s:c₁ e<c₁ f
    · exact free.more (compare_steps (a e) (a f) s) fun _ h _=>h
    exact free.all (fun _ h=>(s h).elim)
  obtain ⟨n,hn⟩:=Ultra.exists_at b
  refine ⟨_,_,spun r (c₁:=C n) (d₁:=D n) ?_ (p n).choose_spec.2.2,.inl hn⟩
  intro e he i
  have hh:h (name i e)=(w' e).1*g (name i e)+(w' e).2:=r.sh _ he _ (show attends e (name i e) by cases i <;> simp [name,attends])
  change slide h z₁ (v n) (name i e)=C n e*g (name i e)+D n e
  unfold slide C D
  rw [l e he i,hh]
  grind

theorem ordered_lift (cp:Supremum K) (r:Raw s t g h w' R) (l:Lift t g z₁ c₁ d₁):
    ∃y W,Raw s t g y W R ∧ OrderedFieldView t W c₁ ∧ OrderedFieldView t W d₁:=by
  obtain ⟨y,W,a,p⟩:=serial_lift cp r l
  let Z:=fun e=>(c₁ e,d₁ e)
  have sc (j:Quad V→V):Slender t j Z c₁:=fun _=>.inl (fun _ _ _ _ _ _ f=>f)
  have sd (j:Quad V→V) (atj:∀e,attends e (j e)):Slender t j Z d₁:=by
    intro i
    have law (e:Quad V) (he:e∈t) (hj:j e=i) : z₁ i=c₁ e*g i+d₁ e:=
      l.on he (hj ▸ atj e)
    by_cases v:g i≤0
    · left
      intro e he f hf a b d
      change c₁ e<c₁ f
      have:=law e he a
      have:=law f hf b
      apply Classical.byContradiction;intro no
      have:=OrderedRing.mul_le_mul_of_nonneg_right (show c₁ f≤c₁ e by grind) (show 0≤ -g i by grind)
      grind
    right
    intro e he f hf a b d
    change c₁ f<c₁ e
    have:=law e he a
    have:=law f hf b
    apply Classical.byContradiction;intro no
    have:=OrderedRing.mul_le_mul_of_nonneg_right (show c₁ e≤c₁ f by grind) (show 0≤g i by grind)
    grind
  exact ⟨_,_,a,fun d=>⟨(sc _).cut p d,(sc _).cut p d⟩,
    fun d=>⟨(sd _ (fun _=>.inl rfl)).cut p d,(sd _ (fun _=>.inr (.inl rfl))).cut p d⟩⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem smaller (r:Raw s t g h w' R) (a:U'.Sublist s) (b:t₁.Sublist t)
    (use:∀e∈t₁,e.a∈U' ∧ e.b∈U' ∧ e.c∈U' ∧ e.d∈U'):
    Raw U' t₁ g h w' R:=by
  have safe:Safe s g h g:=⟨fun _ _ _ _ i=>i,fun _ _ _ _ _ _ i=>i⟩
  exact ⟨r.gr.restrict a b use,safe.thin r.th r.gr.nv a,fun _ i=>r.sh _ (b.subset i),
    fun _ i _ j=>r.gp _ (b.subset i) _ (b.subset j),fun _ i=>r.bx _ (a.subset i)⟩

theorem trim_lift (cg:Cages V K) (cp:Supremum K) (D J:Nat) (hd:0<D) (ep:0<ε) (L:K):
    ∃b:Nat,∀{s:List V} {t:List (Quad V)} {x y z:V→K} {W:Quad V→K×K} {c d:Quad V→K} {R:K},
       Raw s t x y W R→s.length^2≤D*t.length→b≤s.length→Lift t x z c d→
       (∀e∈t,Box L (c e) ∧ Box L (d e))→
       ∃u:List V,∃l:List (Quad V),u.Sublist s ∧ l.Sublist t ∧ Raw u l x y W R ∧
        J≤u.length ∧ u.length^2≤Day.cost D*l.length ∧
        ∃a b:K,Box L a ∧ Box L b ∧ ∀e∈l,Box ε (c e-a) ∧ Box ε (d e-b):=by
  obtain ⟨b,k⟩:=local_pair cg cp L ep J D hd
  refine ⟨b,?_⟩
  intro s t x y z W c d R r n hb l m
  obtain ⟨_,_,p,q,h⟩:=ordered_lift cp r l
  obtain ⟨u,f,e,a,j,g,o,_,v,d',z'⟩:=k p.gr p.th p.sh n hb q h m
  exact ⟨_,_,a,j,smaller r a j o.g.vertices,v,d',_,_,(m e (j.subset g)).1,
    (m e (j.subset g)).2,z'⟩

end
end Aperture101.Motion
