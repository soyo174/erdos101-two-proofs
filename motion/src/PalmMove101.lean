import ApertureCockade101
import ApertureMinima101
import PalmBoard101
/- Rebuilt. Store actual incidences and move the varying geometry to a fixed finite frame. -/
namespace Array101.OrderCut
open Lean.Grind Classical Aperture101 Aperture101.Germ Aperture101.Meridian
open CapVal101 CapViewAD101
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
open Array101.Hol.Physical (sides)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {R δ : K} {k : Nat} {i j : Role}

structure Raw (s : List V) (t : List (Quad V)) (x y : V → K)
    (Z : Quad V → K×K) (R : K) : Prop where
  gr : FrameGraph s t (point x y)
  th : ThinLines s (point x y)
  sh : Shines t x y Z
  gp : Gap dots t x
  bx : ∀i∈s,Box R (x i)

structure Lines (s : List V) (t : List (Quad V)) (x y : V → K)
    (Z : Quad V → K×K) (R : K) : Prop where
  sh : ∀e∈t,∀i,Hit dots e i→On x y (Z e) i
  gp : Gap dots t x
  bx : ∀i∈s,Box R (x i)
  unique : ∀e∈t,∀f∈t,Z e=Z f → e=f

def Cluster (i j:Role) (t : List (Quad V)) (x:V→K) (δ:K) :=
  ∀e∈t,∀f∈t, Box δ (x (name i e)-x (name i f)) ∧ Box δ (x (name j e)-x (name j f))
def FixedPair (i j:Role) (t : List (Quad V)) (x:V→K) :=
  ∀e∈t,∀f∈t, x (name i e)=x (name i f) ∧ x (name j e)=x (name j f)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Raw.face_mem (h : Raw s t x y Z R) (b:s.length≤k) : face dots s t∈faces k :=
  face_list b (Nat.le_trans (sides h.gr).2.2 (Nat.pow_le_pow_left b 2)) h.gr.g.vertices

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Raw.unique (h:Raw s t x y Z R) (e:Quad V) (a:e∈t) (f:Quad V) (b:f∈t)
    (eq:Z e=Z f) : e=f := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,ci,off⟩ := h.gr.apart e a f b ne
  apply off
  rw [coord_expr,h.sh e a _ ci,h.sh f b f.a (.inl rfl),h.sh f b f.b (.inr (.inl rfl)),eq]
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Raw.move (h : Raw u v x y Z R) (ground:Ground dots s t)
    (eq:face dots s t=face dots u v) (near:Cluster i j v x δ) :
    ∃X Y W, Lines s t X Y W R ∧ Cluster i j t X δ := by
  obtain ⟨r,p,inje,m⟩ := transport ground h.gr.g.vertices eq
  let φ : Quad V → Quad V := fun e=>⟨r e.a,r e.b,r e.c,r e.d⟩
  have e₀ (e : Quad V) (l:e∈t) : φ e ∈ v := by
    obtain ⟨z,c,b₁,b₂,b₃,b₄⟩ := m _ l
    simp only [dots] at b₁ b₂ b₃ b₄
    simpa only [φ,b₁,b₂,b₃,b₄] using c
  have φ₀ (o:Role) (e:Quad V) : name o (φ e)=r (name o e) := by cases o <;> rfl
  refine ⟨x ∘ r,y ∘ r,Z ∘ φ,⟨?_,fun _ a _ b=>h.gp _ (e₀ _ a) _ (e₀ _ b),
    fun _ a=>h.bx _ (p _ a),?_⟩,?_⟩
  · intro e a v att
    apply h.sh _ (e₀ _ a) (r v)
    change e.a=v ∨ e.b=v ∨ e.c=v ∨ e.d=v at att
    change r v=r e.a ∨ r v=r e.b ∨ r v=r e.c ∨ r v=r e.d
    grind
  · intro e a f b lines
    have he := ground _ a
    have hf := ground _ b
    have z := h.unique _ (e₀ _ a) _ (e₀ _ b) lines
    simp only [dots] at he hf
    obtain ⟨wa,wb,wc,wd⟩ := Quad.mk.inj z
    have h₁:=inje _ he.1 _ hf.1 wa
    have h₂:=inje _ he.2.1 _ hf.2.1 wb
    have h₃:=inje _ he.2.2.1 _ hf.2.2.1 wc
    have h₄:=inje _ he.2.2.2 _ hf.2.2.2 wd
    cases e;cases f;congr
  intro e a f b
  simpa only [Function.comp_apply,φ₀] using near _ (e₀ _ a) _ (e₀ _ b)

structure Sample {E:Type} (A:Ultra) (r:Row V E) (t:List E) (x:V→K)
    (X Y:Nat→V→K) (W:Nat→E→K×K) : Prop where
  nd : t.Nodup
  ac : Clear t r.A r.C
  bd : Clear t r.B r.D
  gap : Gap r t x
  slope : ∀e∈t,∀v,Hit r e v→Follows A (fun n=>X n v) (x v)
  track : ∀e∈t,∀v,Hit r e v→A.p (fun n=>On (X n) (Y n) (W n e) v)
  sep : ∀e∈t,∀f∈t,e≠f→A.p (fun n=>W n e≠W n f)

def remain (R:K) (i j:Role) (t:List (Quad V)) (x:V→K)
    (_X _Y:Nat→V→K) (_Z:Nat→Quad V→K×K) :=
  FixedPair i j t x ∧ ∃s a b c, Raw s t a b c R

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Raw.collision (h:Raw s t x y Z R) {e f:Quad V} (a:e∈t) (b:f∈t)
    (eq:Z e=Z f) : e=f := h.unique e a f b eq

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Raw.restrict (h:Raw s t x y Z R) (q:v.Sublist t) : Raw s v x y Z R :=
  ⟨h.gr.restrict (List.Sublist.refl _) q (fun _ m=>h.gr.g.vertices _ (q.subset m)),
   h.th,fun _ m=>h.sh _ (q.subset m),fun _ m _ p=>h.gp _ (q.subset m) _ (q.subset p),h.bx⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Raw.compress (h:Raw s t x y Z R) : ∃u:List V,u.Sublist s ∧ Raw u t x y Z R ∧
    u.length ≤ (bank t dots.A).length+(bank t dots.B).length+
      (bank t dots.C).length+(bank t dots.D).length := by
  let l:=bank t dots.A ++ bank t dots.B ++ bank t dots.C ++ bank t dots.D
  let u:=Array101.Hol.select s (·∈l)
  have d:u.Sublist s:=List.filter_sublist
  have mem : ∀e∈t,e.a∈u ∧ e.b∈u ∧ e.c∈u ∧ e.d∈u := by
    intro e he
    obtain ⟨a,b,c,d⟩:=h.gr.g.vertices e he
    have v:e.a∈bank t dots.A:=owns he _
    have w:e.b∈bank t dots.B:=owns he _
    have j:e.c∈bank t dots.C:=owns he _
    have k:e.d∈bank t dots.D:=owns he _
    simp only [u,picked,l,List.mem_append]
    grind
  refine ⟨u,d,⟨h.gr.restrict d (List.Sublist.refl _) mem,
    Burst.thin_down h.th d,h.sh,h.gp,fun _ m=>h.bx _ (d.subset m)⟩,?_⟩
  have le : u.length≤l.length := (h.gr.nv.sublist d).length_le_of_subset (fun _ q=>(picked.mp q).2)
  simpa only [l,List.length_append] using le

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Sample.restrict {E:Type} {r:Row V E} {a b:List E}
    {X Y:Nat→V→K} {W:Nat→E→K×K} (h:Sample A r a x X Y W) (q:b.Sublist a) :
    Sample A r b x X Y W :=
  ⟨h.nd.sublist q,fun _ m _ p=>h.ac _ (q.subset m) _ (q.subset p),
   fun _ m _ p=>h.bd _ (q.subset m) _ (q.subset p),
   fun _ m _ p=>h.gap _ (q.subset m) _ (q.subset p),
   fun _ m=>h.slope _ (q.subset m),fun _ m=>h.track _ (q.subset m),
   fun _ m _ p=>h.sep _ (q.subset m) _ (q.subset p)⟩

end
end Array101.OrderCut
