import ApertureLucent101
/- Finite face transport retaining the full no-five realization in the SAME charts as every limiting shadow. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}

def up (f:V→V) (e:Quad V) : Quad V := ⟨f e.a,f e.b,f e.c,f e.d⟩

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem carry (e:Quad V) (i:V) (h:attends e i) : attends (up f e) (f i):=by
  unfold attends up at *;grind

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem back (e:Quad V) (i:V) (h:attends (up f e) i) : ∃j,attends e j ∧ f j=i:=by
  change i=f e.a ∨ i=f e.b ∨ i=f e.c ∨ i=f e.d at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨e.a,.inl rfl,rfl⟩
  · exact ⟨e.b,.inr (.inl rfl),rfl⟩
  · exact ⟨e.c,.inr (.inr (.inl rfl)),rfl⟩
  exact ⟨e.d,.inr (.inr (.inr rfl)),rfl⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pulled (r:Raw s t a b z R) (p:Raw u v x y Z R)
    (id:∀ i∈s,∀j∈s,f i=f j→i=j) (in' : ∀i∈s, f i∈u)
    (pass:∀e∈t,up f e∈v) : Raw s t (x∘f) (y∘f) (Z∘up f) R:=by
  have sub:s.map f⊆u:=by
    intro i h;obtain ⟨j,m,rfl⟩:=List.mem_map.mp h;exact in' _ m
  have nd:(s.map f).Nodup:=by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ r.gr.nv
    exact fun a b c d=>c (id _ a _ b d)
  have dis:DistinctPoints s (point (x∘f) (y∘f)) :=
    ⟨fun i h=>p.gr.g.points.nz _ (in' _ h),
      fun i h j m d=>p.gr.g.points.distinct _ (in' _ h) _ (in' _ m)
        (fun e=>d (id _ h _ m e))⟩
  have apart : ApartRows (point (x∘f) (y∘f)) t:=by
    intro e he d hd ne
    have diff:up f e≠up f d:=by
      obtain ⟨h₁,h₂,h₃,h₄⟩:=r.gr.g.vertices e he
      obtain ⟨w₁,w₂,w₃,w₄⟩:=r.gr.g.vertices d hd
      intro eq
      obtain ⟨l₁,l₂,l₃,l₄⟩:=Quad.mk.inj eq
      have:=id _ h₁ _ w₁ l₁;have:=id _ h₂ _ w₂ l₂
      have:=id _ h₃ _ w₃ l₃;have:=id _ h₄ _ w₄ l₄
      cases e;cases d;grind
    obtain ⟨i,g,h⟩:=p.gr.apart _ (pass _ he) _ (pass _ hd) diff
    obtain ⟨j,m,rfl⟩:=back e i g
    exact ⟨j,m,h⟩
  refine ⟨⟨⟨dis,r.gr.g.properE,r.gr.g.vertices⟩,?_,r.gr.nv,r.gr.nd,r.gr.uq,apart⟩,?_,?_,
    fun e h d t=>p.gp _ (pass _ h) _ (pass _ t),fun i h=>p.bx _ (in' _ h)⟩
  · exact fun _ h _ d=>p.gr.col _ (pass _ h) _ (carry _ _ d)
  · intro i h j m n
    have b:=p.th _ (in' _ h) _ (in' _ m) (fun e=>n (id _ h _ m e))
    have h:=Nat.le_trans (CapAD101.mass_subset nd sub _) b
    simp only [CapAD101.mass,List.map_map] at h;exact h
  intro e h i q
  apply p.sh _ (pass _ h) (f i)
  change f i=f e.a ∨ f i=f e.b ∨ f i=f e.c ∨ f i=f e.d
  change i=e.a ∨ i=e.b ∨ i=e.c ∨ i=e.d at q
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem form (r:Raw s t a b z R) (p:Raw u v x y Z R)
    (h:face dots s t=face dots u v) :
    ∃X Y T,Raw s t X Y T R ∧ ∀e∈t,∃g∈v,
       X e.a=x g.a ∧ X e.b=x g.b ∧ X e.c=x g.c ∧ X e.d=x g.d ∧ T e=Z g:=by
  obtain ⟨f,mem,inj,move⟩:=transport (r:=dots) (s:=s) (t:=t) (u:=u) (v:=v) r.gr.g.vertices p.gr.g.vertices h
  have lift (e:Quad V) (u:e∈t) : up f e∈v:=by
    obtain ⟨j,w,d₁,d₂,d₃,d₄⟩:=move _ u
    change f e.a=j.a at d₁
    change f e.b=j.b at d₂
    change f e.c=j.c at d₃
    change f e.d=j.d at d₄
    unfold up;rw [d₁,d₂,d₃,d₄];exact w
  exact ⟨_,_,_,pulled r p inj mem lift,fun e w=>⟨_,lift e w,rfl,rfl,rfl,rfl,rfl⟩⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem native (h:Raw s t x y Z R) : Lines s t x y Z R:=
  ⟨fun e h' _ m=>h.sh e h' _ (by
      change e.a=_ ∨ e.b=_ ∨ e.c=_ ∨ e.d=_ at m
      change _=e.a ∨ _=e.b ∨ _=e.c ∨ _=e.d
      grind), h.gp,h.bx,fun _ m _ u=>h.collision m u⟩

end
end Aperture101.Glint
