import ApertureBeaconImage101
/- The same repricing works for every norming subset. No determinant heights or forbidden lower-dimensional configurations are assumed. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}


variable {F:List V}

theorem Span.failed (h:Span s D l u L) (v:Key (Kernel t α β) s F)
    (p:F⊆u) {y:V} (k:y∈u) (m:y∉F):¬Kernel t α β (L y):=by
  intro q
  have d:Dark F (L y):=by
    intro b e
    have d:b≠y:=by intro g;subst b;exact m e
    rw [h.eye y k b (p e)]
    simp [atom,d]
  have z:=v _ q d _ (h.sub k)
  have i:L y y=1:=by simpa [atom] using h.eye y k y k
  grind only

theorem choose_bad (h:Span s D l u L) (v:Key (Kernel t α β) s F)
    (i:u⊆F∨F⊆u) (q:¬(u⊆F∧∀p∈u,Kernel t α β (L p))):
    ∃p∈u,¬Kernel t α β (L p)∧(u.erase p⊆F∨F⊆u.erase p):=by
  by_cases a:u⊆F
  · apply Classical.byContradiction
    intro n
    apply q
    refine ⟨a,?_⟩
    intro p m
    exact Classical.byContradiction (fun w=>n ⟨p,m,w,
      .inl (fun _ j=>a (List.erase_subset j))⟩)
  have f:=i.resolve_left a
  have y:∃p∈u,p∉F:=by
    apply Classical.byContradiction;intro n
    apply a
    intro p m
    exact Classical.byContradiction (fun w=>n ⟨p,m,w⟩)
  obtain ⟨p,m,w⟩:=y
  refine ⟨p,m,h.failed v f m w,.inr ?_⟩
  intro e x
  have y:e≠p:=by intro g;subst e;exact w x
  exact (List.mem_erase_of_ne y).mpr (f x)

theorem Span.prune (h:Span s D l u L) (a:Space D)
    (i:p∈s) (j:q∈s) (k:r₀∈s) (x:a₀∈l) (y:b₀∈l)
    {v:V} (m:v∈u) (w:cut p q r₀ a₀ b₀ (L v)≠0):
    ∃L',(u.erase v).length<u.length∧
    Span s (fun f=>D f∧cut p q r₀ a₀ b₀ f=0) (band l 7) (u.erase v) L':=by
  let R:=cut p q r₀ a₀ b₀
  let c:=fun t=>R (L t)*(R (L v))⁻¹
  let G:=fun t p=>L t p-c t*L v p
  have tail:∀b∈u.erase v,b≠v:=by
    rintro b m rfl;exact h.nd.not_mem_erase m
  have vo:L v v=1:=by simpa [atom] using h.eye v m v m
  have yz:∀b∈u.erase v,L v b=0:=by
    intro b t
    simpa [atom,tail b t] using h.eye v m b (List.erase_subset t)
  have d:u≠[]:=by rintro rfl;simp at m
  refine ⟨G,by rw [List.length_erase_of_mem m];cases u <;> simp_all only [List.length_cons,ne_eq,not_true_eq_false] <;> omega,
    fun _ r=>h.sub (List.erase_subset r),h.nd.erase _,?_,?_,?_,?_⟩
  · rintro f ⟨z,o⟩ dark
    have xx:=a.erase z (h.src v m) (f v)
    have yy:Dark u (fun b=>f b-f v*L v b):=by
      intro b j
      by_cases t:b=v
      · subst b;simp only [vo];grind only
      have t₀: b∈u.erase v:=(List.mem_erase_of_ne t).mpr j
      simp only [dark b t₀,yz b t₀];grind only
    have y₀:=h.key _ xx yy
    have x₁:=y₀ _ i;have x₂:=y₀ _ j;have x₃:=y₀ _ k
    have p₀:f v=0:=by
      simp only [cut] at o w
      grind only
    intro b hi
    have t:=y₀ _ hi
    grind only
  · intro b hb
    refine ⟨a.erase (h.src _ (List.erase_subset hb)) (h.src v m) (c b),?_⟩
    have l:=Field.inv_mul_cancel w
    change R (G b)=0
    have eq:R (G b)=R (L b)-c b*R (L v):=by
      simp only [G,R,cut];grind only
    rw [eq]
    change (R (L v))⁻¹*R (L v)=1 at l
    unfold c;grind only
  · intro b hb p hp
    simp only [G,yz p hp,h.eye b (List.erase_subset hb) p (List.erase_subset hp)]
    grind only
  · intro b hb q hq
    have r:=h.price b (List.erase_subset hb)
    exact erase_mem (r q hq) (h.price v m q hq)
      (cut_mem r i j k x y) (cut_mem (h.price v m) i j k x y)


theorem inside (a:Seen s t) (b:∀e∈t,∀i,α e i∈l ∧ β e i∈l)
    (v:Key (Kernel t α β) s F) (z:u⊆F∨F⊆u)
    (h:Span s D l u L) (j:Space D) (k:∀f,Kernel t α β f→D f) (w:u.length≤n):
    ∃u' L',u'⊆F∧Span s (Kernel t α β) (bill l n) u' L':=by
  induction n using Nat.strongRecOn generalizing l u L D with
  | ind n ih=>
    by_cases all:u⊆F∧∀p∈u,Kernel t α β (L p)
    · exact ⟨u,L,all.1,h.sub,h.nd,fun _ g=>h.key _ (k _ g),all.2,h.eye,
        fun q m p g=>bill_cover l n (h.price q m p g)⟩
    obtain ⟨p,m,no,r⟩:=choose_bad h v z all
    obtain ⟨e,l₀⟩:=Classical.not_forall.mp no
    have em:e∈t:=Classical.byContradiction (fun y=>l₀ (fun v=>False.elim (y v)))
    have no':¬∀i,L p (name i e)=α e i*L p e.a+β e i*L p e.b:=fun k=>l₀ (fun _=>k)
    obtain ⟨i,q⟩:=Classical.not_forall.mp no'
    obtain ⟨L',v',g⟩:=h.prune j (a e em i) (a e em .A) (a e em .B)
      (b e em i).1 (b e em i).2 m (fun y=>q (kernel_cut.mp y))
    cases n with
    | zero=>omega
    | succ n=>
      refine ih n (by omega) (fun e m i=>⟨band_wide l 7 (b e m i).1,
        band_wide l 7 (b e m i).2⟩) ?_ g (tighten j _ _ _ _ _) ?_ (by omega)
      · exact r
      intro f o
      exact ⟨k f o,kernel_cut.mpr (o _ em _)⟩


theorem normalized_key (b:∀p,Z p≠0)
    (q:∀f,Scalar t X f ↔ Kernel t α β (fun i=>Z i*f i))
    (v:Key (Scalar t X) s F):Key (Kernel t α β) s F:=by
  intro f h j
  let g:=fun i=>(Z i)⁻¹*f i
  have eq:(fun i=>Z i*g i)=f:=by
    funext i
    have:=Field.inv_mul_cancel (b i)
    unfold g;grind only
  have k:Scalar t X g:=by apply (q g).mpr;rw [eq];exact h
  have y:Dark F g:=by
    intro i m
    unfold g;rw [j i m];grind only
  intro i m
  have t:=v _ k y i m
  have l:=congrFun eq i
  grind only

theorem fitted (a:Seen s t) (b:∀e∈t,∀i,α e i∈l ∧ β e i∈l) (w:s.length≤n)
    (z:∀p,Z p≠0) (q:∀f,Scalar t X f ↔ Kernel t α β (fun i=>Z i*f i))
    (i:F⊆s) (j:Key (Scalar t X) s F):
    ∃u L,u⊆F ∧ Image s t X (bill (0::1::l) n) Z u L:=by
  obtain ⟨u,d,h⟩:=core s
  have g:Span s (fun _=>True) (0::1::l) u (atom (K:=K)):=by
    refine ⟨d.subset,h.2,fun f _ j p m=>j p (h.1 m),fun _ _=>trivial,
      fun _ _ _ _=>rfl,?_⟩
    intro p _ r _
    by_cases l:r=p <;> simp [atom,l]
  obtain ⟨F',L,k,r⟩:=inside a (fun e m i=>⟨by simp [(b e m i).1],by simp [(b e m i).2]⟩)
    (normalized_key z q j) (.inr (fun _ m=>h.1 (i m))) g
    ⟨fun _ _=>trivial,fun _ _ _=>trivial⟩ (fun _ _=>trivial) (Nat.le_trans d.length_le w)
  refine ⟨F',L,k,r.sub,r.nd,z,r.eye,r.price,?_,fun f=>(q f).trans (r.iff a _)⟩
  intro p m
  apply (q _).mpr
  have eq:(fun i=>Z i*((Z i)⁻¹*L p i))=L p:=by
    funext i
    have:=Field.inv_mul_cancel (z i)
    grind only
  rw [eq]
  exact r.src p m

theorem panels [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (cp:Supremum K) (M:Nat):
    ∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{V:Type} {s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
    s.length≤M→Hull.Chart s t X Y W→Hull.Full t X Y W→
    ∃Z:V→K,∀F:List V,F⊆s→Key (Scalar t X) s F→
    ∃u L,u⊆F ∧ Image s t X l Z u L:=by
  obtain ⟨l,a,k⟩:=catalogue cp M
  have r:=closed (characteristic K)
  have c:∀x∈0::1::l,Algebraic K x:=by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact r.zero
    rcases List.mem_cons.mp m with rfl|m
    · exact r.one
    exact a _ m
  refine ⟨bill (0::1::l) M,bill_clean r c M,?_⟩
  intro V s t X Y W n g h
  obtain ⟨Z,α,β,b,p,q⟩:=k n g h
  exact ⟨Z,fun _ i j=>fitted g.1 p n b q i j⟩

end Beacon
end
end Aperture101.Motion
