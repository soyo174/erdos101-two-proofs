import ApertureBeaconTape101
/- Choose independent anchor columns by deleting one pivot at a time; all coordinate costs lie in a predetermined finite alphabet. -/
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


def atom (p q:V):K:=if q=p then 1 else 0

structure Span (s:List V) (D:(V→K)→Prop) (l:List K) (u:List V) (L:V→V→K):Prop where
  sub:u⊆s
  nd:u.Nodup
  key:Key D s u
  src:∀q∈u,D (L q)
  eye:∀q∈u,∀p∈u,L q p=atom q p
  price:∀q∈u,∀p∈s,L q p∈l

theorem core (s:List V):∃u:List V,u.Sublist s∧s⊆u∧u.Nodup:=by
  induction s with
  | nil=>exact ⟨[],.slnil,by simp,by simp⟩
  | cons p s ih=>
    obtain ⟨u,b,k,n⟩:=ih
    by_cases i:p∈u
    · exact ⟨u,b.cons _,by intro x h;rcases List.mem_cons.mp h with rfl|z;exact i;exact k z,n⟩
    refine ⟨p::u,b.cons_cons _,?_,List.nodup_cons.mpr ⟨i,n⟩⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|z
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (k z)

theorem seed (s:List V) (l:List K):
    ∃u:List V,u.length≤s.length∧Span s (fun _=>True) (0::1::l) u (atom (K:=K)):=by
  obtain ⟨u,b,k,n⟩:=core s
  refine ⟨u,b.length_le,b.subset,n,fun f _ h p m=>h p (k m),fun _ _=>trivial,
    fun _ _ _ _=>rfl,?_⟩
  intro q _ p _
  by_cases v:p=q <;> simp [atom,v]

theorem tighten (h:Space D) (p q r:V) (a b:K):
    Space (fun f=>D f∧cut p q r a b f=0):=by
  constructor
  · rintro f ⟨x,y⟩ c
    refine ⟨h.mul x c,?_⟩
    simp only [cut] at y ⊢
    grind only
  rintro f g ⟨x,y⟩ ⟨z,w⟩ c
  refine ⟨h.erase x z c,?_⟩
  simp only [cut] at y w ⊢
  grind only

theorem kernel_cut {e:Quad V} {i:Role}:
    cut (name i e) e.a e.b (α e i) (β e i) f=0↔
    f (name i e)=α e i*f e.a+β e i*f e.b:=by
  unfold cut;grind only

theorem Span.reduce (h:Span s D l u L) (a:Space D)
    (i:p∈s) (j:q∈s) (k:r₀∈s) (x:a₀∈l) (y:b₀∈l)
    {v:V} (m:v∈u) (w:cut p q r₀ a₀ b₀ (L v)≠0):
    ∃u' L',u'.length<u.length∧
    Span s (fun f=>D f∧cut p q r₀ a₀ b₀ f=0) (band l 7) u' L':=by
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
  refine ⟨u.erase v,G,by rw [List.length_erase_of_mem m];cases u <;> simp_all only [List.length_cons,ne_eq,not_true_eq_false] <;> omega,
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


theorem sift (a:Seen s t) (b:∀e∈t,∀i,α e i∈l ∧ β e i∈l)
    (h:Span s D l u L) (j:Space D) (k:∀f,Kernel t α β f→D f) (w:u.length≤n):
    ∃u' L',Span s (Kernel t α β) (bill l n) u' L':=by
  induction n using Nat.strongRecOn generalizing l u L D with
  | ind n ih=>
    by_cases all:∀p∈u,Kernel t α β (L p)
    · exact ⟨u,L,h.sub,h.nd,fun _ g=>h.key _ (k _ g),all,h.eye,
        fun q m p g=>bill_cover l n (h.price q m p g)⟩
    obtain ⟨p,r⟩:=Classical.not_forall.mp all
    have m:p∈u:=Classical.byContradiction (fun y=>r (fun v=>False.elim (y v)))
    have no:¬Kernel t α β (L p):=fun k=>r (fun _=>k)
    obtain ⟨e,z⟩:=Classical.not_forall.mp no
    have em:e∈t:=Classical.byContradiction (fun y=>z (fun v=>False.elim (y v)))
    have no':¬∀i,L p (name i e)=α e i*L p e.a+β e i*L p e.b:=fun k=>z (fun _=>k)
    obtain ⟨i,q⟩:=Classical.not_forall.mp no'
    obtain ⟨u',L',v,g⟩:=h.reduce j (a e em i) (a e em .A) (a e em .B)
      (b e em i).1 (b e em i).2 m (fun y=>q (kernel_cut.mp y))
    cases n with
    | zero=>omega
    | succ n=>
      refine ih n (by omega) (fun e m i=>⟨band_wide l 7 (b e m i).1,
        band_wide l 7 (b e m i).2⟩) g (tighten j _ _ _ _ _) ?_ (by omega)
      intro f o
      exact ⟨k f o,kernel_cut.mpr (o _ em _)⟩

theorem rows (a:Seen s t) (b:∀e∈t,∀i,α e i∈l ∧ β e i∈l) (w:s.length≤n):
    ∃u L,Span s (Kernel t α β) (bill (0::1::l) n) u L:=by
  obtain ⟨u,k,g⟩:=seed s l
  exact sift a (fun e m i=>⟨by simp [(b e m i).1],by simp [(b e m i).2]⟩) g
    ⟨fun _ _=>trivial,fun _ _ _=>trivial⟩ (fun _ _=>trivial) (Nat.le_trans k w)
end Beacon
end
end Aperture101.Motion
