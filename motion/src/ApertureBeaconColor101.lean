import ApertureBeaconPhase101
/- In each sheet, membership in one fixed subfield chart is sparse or universal. -/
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

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

variable {G₀:(V→K)→Prop} {J₀:V→V→K} {s₀:List V} {Z₀:V→K} {π:Trace.Map S}

def FullKeys (s:List V) (t:List (Quad V)) (X:V→K) (n:Nat) : Prop :=
  ∀F:List V,F⊆s→F.Nodup→s.length<(2*n)*F.length→Key (Scalar t X) s F

theorem Image.bright (a:Image s t X l Z u L) (k:FullKeys s t X n)
    (h:F⊆s) (nd:F.Nodup) (v:∀p∈F,L q p=0) (m:q∈u):
    (2*n)*F.length≤s.length:=by
  apply Nat.le_of_not_lt
  intro r
  have d:=k _ h nd r _ (a.columns q m)
    (fun p i=>by change (Z p)⁻¹*L q p=0;rw [v _ i,Semiring.mul_zero]) q (a.sub m)
  change (Z q)⁻¹*L q q=0 at d
  rw [a.eye _ m _ m,show atom (K:=K) q q=1 from if_pos rfl] at d
  have :=a.nonzero q
  grind

theorem Image.intersect (a:Image s t X l Z u L) (k:FullKeys s t X n)
    (h:F⊆s) (nd:F.Nodup) (v:s.length<n*F.length) (m:q∈u) (j:r₀∈u):
    ∃p∈F,L q p≠0 ∧ L r₀ p≠0:=by
  apply Classical.byContradiction
  intro x
  let b:V→Bool:=fun p=>decide (L q p=0)
  let left:=F.filter fun p=>b p == true
  let right:=F.filter fun p=>b p == false
  have l:(2*n)*left.length≤s.length:=by
    refine a.bright k (List.filter_sublist.subset.trans h) (List.filter_sublist.nodup nd) ?_ m
    intro p y
    simpa [b] using (List.mem_filter.mp y).2
  have r:(2*n)*right.length≤s.length:=by
    refine a.bright k (List.filter_sublist.subset.trans h) (List.filter_sublist.nodup nd) ?_ j
    intro p y
    obtain ⟨z,w⟩:=List.mem_filter.mp y
    have g:L q p≠0:=by simpa [b] using w
    exact Classical.byContradiction fun e=>x ⟨_,z,g,e⟩
  have y:left.length+right.length=F.length:=Array101.Palette.complement b true F
  rw [←y,Nat.mul_add] at v
  rw [Nat.mul_assoc] at l r
  omega

theorem colors (S:K→Prop) (G₀:(V→K)→Prop) :
    ∃h:V→K,(∀p,h p≠0) ∧ ∀p,Color S G₀ p→Ray S G₀ p (h p):=by
  have r:∀p,∃c:K,c≠0 ∧ (Color S G₀ p→Ray S G₀ p c):=by
    intro p
    by_cases b:Color S G₀ p
    · obtain ⟨u,m⟩:=b
      exact ⟨u,m.1,fun _=>m⟩
    exact ⟨1,by grind,fun j=>False.elim (b j)⟩
  obtain ⟨h,k⟩:=Classical.axiomOfChoice r
  exact ⟨_,fun p=>(k p).1,fun p=>(k p).2⟩

theorem Sheet.paint (a:Sheet s t X Z D l n) (k:FullKeys s t X n)
    (b:Base S) (w:∀x∈l,S x) (d:Repro D G₀ S s₀) (g:∀f,G₀ f→D f)
    (e:s⊆s₀) (h:F⊆s) (nd:F.Nodup) (v:s.length<n*F.length)
    (j:∀p∈F,Color S G₀ p):∀p∈s,Color S G₀ p:=by
  obtain ⟨u,L,m,r⟩:=a.fit F h (a.large F h nd v)
  obtain ⟨p,o⟩:=F.exists_mem_of_ne_nil (by intro h;rw [h] at v;simp at v)
  obtain ⟨q,m₀,_⟩:=r.awake (h o)
  obtain ⟨c,nz,sel⟩:=colors S G₀
  have y:∀i∈u,Ray S G₀ i (c i):=fun i v=>sel _ (j _ (m v))
  refine phase_all (p:=q) r b w (fun f m=>a.restrict (g _ m)) nz y ?_
  intro i n
  obtain ⟨z,x,h₁,h₂⟩:=r.intersect k h nd v m₀ n
  have z₀:=sel _ (j z x)
  exact phase_triangle b a.nonzero nz
    (a.share r b w d g e y m₀ (h x) z₀ h₁) (a.share r b w d g e y n (h x) z₀ h₂)

def palette (S:K→Prop) (G₀:(V→K)→Prop) (s:List V) :=
  decide (∀p∈s,Color S G₀ p)

theorem Sheet.colored (a:Sheet s t X Z D l n) (k:FullKeys s t X n)
    (b:Base S) (w:∀x∈l,S x) (d:Repro D G₀ S s₀) (g:∀f,G₀ f→D f)
    (e:s⊆s₀) : n*(s.filter (off (fun p=>decide (Color S G₀ p)) (palette S G₀ s))).length≤s.length:=by
  let F:=s.filter (off (fun p=>decide (Color S G₀ p)) (palette S G₀ s))
  apply Nat.le_of_not_lt
  intro m
  change s.length<n*F.length at m
  have y:F⊆s:=List.filter_sublist.subset
  have u:∀p∈F,decide (Color S G₀ p)≠palette S G₀ s:=
    fun p i=>(off_eq ..).mp (List.mem_filter.mp i).2
  obtain ⟨p,v⟩:=F.exists_mem_of_ne_nil (by intro q;rw [q] at m;simp at m)
  have x:¬∀p∈s,Color S G₀ p:=by
    intro l
    exact u p v ((decide_eq_true (l p (y v))).trans (decide_eq_true l).symm)
  refine x (a.paint k b w d g e y (List.filter_sublist.nodup a.nd) m ?_)
  intro i j
  apply Classical.byContradiction
  intro z
  exact u i j ((decide_eq_false z).trans (decide_eq_false x).symm)

end Beacon
end
end Aperture101.Motion
