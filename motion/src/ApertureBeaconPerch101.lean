import ApertureBeaconColor101
/- A common subfield for genuine, unweighted, closed holonomy products. -/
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

structure Perch (table:Book V (Quad V) B) (s:List V) (X:V→K) (D:(V→K)→Prop) : Prop where
  space:Space D
  one:D (fun _=>1)
  sub:∀b,table.sh b⊆s
  parent:∀b,Key D s (table.sh b)
  children:∀b,FullKeys (table.sh b) (table.rows b) X table.z

theorem Family.colors_agree (a:Family table X A₀ D l) (k:Perch table s₀ X D)
    (y:Tree table E) (b:Base S) (w:∀x∈l,S x) (z:E):
    ∃G₀:(V→K)→Prop,Repro D G₀ S s₀ ∧ (∀f,G₀ f→D f) ∧
      ∀i,∀p∈table.sh (y.host i),Color S G₀ p:=by
  let P:=fun j=>table.sh j
  let t:=y.host z
  let G:=Tint D S (P t) (A₀ t)
  have g:∀f,G f→D f:=fun _ f=>f.1
  have d:Repro D G S s₀:=(a.sheet t).replay k.space k.one (k.parent t) b w
  have agree:Agree table (fun p=>decide (Color S G p)) (fun j=>palette S G (P j)):=
    fun j=>(a.sheet j).colored (k.children _) b w d g (k.sub j)
  have home:palette S G (P t)=true:=
    decide_eq_true (fun p m=>⟨_,(a.sheet t).nonzero p,fun _ f=>f.2 p m⟩)
  refine ⟨G,d,g,fun i=>of_decide_eq_true ?_⟩
  exact (y.simultaneous agree i z).trans home

theorem ratio_zero (m:X q=X r₀):Ratio X p q r₀=0:=by
  unfold Ratio;rw [m];grind

theorem read_charge (b:Base S) (d:Repro D G₀ S s₀) (g:∀f,G₀ f→D f)
    (a:Sheet s t X Z D l n) (v:Seen s t) (e₀:s⊆s₀)
    (m:e∈t) (i j k:Role) (r:∀p∈s,Ray S G₀ p (h p))
    (u:Ratio X (name i e) (name j e) (name k e)≠0) :
    S (charge X h (name i e) (name j e) (name k e)):=by
  let p:=name i e
  let q:=name j e
  let c:=name k e
  have dp:p∈s:=v _ m _
  have dq:q∈s:=v _ m _
  have dc:c∈s:=v _ m _
  have d₀:X q-X c≠0:=by intro j;exact u (ratio_zero (by grind))
  have d₁:=(r q dq).1
  let a₀:=(X q-X c)⁻¹*(h q)⁻¹
  let f:=fun x=>a₀*(X x-X c)
  have l₀:Scalar t X f:=⟨fun _=>a₀,fun _=>0-a₀*X c,by
    intro e m i;unfold f;grind only⟩
  obtain ⟨F,m₀,r₀⟩:=a.extend l₀
  obtain ⟨π,i₀,j₀⟩:=Trace.project b (show (1:K)≠0 by grind)
  obtain ⟨G,G₁,G₂⟩:=d F m₀ π i₀
  have hq:=G₂ _ (e₀ dq) _ (r _ dq)
  have hc:=G₂ _ (e₀ dc) _ (r _ dc)
  have q₀:h q*f q=1:=by unfold f a₀;grind
  have c₀:h c*f c=0:=by unfold f;grind
  rw [r₀ _ dq,q₀,j₀] at hq
  rw [r₀ _ dc,c₀,π.zero] at hc
  have g₁:G q=(h q)⁻¹:=by grind
  have g₂:G c=0:=by have :=(r c dc).1;grind
  obtain ⟨U,W,r₂⟩:=a.restrict (g _ G₁)
  have y:G p=U e*X p+W e:=r₂ e m i
  have z:G q=U e*X q+W e:=r₂ e m j
  have o:G c=U e*X c+W e:=r₂ e m k
  have z₀:U e=a₀:=by unfold a₀;grind
  have h₀:G p=f p:=by unfold f;grind only
  have h₁:charge X h p q c=h p*G p:=by
    rw [h₀];unfold charge Ratio f a₀;grind only
  rw [h₁]
  exact (r p dp).2 G G₁


theorem Family.gauge (a:Family table X A₀ D l) (k:Perch table s₀ X D)
    (y:Tree table E) (b:Base S) (w:∀x∈l,S x):
    ∃h:V→K,(∀p,h p≠0) ∧ ∀e,Marked y e→∀i j k,
      Ratio X (name i e) (name j e) (name k e)≠0→
      S (charge X h (name i e) (name j e) (name k e)):=by
  by_cases z:Nonempty E
  · obtain ⟨v⟩:=z
    obtain ⟨G,d,g,j⟩:=a.colors_agree k y b w v
    obtain ⟨h,n,v⟩:=colors S G
    refine ⟨_,n,?_⟩
    rintro e ⟨i,m⟩ a₀ b₀ c₀ f
    exact read_charge b d g (a.sheet _) (a.cover _) (k.sub _) m a₀ b₀ c₀
      (fun p q=>v p (j i p q)) f
  exact ⟨fun _=>1,fun _=>by grind,fun _ h=>h.elim fun i _=>False.elim (z ⟨i⟩)⟩

theorem subfield_trails {R:Quad V→Prop} (b:Base S) (n:∀p,Z p≠0)
    (h:∀e,R e→∀i j k,Ratio X (name i e) (name j e) (name k e)≠0→
      S (charge X Z (name i e) (name j e) (name k e)))
    (v:Trail R X p q x) : S (toll Z p q x):=by
  induction v with
  | stay p=>
    rw [toll,Field.mul_inv_cancel (n p),Semiring.mul_one]; exact b.one
  | arc e m i j k u=>exact h e m i j k u
  | turn a ih=>
    rw [toll_swap n]
    apply (show ∀z:K,S z→S z⁻¹ by
      intro z j
      by_cases k:z=0
      · rw [k,Field.inv_zero];exact b.zero
      exact b.inv j k) _ ih
  | join a b₀ i j=>
    rw [toll_join n];exact b.mul i j

theorem Family.field (a:Family table X A₀ D l) (k:Perch table s₀ X D)
    (y:Tree table E) (b:Base S) (w:∀x∈l,S x) (r:Trail (Marked y) X p p x):S x:=by
  obtain ⟨h,n,z⟩:=a.gauge k y b w
  have j:=subfield_trails b n z r
  rwa [toll,Field.mul_inv_cancel (n _),Semiring.mul_one] at j
end Beacon
end
end Aperture101.Motion
