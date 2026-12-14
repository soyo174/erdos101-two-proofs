import ApertureEqualizer101
import ApertureSecant101
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [CommRing K]

namespace Mix

variable {s : List J}
def tot (s : List J) (f : J → K) := (s.map f).sum
@[simp] theorem tn (f : J → K) : tot [] f=0 := rfl
@[simp] theorem tc (i : J) (s : List J) (f : J → K) :
    tot (i::s) f = f i + tot s f := by simp [tot]

theorem distribute (s : List J) (a : K) (f : J → K) :
    tot s (fun i => a*f i) = a * tot s f := by
  induction s <;> simp_all <;> grind

theorem minus (s : List J) (f g : J → K) :
    tot s (fun i => f i - g i) = tot s f - tot s g := by
  induction s <;> simp_all <;> grind

theorem const (s : List J) (a : K) : tot s (fun _ => a) = (s.length:K) * a := by
  induction s <;> simp_all <;> grind

theorem same {f g : J → K} (h : ∀ i ∈ s, f i = g i) : tot s f = tot s g := by
  induction s <;> simp_all

def ext (z : I → K) (F : List I → K) : List I → K
  | [] => 0
  | r::t => z r * F t - ext z (fun w => F (r::w)) t

def det (g : J → I → K) : List J → List I → K
  | [] => fun r => if r=[] then 1 else 0
  | j::s => ext (g j) (det g s)

variable {g : J → I → K}

theorem ext_neg (z : I → K) (F : List I → K) (t : List I) :
    ext z (fun u => -F u) t = -ext z F t := by
  induction t generalizing F with
  | nil => rw [ext,ext];grind
  | cons r t h =>
    rw [ext,ext,h (fun w => F (r::w))];grind


theorem ext_linear (z : I → K) (F G : List I → K) (c : K) (t : List I) :
    ext z (fun u => c * F u - G u) t = c * ext z F t - ext z G t := by
  induction t generalizing F G with
  | nil => rw [ext,ext,ext];grind
  | cons r t h =>
    rw [ext,ext,ext,h (fun w => F (r::w)) (fun w => G (r::w))];grind

theorem ext_start (z v : I → K) (F : List I → K) (r : I) (t : List I) :
    ext z (ext v F) (r::t) =
      z r * ext v F t - v r * ext z F t + ext z (ext v (fun w => F (r::w))) t := by
  rw [ext]
  have e : (fun w => ext v F (r::w)) = (fun w => v r * F w - ext v (fun b => F (r::b)) w) := by
    funext w;rw [ext]
  rw [e,ext_linear];grind

theorem ext_swap (z v : I → K) (F : List I → K) (t : List I) :
    ext z (ext v F) t = -ext v (ext z F) t := by
  induction t generalizing F with
  | nil => rw [ext,ext];grind
  | cons r t h => rw [ext_start,ext_start,h];grind

theorem ext_self (z : I → K) (F : List I → K) (t : List I) :
    ext z (ext z F) t = 0 := by
  induction t generalizing F with
  | nil => rw [ext]
  | cons r t h => rw [ext_start,h];grind

theorem dup (g : J → I → K) {j : J} (h : j∈s) (t : List I) :
    ext (g j) (det g s) t = 0 := by
  induction s generalizing t with
  | nil => contradiction
  | cons a s ih =>
    rw [det]
    rcases List.mem_cons.mp h with rfl | k
    · exact ext_self _ _ _
    · rw [ext_swap,show ext (g j) (det g s) = (fun _ => 0) from funext (ih k)]
      have zero (z : I→K) (r : List I) : ext z (fun _ => 0) r = 0 := by
        induction r <;> simp_all only [ext] <;> grind
      rw [zero];grind

theorem ext_sum (g : J → I → K) (s : List J) (c : J → K) (F : List I → K) (t : List I) :
    ext (fun r => tot s (fun j => c j * g j r)) F t =
      tot s (fun j => c j * ext (g j) F t) := by
  induction t generalizing F with
  | nil => simp only [ext,Semiring.mul_zero,const]
  | cons r t h =>
    rw [ext,h]
    rw [show tot s (fun j => c j * g j r) * F t = F t * tot s (fun j => c j * g j r) by grind,
      ← distribute,←minus]
    apply same
    intro j _
    rw [ext];grind


theorem ext_scale (z : I → K) (F : List I → K) (c : K) (t : List I) :
    ext z (fun u => c*F u) t = c*ext z F t := by
  induction t generalizing F with
  | nil => rw [ext,ext];grind
  | cons r t h => rw [ext,ext,h (fun w => F (r::w))];grind

theorem detach (g : J → I → K) {j : J} (m : j∈s) :
    ∃ q : List J, ∃ k : K, (∀ f : J → K, tot s f=f j+tot q f) ∧
      ∀ t, det g s t=k*det g (j::q) t := by
  induction s with
  | nil => contradiction
  | cons a r h =>
    rcases List.mem_cons.mp m with eq|m
    · subst a; exact ⟨r,1,fun f => tc _ _ _,fun t => by rw [Semiring.one_mul]⟩
    obtain ⟨q,k,u,v⟩ := h m
    refine ⟨a::q,-k,?_,?_⟩
    · intro f;rw [tc,tc,u];grind
    · intro t
      rw [det,show det g r=fun t => k*det g (j::q) t from funext v,ext_scale,
        det,ext_swap,det,det]
      grind

/-- Cramer's implication over the tensor ring, with no cancellation. -/
theorem annihilate (g : J → I → K) (c : J→K)
    (h : ∀ i, tot s (fun j => c j*g j i)=0) {j : J} (m : j∈s) (t : List I) :
    c j * det g s t=0 := by
  obtain ⟨q,k,u,v⟩ := detach g m
  have w : (fun i => tot (j::q) (fun j => c j*g j i))=(fun _ => 0) := by
    funext i;rw [tc,← u (fun b => c b*g b i),h]
  have z : ∀ F : List I→K, ext (fun _ => 0) F t = 0 := by
    induction t with
    | nil => exact fun _ => rfl
    | cons i t h => intro F;rw [ext,h];grind
  have b := ext_sum g (j::q) c (det g q) t
  rw [w,z,tc,same (s:=q) (g:=fun _ => 0) (by intro i hi;rw [dup g hi];grind),const] at b
  rw [v,det];grind

end Mix

end
end Aperture101.Trace
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]

namespace Mix
variable {S : K → Prop} {l r : List K} {s : List J}

theorem image_ext (z : I → Bi S) (F : List I → Bi S) (t : List I) :
    (Bi.diagonal S).m (ext z F t) =
      Cofactor.ext (fun i => (Bi.diagonal S).m (z i)) (fun r => (Bi.diagonal S).m (F r)) t := by
  induction t generalizing F with
  | nil => rw [ext,Cofactor.ext,(Bi.diagonal S).zero]
  | cons i t h =>
    rw [ext,Cofactor.ext,(Bi.diagonal S).sub,(Bi.diagonal S).mul,
      h (fun w => F (i::w))]

theorem image_det (g : J → I → Bi S) (s : List J) (t : List I) :
    (Bi.diagonal S).m (det g s t) =
      Cofactor.det (fun j i => (Bi.diagonal S).m (g j i)) s t := by
  induction s generalizing t with
  | nil =>
    rw [det,Cofactor.det]
    by_cases ht : t=[]
    · simp only [if_pos ht,(Bi.diagonal S).one]
    · simp only [if_neg ht,(Bi.diagonal S).zero]
  | cons j s h =>
    rw [det,Cofactor.det,image_ext,show (fun w => (Bi.diagonal S).m (det g s w)) =
      Cofactor.det (fun j i => (Bi.diagonal S).m (g j i)) s from funext h]

theorem pack_ext (z : I → Bi S) (F : List I → Bi S) (t : List I)
    (a : ∀ i, Pack S l (z i)) (b : ∀ q, Pack S r (F q)) :
    Pack S (times l r) (ext z F t) := by
  induction t generalizing F with
  | nil => rw [ext];exact .zero
  | cons i t h =>
    rw [ext]
    exact ((a i).prod (b t)).sub (h _ (fun w => b _))

theorem pack_det (g : J → I → Bi S)
    (h : ∀ j∈s, ∀ i, Pack S l (g j i)) (t : List I) :
    Pack S (pow l s.length) (det g s t) := by
  induction s generalizing t with
  | nil =>
    simp only [det,List.length_nil,pow]
    by_cases ht : t=[]
    · simp only [if_pos ht];exact .one S
    · simp only [if_neg ht];exact .zero
  | cons j s ih =>
    rw [det,List.length_cons,pow]
    exact pack_ext _ _ _ (h j (by simp)) (ih (fun k hk => h k (by simp [hk])))

theorem bounded (g : J → I → Bi S) (B : Base S)
    (nd : s.Nodup) (c : J→K)
    (diag : Cofactor.Resolves s (fun j i => (Bi.diagonal S).m (g j i)))
    (pack : ∀ j∈s, ∀ i, Pack S l (g j i))
    (ker : ∀ i, tot s (fun j => ((Bi.r S).m (c j)-(Bi.l S).m (c j))*g j i) = 0) :
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (c j)) ∧
    ∃ b : List K, b.length=l.length^s.length ∧ ∀ z, U z → Span S b z := by
  obtain ⟨t,_,no⟩ := Cofactor.minor _ nd diag
  have d : Bi.diag (det g s t) ≠ 0 := by rw [←image_det] at no;exact no
  obtain ⟨b,hb,laws⟩ := (pack_det g pack t).finite B d
  refine ⟨Equal (det g s t),Equal.field _ B,fun _ z => Equal.base _ z,?_,b,
    hb.trans (pow_size _ _),laws⟩
  intro j m
  have h := annihilate g _ ker m t
  unfold Equal
  grind

end Mix

end
end Aperture101.Trace
