import ReedStep101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

def code (H δ:K) (S:Quad V→K×K) (j:Nat×Nat) (e:Quad V) :=
  Box δ ((S e).1-rung H δ j.1) ∧ Box δ ((S e).2-rung H δ j.2)
def Align (T:List (Quad V)) (x:V→K) (S:Quad V→K×K) (δ:K):Prop:=
  ∀e∈T,∀f∈T,∀i j:Role,name i e=name j f→
    Box δ ((S e).2-(S f).2+x (name i e)*((S e).1-(S f).1))
def left (T:List (Quad V)) (p:V):Prop:=∃e∈T,p=e.a ∨ p=e.b
def right (T:List (Quad V)) (p:V):Prop:=∃e∈T,p=e.c ∨ p=e.d
def meet (T:List (Quad V)) (p:V):Prop:=∃e∈T,∃i:Role,p=name i e
def bar (R:K):K:=3+2*R
def wide (R:K):K:=(2+2*R)*bar R

variable {I₀ J₀:Nat×Nat} {a₀ b₀:V} {M₀:List (Nat×Nat)}

theorem intercept {a b u v:K} (k:Box R a) (p:Box δ b) (q:Box δ u)
    (w:Box δ (z₁-a*(b-u)+v)) (t:Box δ v) (s:Box δ c₀):
    z₁+c₀≤bar R*δ:=by
  have u₁:rad (a*(b-u))≤R*(δ+δ):=by
    rw [mag_mul]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left
      (show rad (b-u)≤δ+δ by unfold rad;unfold Box at *;grind) (mag_nonneg _))
      (OrderedRing.mul_le_mul_of_nonneg_right ((rad_box _ _).mpr k)
       (show 0≤δ+δ by unfold Box at p;grind))
  have h:=((rad_box _ _).mp u₁).2
  have y:z₁-a*(b-u)+v+a*(b-u)+(-v+c₀)≤δ+R*(δ+δ)+(δ+δ):=by unfold Box at *;grind
  rw [show z₁-a*(b-u)+v+a*(b-u)+(-v+c₀)=z₁+c₀ by grind,
    show δ+R*(δ+δ)+(δ+δ)=bar R*δ by unfold bar;grind] at y
  exact y

theorem touch (q:Raw s T x y w R) (h:Align T x S δ)
    (a:meet (select T (code H δ S I₀)) a₀) (b:meet (select T (code H δ S J₀)) a₀):
    rung H δ I₀.2-rung H δ J₀.2+x a₀*(rung H δ I₀.1-rung H δ J₀.1)≤bar R*δ:=by
  obtain ⟨e,he,i,rfl⟩:=a
  obtain ⟨f,hf,j,u⟩:=b
  obtain ⟨me,p,r⟩:=select_in he
  obtain ⟨mf,k,t⟩:=select_in hf
  have g:=h _ me _ mf i j u
  have b:=intercept (z₁:=rung H δ I₀.2-rung H δ J₀.2+x (name i e)*(rung H δ I₀.1-rung H δ J₀.1)-
    ((S f).2-rung H δ J₀.2)) (q.bx _ (Meadow.seen q me i)) k p 
    (by unfold Box at g ⊢;grind) r t
  grind


theorem angle {u v a b:K} (s:0<δ) (p:Box R a) (h:a+1≤b)
    (w:v+b*u≤bar R*δ) (l:-v-a*u≤bar R*δ) (j:v+a*u≤bar R*δ)
    (r:-v-b*u≤bar R*δ) : u≤wide R*δ ∧ v≤wide R*δ:=by
  have rp:0≤R:=by unfold Box at p;grind
  have y:0≤bar R*δ:=OrderedRing.mul_nonneg (by unfold bar;grind) (by grind)
  have o:rad u≤2*(bar R*δ):=by
    have z:rad ((b-a)*u)≤2*(bar R*δ):=by
      rw [show (b-a)*u=(v+b*u)+(-v-a*u) by grind]
      have ll:v+b*u+(-v-a*u)≤2*(bar R*δ):=by grind
      have rr:v+b*u+(-v-a*u)≥-(2*(bar R*δ)):=by grind
      unfold rad;grind
    rw [mag_mul] at z
    have i:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤rad (b-a) by unfold rad;grind)
      (mag_nonneg u)
    rw [Semiring.one_mul] at i
    exact Std.le_trans i z
  have t:=OrderedRing.mul_le_mul_of_nonneg_right
    ((rad_box _ _).mpr p) (mag_nonneg u)
  rw [←mag_mul] at t
  have v₀:=OrderedRing.mul_le_mul_of_nonneg_left o rp
  have w₀:=OrderedRing.mul_nonneg rp (show 0≤2*(bar R*δ) by grind)
  rw [show wide R*δ=2*(bar R*δ)+R*(2*(bar R*δ)) by unfold wide;grind]
  have :=((rad_box _ _).mp t).1
  have :=((rad_box _ _).mp o).2
  grind

end
end Array101.Reed
#print axioms Array101.Reed.angle