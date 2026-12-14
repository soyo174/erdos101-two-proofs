import ApertureDeckhouse101
/- Subtract every ambient scalar projective field without enlarging the residual. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

def fee (p:Rail K) (s t:K):K:=p.2.1-s*p.1+p.2.2*t
def strip (A:List (Rail K)) (B:List (K×K)) (s t:K) (o:Bool):K:=
  match A,B with
  | p::a,b::l=>fee p s t*(if o then b.2 else b.1)+strip a l s t o
  | _,_=>0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem draw_identity (A:List (Rail K)) (B:List (K×K)) (u:y=a*x+b):
    Atrium.draw A (aug B x) true y-a*Atrium.draw A (aug B x) false x=
      strip A B a b false*x + strip A B a b true:=by
  induction A generalizing B with
  | nil=>simp only [Atrium.draw,strip];grind
  | cons p A ih=>
    cases B with
    | nil=>simp only [aug,List.map_nil,Atrium.draw,strip];grind
    | cons q B=>
      have e:=ih B
      simp only [aug,List.map_cons,Atrium.draw,strip,plumb,fee,rail,if_true,Bool.false_eq_true,if_false] at e ⊢
      grind

def cache (M:Motor K) (A:List (Rail K)) (p:K×K) (C:List (K×K)) (v:K×K):K×K:=
  (v.1-(M.m₀ p.1 p.2+strip A C p.1 p.2 false),
   v.2-(M.b₀ p.1 p.2+strip A C p.1 p.2 true))
def trimX (X Y U:V→K) (Z:V→List K) (M:Motor K) (A:List (Rail K)) (p:V):K:=
  U p-(M.X (X p) (Y p)+Atrium.draw A (Z p) false (X p))
def trimY (X Y U:V→K) (Z:V→List K) (M:Motor K) (A:List (Rail K)) (p:V):K:=
  U p-(M.Y (X p) (Y p)+Atrium.draw A (Z p) true (Y p))

def Pages (t:List (Quad V)) (X:V→K) (Z:V→List K) (B:Quad V→List (K×K)):Prop:=
  ∀e∈t,∀i:Role,Z (name i e)=aug (B e) (X (name i e))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cut_identity (r:Raw s t X Y W R) (h:Pages t X Z₀ C₀) (M:Motor K)
    (A:List (Rail K)) (v:e₁∈t) (i:Role):
    let p:=name i e₁
    let z:=cache M A (W e₁) (C₀ e₁) (W₀ e₁)
    trimY X Y V₀ Z₀ M A p-(W e₁).1*trimX X Y U₀ Z₀ M A p-(z.1*X p+z.2)=
      V₀ p-(W e₁).1*U₀ p-((W₀ e₁).1*X p+(W₀ e₁).2):=by
  have y:=r.sh _ v _ (chosen i e₁)
  have f:=M.first y
  have z:=draw_identity A (C₀ e₁) y
  dsimp only [trimX,trimY,cache]
  rw [h _ v i]
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cut_near (r:Raw s t X Y W R) (h:Pages t X Z₀ C₀)
    (c:Near t X U₀ V₀ W W₀ δ) (M:Motor K) (A:List (Rail K)):
    Near t X (trimX X Y U₀ Z₀ M A) (trimY X Y V₀ Z₀ M A) W
      (fun e=>cache M A (W e) (C₀ e) (W₀ e)) δ:=by
  intro e m i
  rw [cut_identity r h M A m i]
  exact c e m i

def Remote (s:List V) (X Y U V₀:V→K) (Z:V→List K) (H:Nat) (ε:K):Prop:=
  ∀M:Motor K,∀A:List (Rail K),
    s.length≤H*count s (fun p=>¬low (trimX X Y U Z M A) (trimY X Y V₀ Z M A) ε p)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Remote.plain (g:Remote s X Y U₀ V₀ Z₀ H ε):
    Distant s X Y U₀ V₀ H ε:=by
  intro M
  simpa only [low,trimX,trimY,Atrium.draw,Semiring.add_zero] using g M []

def price (R:K) (A:List (Rail K)):K:=match A with
  | []=>0
  | p::l=>rad p.1+rad p.2.1+rad p.2.2*R+price R l

theorem price_le (h:0≤R) (A:List (Rail K)):0≤price R A:=by
  induction A with
  | nil=>exact Std.le_refl _
  | cons i l ih=>
    have:=OrderedRing.mul_nonneg (mag_nonneg i.2.2) h
    have:=mag_nonneg i.1;have:=mag_nonneg i.2.1
    rw [price];grind

theorem draw_bound (h:0≤R) (p:Box R x) (g:∀i∈l,rad i≤1) (A:List (Rail K)) (o:Bool):
    rad (Atrium.draw A l o x)≤price R A:=by
  induction A generalizing l with
  | nil=>simp only [Atrium.draw,price,rad_box,Box];grind
  | cons i A ih=>
    cases l with
    | nil=>
      have u:=price_le h (i::A)
      rw [Atrium.draw,rad_box] <;> grind [Box]
    | cons z l=>
      have a:=ih (l:=l) (fun _ k=>g _ (List.mem_cons.mpr (.inr k)))
      have b:rad (plumb i o x)≤rad i.1+rad i.2.1+rad i.2.2*R:=by
        have c:=rad_add (rail i o) (i.2.2*x)
        have u:=product (Std.le_refl (rad i.2.2)) ((rad_box _ _).mpr p)
        have:=mag_nonneg i.1;have:=mag_nonneg i.2.1
        unfold plumb;unfold rail at *
        split at * <;> grind
      have u:=product b (g z (by simp))
      rw [Atrium.draw,price]
      have:=rad_add (plumb i o x*z) (Atrium.draw A l o x)
      grind


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Facet.quiet (μ:Facet s t X W Y₁ σ₁ τ₁ J R) (p:V) (v:p∈s):
    ∀u∈tones (Y₁ p),rad u≤1:=by
  intro u hu
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hu
  exact μ.frame.scale i.succ (Fin.succ_ne_zero _) _ v

theorem gauged (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B H:Nat) (ε:K)
    (rp:1≤R) (dp:0<d) (bp:0<B) (ep:0<ε) (M:Motor K) (A:List (Rail K)):
    ∃N:Nat,0<N ∧ ∃η:K,0<η ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K}
        {Z:V→List K} {C:Quad V→List (K×K)},
      N≤s.length→Raw s T x y w R→Strong s T d→Height s T x y w→
      Pages T x Z C→(∀p∈s,∀z∈Z p,rad z≤1)→
      Near T x U V₀ w S η→(∀i∈s,Box 1 (U i)∧Box 1 (V₀ i))→
      Remote s x y U V₀ Z H ε→
        B*count s (low (trimX x y U Z M A) (trimY x y V₀ Z M A) η)<s.length:=by
  let H₀:=brim M R+price R A
  have pos:0≤R:=by grind
  have ap:1≤H₀:=by have:=brim_pos M rp;have:=price_le pos A;unfold H₀;grind
  have lp:1≤Array101.Reed.room R (H₀+1):=by
    have:=OrderedRing.mul_nonneg (show 0≤H₀ by grind) pos
    unfold Array101.Reed.room;grind
  obtain ⟨N,np,η,p,r⟩:=surge law cg bar cp _ d B H lp dp bp ep
  refine ⟨N,np,if η≤1 then η else 1,by split <;> grind,?_⟩
  intro s T x y U V₀ w S Z C n q z h j a c b g
  have t (i:V) (m:i∈s):low (trimX x y U Z M A) (trimY x y V₀ Z M A) H₀ i:=by
    obtain ⟨k,l⟩:=motorBound M rp (q.bx _ m) (h.small _ m)
    obtain ⟨f,d⟩:=b _ m
    have ξ:=draw_bound pos (q.bx _ m) (a _ m) A false
    have ζ:=draw_bound pos ((h.small _ m).widen rp) (a _ m) A true
    have b₁:=rad_add (M.X (x i) (y i)) (Atrium.draw A (Z i) false (x i))
    have b₂:=rad_add (M.Y (x i) (y i)) (Atrium.draw A (Z i) true (y i))
    dsimp only [low,trimX,trimY,H₀,brim]
    rw [Semiring.add_assoc,←rad_box,←rad_box]
    exact ⟨Array101.Reed.diff ((rad_box _ _).mpr f) (by grind),
      Array101.Reed.diff ((rad_box _ _).mpr d) (by grind)⟩
  have y₀:=raised q h (cut_near q j c M A) (by split <;> grind) rp ap t
  have r₀:=r n (y₀.widen (by split <;> grind)) z (g M A)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B
    (count_mono _ (fun i _=>low_widen (show (if η≤1 then η else 1)≤η by split <;> grind) i))) r₀

end Ridge
end
end Aperture101.Motion
