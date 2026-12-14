import ApertureKeel101
/- Five-variable equations as Horner trees; exact degree bounds and compact-support indexing. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Glint
abbrev ExpKey := List Nat
abbrev ChartCoef (K:Type) := ExpKey→K

def ilist (n:Nat):Nat→List ExpKey
 | 0 => [[]]
 | k+1 => (List.range n).flatMap fun j=>(ilist n k).map (j::·)

theorem in_ilist {l:ExpKey} : l∈ilist n (m+1) ↔ ∃j<n,∃v∈ilist n m,l=j::v:=by
  simp only [ilist,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨fun ⟨j,u,v,w,p⟩=>⟨j,u,v,w,p.symm⟩,fun ⟨j,u,v,w,p⟩=>⟨j,u,v,w,p.symm⟩⟩

theorem i_cons {l:ExpKey} (j:k<n) (v:l∈ilist n m) : k::l∈ilist n (m+1):=
  in_ilist.mpr ⟨k,j,l,v,rfl⟩

theorem length_exp {l:ExpKey} (e:l∈ilist n m):l.length=m:=by
  induction m generalizing l with
  | zero=>simp [ilist] at e; rw [e]; rfl
  | succ m ih=>
    obtain ⟨j,_,v,h,rfl⟩:=in_ilist.mp e
    rw [List.length_cons,ih h]

def script (n:Nat) : ChartCoef K→List K→K
  | f,[]=>f []
  | f,a::l=>stripe n (fun j=>script n (fun i=>f (j::i)) l) a

theorem script_scale (n:Nat) (l:List K) (u:K) (f:ChartCoef K):
    script n (fun j=>u*f j) l=u*script n f l :=by
  induction l generalizing f with
  | nil=>rfl
  | cons a l ih=>
    simp only [script,ih,stripe_scale]

theorem script_zero {f:ChartCoef K} (h:∀i∈ilist n l.length, f i=0):script n f l=0:=by
  induction l generalizing f with
  | nil=>exact h [] (by simp [ilist])
  | cons a l ih=>
    rw [script]; apply stripe_zero
    intro j m; apply ih; exact fun i v=>h _ (i_cons m v)

theorem script_sub (n:Nat) (l:List K) (f g:ChartCoef K):
    script n (fun j=>f j-g j) l=script n f l-script n g l:=by
  induction l generalizing f g with
  | nil=>rfl
  | cons a l ih=>simp only [script,ih,stripe_diff]

theorem X_next {P:K→K→K}(h:ScreenPoly K n P):
    ScreenPoly K (n+1) (fun a b=>P a b*a):=by
  induction h with
  | zero=>simp only [Semiring.zero_mul];exact .zero
  | mono c i j m=>
    rw [show (fun x y=>c*x^i*y^j*x)=(fun x y=>c*x^(i+1)*y^j) by
      funext x y;rw [Semiring.pow_succ];grind]
    exact .mono _ _ _ (by omega)
  | @sub p q _ _ a b=>
    rw [show (fun x y=>(p x y-q x y)*x)=(fun x y=>p x y*x-q x y*x) by funext;grind]
    exact a.sub b

theorem Y_next {P:K→K→K}(h:ScreenPoly K n P):
    ScreenPoly K (n+1) (fun a b=>P a b*b):=by
  induction h with
  | zero=>simp only [Semiring.zero_mul];exact .zero
  | mono c i j m=>
    rw [show (fun x y=>c*x^i*y^j*y)=(fun x y=>c*x^i*y^(j+1)) by
      funext x y;rw [Semiring.pow_succ];grind]
    exact .mono _ _ _ (by omega)
  | @sub p q _ _ a b=>
    rw [show (fun x y=>(p x y-q x y)*y)=(fun x y=>p x y*y-q x y*y) by funext;grind]
    exact a.sub b

theorem screen_plus {P Q:K→K→K} (h:ScreenPoly K n P) (u:ScreenPoly K n Q):
    ScreenPoly K n (fun x y=>P x y+Q x y):=by
  rw [show (fun x y=>P x y+Q x y)=(fun x y=>P x y-(0-Q x y)) by funext;grind]
  exact h.sub (.sub .zero u)

theorem screen_y (n:Nat) (f:Nat→K):ScreenPoly K n (fun _ y=>stripe n f y):=by
  induction n generalizing f with
  | zero=>simp only [stripe];exact .zero
  | succ n ih=>
    simp only [stripe]
    exact screen_plus ((screen_const _).more (by omega)) (Y_next (ih _))

theorem screen_xy (n m:Nat) (f:Nat→Nat→K) :
    ScreenPoly K (n+m) (fun x y=>stripe n (fun i=>stripe m (f i) y) x):=by
  induction n generalizing f with
  | zero=>simp only [stripe];exact .zero
  | succ n ih=>
    rw [Nat.succ_add]
    simp only [stripe]
    exact screen_plus ((screen_y m (f 0)).more (by omega)) (X_next (ih (fun i=>f (i+1))))

theorem screen (n:Nat) (f:ChartCoef K): ScreenPoly K (n+n) (fun x y=>script n f [x,y]):=
  screen_xy n n (fun i j=>f [i,j])

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {f:ChartCoef K} {i₀ j₀:Nat} {c₀:Nat→K}

theorem nonzero_stripe (a:i₀<n) (u:c₀ i₀≠0):∃x:K,stripe n c₀ x≠0:=by
  obtain ⟨l,_,p⟩:=few_roots (u₀:=c₀) ⟨i₀,a,u⟩
  obtain ⟨b,_,g,_⟩:=extreme id l
  exact ⟨b+1,fun r=>by have h:=g _ (p _ r);simp only [id,Box] at h;grind⟩

def behind (f:ChartCoef K) (j:Trio) (p:ExpKey):=f (j.1::j.2.1::j.2.2::p)

def faced (n:Nat) (f:ChartCoef K) (j:Trio) (x y:K):=script n (behind f j) [x,y]

theorem live (a:∃j∈ilist n 5,f j≠0):living n (n+n) (faced n f):=by
  obtain ⟨k,h,q⟩:=a
  obtain ⟨r,u,k₁,h₁,rfl⟩:=in_ilist.mp h
  obtain ⟨s,v,k₂,h₂,rfl⟩:=in_ilist.mp h₁
  obtain ⟨t,m,k₃,h₃,rfl⟩:=in_ilist.mp h₂
  obtain ⟨i,i₁,k₄,h₄,rfl⟩:=in_ilist.mp h₃
  obtain ⟨j,j₁,l,h₅,rfl⟩:=in_ilist.mp h₄
  rw [List.mem_singleton.mp h₅] at q
  obtain ⟨y,u₁⟩:=nonzero_stripe (c₀:=fun d=>f [r,s,t,i,d]) j₁ q
  obtain ⟨x,u₂⟩:=nonzero_stripe (c₀:=fun i=>stripe n (fun d=>f [r,s,t,i,d]) y) i₁ u₁
  exact ⟨fun p _=>screen n (behind f p),(r,s,t),in_cube.mpr ⟨u,v,m⟩,x,y,u₂⟩

end
end Aperture101.Motion
