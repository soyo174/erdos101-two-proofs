import ApertureZone101
/- Flag centers with strictly positive weights, chosen by successive bisection. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


namespace Borsuk
open Array101.Hol (count)
open Array101.Harp (dot)
variable {N:Nat}

variable {f g:List V→Bool} {a:V} {L:List V} {R:V→V} {μ:List V→V}
  {j n:Nat} {h:V→Prop} {color:V→Nat} {sgn:V→Bool} {b₀:Bool}
open Array101.Harp (unit Linear dot_linear)
abbrev Vec (K:Type) (N:Nat):=Fin (N+1)→K
variable {a₀ b₁:Vec K N} {q:Vec K N→K} {L₁ L₂:List (Vec K N)} {p:Fin (N+1)}
  {d₀ r₀ δ ε:K}

variable {a b:K}
def blend:List (Vec K N)→Vec K N
  | []=>fun _=>0
  | [a]=>a
  | a::b::l=>fun i=>(a i+blend (b::l) i)*(2:K)⁻¹

def anti (v:Vec K N):Vec K N:=fun i=>-v i

theorem anti_twice : Involutive (anti (K:=K) (N:=N)):=by
  intro x;funext i;unfold anti;grind

theorem odd_blend : Odd (blend (K:=K) (N:=N)) anti:=by
  intro x l
  induction l generalizing x with
  | nil=>rfl
  | cons y l ih=>
    rw [List.map_cons,blend,ih y,blend]
    funext i;unfold anti;grind

theorem lin_anti (h:Linear q) (v:Vec K N):q (anti v)= -q v:=by
  have e:=h.scale v (-1)
  have a:anti v=(fun i=>(-1:K)*v i):=by funext i;unfold anti;grind
  rw [a,e];grind

theorem lin_blend (h:Linear q) (x y:Vec K N) (l:List (Vec K N)):
    q (blend (x::y::l))=(q x+q (blend (y::l)))*(2:K)⁻¹:=by
  rw [blend]
  have a:(fun i=>(x i+blend (y::l) i)*(2:K)⁻¹)=
      (fun i=>(2:K)⁻¹*(x i+1*blend (y::l) i)):=by funext i;grind
  rw [a,h.scale,h];grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem twice_inv (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]: (2:K)*(2:K)⁻¹=1:=
  Field.mul_inv_cancel (by grind)

theorem lin_two (h:Linear q) (x y:Vec K N) (l:List (Vec K N)):
    2*q (blend (x::y::l))=q x+q (blend (y::l)):=by
  rw [lin_blend h];have e:=twice_inv K;grind

theorem extent (h:Linear q) (p:L₁≠[]) (o:∀v∈L₁,a≤q v ∧ q v≤b):
    a≤q (blend L₁) ∧ q (blend L₁)≤b:=by
  induction L₁ with
  | nil=>contradiction
  | cons x l ih=>
    cases l with
    | nil=>exact o x (.head _)
    | cons y l=>
      have e:=lin_two h x y l
      have t:=o x (.head _)
      have w:=ih (by simp) (fun v g=>o v (.tail _ g))
      grind only

theorem Branch.extent (h:Linear q) (p:Branch blend L₁ L₂) (o:∀v∈L₁,a≤q v ∧ q v≤b):
    ∀v∈L₂,a≤q v ∧ q v≤b:=by
  induction p with
  | base=>simp
  | step i _ _ ih=>
    intro v t
    rcases List.mem_cons.mp t with rfl|l
    · exact Borsuk.extent h (by simp) o
    exact ih (fun _ u=>o _ (i.subset u)) v l

theorem Inside.extent (h:Linear q) (p:Inside blend k L₁ L₂) (o:∀v∈L₁,a≤q v ∧ q v≤b):
    ∀v∈L₂,a≤q v ∧ q v≤b:=by
  induction p with
  | now=>exact o
  | more w _ ih=>exact ih (w.extent h o)


section axes
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem commute_dot (v w:Vec K N):dot v w=dot w v:=by
  unfold dot
  have h:(fun i=>v i*w i)=(fun i=>w i*v i):=by funext i;grind
  rw [h]

theorem read_unit (i:Fin (N+1)) (v:Vec K N):dot (unit i) v=v i:=by
  have l:Linear (fun z:Vec K N=>z i):=fun _ _ _=>rfl
  have q:(fun j:Fin (N+1)=>(unit j:Vec K N) i)=unit i:=by
    funext j;unfold unit;split <;> split <;>grind
  have s:=l.dot_units v
  rw [q] at s;exact s.symm

def poleAt (K:Type) [Field K] (N i:Nat):Vec K N:=
  if h:i<N+1 then unit ⟨i,h⟩ else fun _=>0

theorem Cap.axis (c:Cap anti (poleAt K N) j L₁) (t:j≤N):
    ∀v∈L₁,∃i:Fin (N+1),i.val≤j ∧ (v=unit i ∨ v=anti (unit i)):=by
  induction c with
  | tip=>
    intro v e;rw [List.mem_singleton.mp e]
    exact ⟨⟨0,by omega⟩,Nat.le_refl _,.inl (by simp [poleAt])⟩
  | @north n l z ih=>
    intro v e
    rcases List.mem_cons.mp e with rfl|m
    · exact ⟨⟨n+1,by omega⟩,Nat.le_refl _,.inl (by simp [poleAt,show n+1<N+1 by omega])⟩
    obtain ⟨i,r,u⟩:=ih (by omega) v m
    exact ⟨i,by omega,u⟩
  | @south n l z ih=>
    intro v e
    rcases List.mem_cons.mp e with rfl|m
    · exact ⟨⟨n+1,by omega⟩,Nat.le_refl _,.inl (by simp [poleAt,show n+1<N+1 by omega])⟩
    obtain ⟨w,p,rfl⟩:=List.mem_map.mp m
    obtain ⟨i,r,rfl|rfl⟩:=ih (by omega) w p
    · exact ⟨i,by omega,.inr rfl⟩
    exact ⟨i,by omega,.inl (anti_twice _)⟩

theorem cap_arm {n:Nat} (s:n≤N) (c:Cap anti (poleAt K N) n L₁)
    (h:∀v∈L₁,dot a₀ v=1) {b:Vec K N} (g:∀i:Fin (N+1),i.val≤n→b i=a₀ i):
    ∀v∈L₁,dot b v=1:=by
  intro v e
  have q:=h _ e
  obtain ⟨i,l,rfl|rfl⟩:=c.axis s _ e
  · rw [commute_dot,read_unit] at q ⊢;rw [g i l,q]
  rw [lin_anti (dot_linear _),commute_dot,read_unit] at q ⊢;rw [g i l,q]

end axes

theorem Cap.support (c:Cap anti (poleAt K N) j L₁) (t:j≤N):
    ∃a:Vec K N,(∀i,Box 1 (a i)) ∧ ∀v∈L₁,dot a v=1:=by
  induction c with
  | tip=>
    refine ⟨fun _=>1,fun _=>by unfold Box;grind,?_⟩
    intro v e
    rw [List.mem_singleton.mp e,commute_dot]
    simp [poleAt,read_unit]
  | @north n l c ih=>
    obtain ⟨a,h,w⟩:=ih (by omega)
    let b:Vec K N:=fun i=>if i.val=n+1 then 1 else a i
    refine ⟨b,?_,?_⟩
    · intro i;have z:=h i;unfold b Box at *;split <;>grind
    intro v e
    rcases List.mem_cons.mp e with rfl|m
    · rw [commute_dot]
      simp [poleAt,show n+1<N+1 by omega,read_unit,b]
    exact cap_arm (by omega) c w (b:=b) (by intro i g;unfold b;split <;>grind) v m
  | @south n l c ih=>
    obtain ⟨a,h,w⟩:=ih (by omega)
    let b:Vec K N:=fun i=>if i.val=n+1 then 1 else -a i
    refine ⟨b,?_,?_⟩
    · intro i;have z:=h i;unfold b Box at *;split <;>grind
    intro v e
    rcases List.mem_cons.mp e with rfl|m
    · rw [commute_dot]
      simp [poleAt,show n+1<N+1 by omega,read_unit,b]
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp m
    have y:=cap_arm (by omega) c w (b:=anti b)
      (by intro i g;unfold anti b;split <;>grind) z hz
    rw [commute_dot,lin_anti (dot_linear _)] at y
    rw [lin_anti (dot_linear _),commute_dot,y]

def Surface (v:Vec K N):Prop:=(∀i,Box 1 (v i)) ∧ ∃a:Vec K N,(∀i,Box 1 (a i)) ∧ dot a v=1

theorem inside_surface (c:Cap anti (poleAt K N) j L₁) (t:j≤N)
    (r:Inside blend k L₁ L₂) (v:Vec K N) (e:v∈L₂):Surface v:=by
  obtain ⟨a,h,w⟩:=c.support t
  refine ⟨?_,a,h,?_⟩
  · intro i
    have lin:Linear (fun p:Vec K N=>p i):=fun _ _ _=>rfl
    have z:∀b∈L₁,-1≤b i ∧ b i≤1:=by
      intro b m
      obtain ⟨l,_,rfl|rfl⟩:=c.axis t _ m <;> simp only [anti,unit] <;>split <;>grind
    exact r.extent lin z v e
  have g:=r.extent (dot_linear a) (a:=1) (b:=1) (by intro u j;rw [w _ j];grind) v e
  grind

end Borsuk

end
end Aperture101.Motion
