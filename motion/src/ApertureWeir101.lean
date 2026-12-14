import ApertureCardinal101
/- Propagation and transverse slopes on an expanding physical table. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Parallel
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

theorem positive {P:V→Prop} (i:p₀∈σ) (p:P p₀):0<count σ P:=by
  show 0<(Net.part σ P).length
  exact List.length_pos_of_mem (Net.mem.mpr ⟨i,p⟩)

omit [Field K] in
theorem same_values (j:Strong σ E J) {f:V→K}
    (h:∀e∈E,∀i o:Role,f (name i e)=f (name o e)) (u:p₀∈σ):
    ∀i∈σ,f i=f p₀:=by
  intro q l
  apply Classical.byContradiction;intro n
  let P:V→Prop:=fun i=>f i=f p₀
  have a:=positive (P:=P) u rfl
  have b:=positive (P:=fun i=>¬P i) l n
  have z:count E (link P)=0:=by
    unfold count
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro e he m
    obtain ⟨i,o,pi,po⟩:=_root_.of_decide_eq_true m
    exact po ((h e he o i).trans pi)
  have y:=j P
  rw [z,Nat.mul_zero] at y
  exact Nat.not_le_of_gt (Nat.mul_pos a b) y

theorem linearized (j:Strong σ E J) (g:Lift E X Y (fun _=>a) ν) (u:p₀∈σ):
    ∀i∈σ,Y i=a*X i+(Y p₀-a*X p₀):=by
  have z:∀i∈σ,Y i-a*X i=Y p₀-a*X p₀:=by
    apply same_values (f:=fun i=>Y i-a*X i) j _ u
    intro e k i q
    rw [g e k i,g e k q];grind
  intro i h
  have :=z i h
  grind

variable [LE K]

theorem distinct (j:Strong σ E J) (r:Raw σ E X Y W R) (l:2≤E.length):
    ∃e∈E,∃f∈E,(W e).1≠(W f).1:=by
  have ex:∃e∈E,∃f∈E,e≠f:=by
    have nd:=r.gr.nd
    clear r j
    match E with
    | []=>simp at l
    | [_]=>simp at l
    | e::f::t=>exact ⟨e,by simp,f,by simp,fun q=>(List.nodup_cons.mp nd).1 (by simp [q])⟩
  obtain ⟨e,he,f,hf,n⟩:=ex
  apply Classical.byContradiction;intro k
  have eq (z:Quad V) (u:z∈E):(W z).1=(W e).1:=Classical.byContradiction (fun m=>k ⟨z,u,e,he,m⟩)
  have h:Lift E X Y (fun _=>(W e).1) (fun z=>(W z).2):=by
    intro z hz o
    rw [←eq z hz]
    exact r.sh z hz _ (chosen o z)
  have a:=designate r.gr .A e he
  have b:=designate r.gr .A f hf
  have c:=linearized j h a _ b
  have t:=h e he .A
  have y:=h f hf .A
  exact n (r.collision he hf (Prod.ext (eq _ hf).symm (by grind only)))

theorem common_rate (j:Strong σ E J) (r:Raw σ E X Y W R) (l:2≤E.length)
    (q:Quad V→K)
    (a:∀e∈E,∀f∈E,((W e).1-(W f).1)*(q e-q f)=0):∃v:K,∀e∈E,q e=v:=by
  obtain ⟨e,he,f,hf,n⟩:=distinct j r l
  have p:=a e he f hf
  have u:q f=q e:=by grind
  refine ⟨q e,?_⟩
  intro g hg
  have v:=a e he g hg
  have w:=a f hf g hg
  by_cases z:(W e).1=(W g).1
  · have b:(W f).1≠(W g).1:=by grind
    rw [u] at w
    grind
  grind
end Parallel
end
end Aperture101.Motion
