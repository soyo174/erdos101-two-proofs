import AperturePole101
import ApertureShore101
/- The full field of marked directions is a uniformly bounded extension over any field containing a positive-density pool of them. -/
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
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Array101.Wave (Strong)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {L:Nat→List K} {ν:Quad V→K} {e₀:Quad V} {p₀:V}

variable {J B:Nat}

theorem inherited (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (bp:0<B):
    ∃N Q:Nat,0<N ∧ 0<Q ∧ ∀{σ:List V} {E:List (Quad V)} {X Y:V→K}
      {W:Quad V→K×K} {S:K→Prop},N≤σ.length→Raw σ E X Y W R→Strong σ E J→
      Base S→σ.length^2≤B*count E (fun e=>S (W e).1)→
      Budget S (Gen S (directions W E)) Q:=by
  obtain ⟨n,z⟩:=Sundial.arch cp (R+R)
  have hp:0≤(R+R)*(n:K):=by
    have q:0≤R+R:=by grind
    exact OrderedRing.mul_nonneg q (Std.le_trans q (Std.le_of_lt z))
  have bp':0<2*B:=by omega
  obtain ⟨N,s,t⟩:=settled law cg bar cp rp bp' B
  obtain ⟨M,_,Q,p,f⟩:=confine law cg bar cp ((R+R)*(n:K)) J (2*B) hp jp bp'
  refine ⟨1+M+2*B*N,Q,by omega,p,?_⟩
  intro σ E X Y W S len r j b many
  let P:=fun e:Quad V=>S (W e).1
  let l:=Net.part E P
  have i:l.Sublist E:=List.filter_sublist
  have h:σ.length^2≤B*l.length:=many
  obtain ⟨u,us,F,fl,v,g,d,k⟩:=Array101.Wave.strong (r.restrict i) (by omega) h
  have a:N≤u.length:=Nat.le_of_mul_le_mul_left (by omega) bp'
  have ne:0<F.length:=by
    have y:=Nat.le_self_pow (show 2≠0 by decide) u.length
    have w:=Nat.le_trans y d
    apply Nat.pos_of_ne_zero
    intro no
    rw [no,Nat.mul_zero] at w;omega
  obtain ⟨e,he⟩:=List.exists_mem_of_ne_nil F (List.ne_nil_of_length_pos ne)
  have same:∀f∈F,S (W f).1:=fun x q=>(Net.mem.mp (fl.subset q)).2
  obtain ⟨y,lo,up,hm⟩:=zoom_window v b same (t a v k d) he (natural b n) (Std.le_of_lt z)
  have perm:=normal_raw r (us.subset (designate v.gr .A e he)) lo up
  have g':u.length≤count σ (Fasten S (normal X e.a y) (normal Y e.a y)):=by
    apply List.Nodup.length_le_of_subset (r.gr.nv.sublist us)
    intro p mp
    exact List.mem_filter.mpr ⟨us.subset mp,_root_.decide_eq_true (hm _ mp)⟩
  have count':=Nat.le_trans g (Nat.mul_le_mul_left (2*B) g')
  exact book_budget _ _ (face X Y W e.a y) (fun _ _=>rfl) (f (by omega) perm j S b count').1

theorem directed (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (bp:0<B):
    ∃N Q:Nat,0<N ∧ 0<Q ∧ ∀{σ:List V} {E:List (Quad V)} {X Y:V→K}
      {W:Quad V→K×K} {S:K→Prop},N≤σ.length→Raw σ E X Y W R→Strong σ E J→
      Base S→σ.length^2≤B*count E (fun e=>S (W e).1)→
      Budget S (Gen S (directions W E)) Q ∧
      ∃H:List (Quad V),H⊆E ∧ H.length≤Q ∧ Gen S (directions W E)=Gen S (directions W H):=by
  obtain ⟨N,Q,p,q,u⟩:=inherited law cg bar cp rp jp bp
  refine ⟨N,Q,p,q,?_⟩
  intro σ E X Y W S l r j b c
  have d:=u l r j b c
  obtain ⟨H,i,m,f⟩:=generating b d
  exact ⟨d,H,i,m,directions_eq i f⟩
end Parallel
end
end Aperture101.Motion
