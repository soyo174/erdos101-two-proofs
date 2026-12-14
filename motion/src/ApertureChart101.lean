import ApertureStore101
/- Simple-root polynomials with scripted coefficients over an arbitrary free tuple. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Harbor
open Census Pendulum Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A B:Ultra} {J:Deck V} {R:K}
  {X Y Z:Table K} {i j o:Role}
  {P Q:Nat→Prop} {l₀:List (Nat→K)} {u₀:Nat→ChartCoef K}
  {d h D:Nat} {L:Role→List (Nat→V→K)}

open Array101.Meadow (simple)

theorem cast_in (b:Base S) (n:Nat):S (n:K):=by
  induction n with
  | zero=>rw [Semiring.natCast_zero];exact b.zero
  | succ n h=>rw [Semiring.natCast_succ]; exact b.add h b.one

def presentation (S:K→Prop) (_l:List K) (_m:Nat) (F:Nat→ChartCoef K):Prop:=
  ∀j,∀i,S (F j i)

def seedEquation (S:K→Prop) (l:List K) (x:K) (k:Nat):Prop:=
  ∃m:Nat,∃F:Nat→ChartCoef K,presentation S l m F ∧
    stripe k (fun j=>script m (F j) l) x=0 ∧ (∃j<k,script m (F j) l≠0)

theorem first_equation (ch:Unramified K) (b:Base S) (f:Free S l) (e:Dep (Gen S l) x):
    ∃k,seedEquation S l x k:=by
  apply Classical.byContradiction; intro no
  have p:=rank_transport (r:=l.reverse) b f (by simp) (fun _ h=>Gen.has _ (by simp [h]))
  have u:=script_untied ch b p
  have a:Untied S (x::l):=by
    intro d g h t i v
    obtain ⟨j,k,w,q,rfl⟩:=in_ilist.mp v
    have ne:script d (fun i=>g (j::i)) l=0:=by
      apply Classical.byContradiction
      intro r
      let F:Nat→ChartCoef K:=fun j i=>if j<d ∧ i∈ilist d l.length then g (j::i) else 0
      have z:∀j,∀i,S (F j i):=by
        intro j i
        unfold F;split
        · next a=> exact h _ (i_cons a.1 a.2)
        exact b.zero
      have z':∀j<d,script d (F j) l=script d (fun i=>g (j::i)) l:=by
        intro j a
        exact script_pad (Nat.le_refl _) (fun w q=>by simp [F,a,q]) (fun w q=>by simp [F,q])
      apply no
      refine ⟨d,d,F,z,?_,j,k,by rw [z' _ k];exact r⟩
      rw [stripe_pad (u₀:=fun j=>script d (fun i=>g (j::i)) l) (Nat.le_refl d) z'
        (fun _ h w=>by omega)]
      exact t
    exact u d (fun i=>g (j::i)) (fun i v=>h _ (i_cons k v)) ne w q
  have s:Free S (l.reverse++[x]):=Untied.free b (by simpa using a)
  have q:Free S (l++[x]):=rank_transport b s (by simp) (fun _ h=>Gen.has _ (by simpa using h))
  cases (split_rank (l:=l) b q).2 with
  | cons k _=>exact k e

theorem regular_root (ch:Unramified K) (b:Base S) (f:Free S l) (e:Dep (Gen S l) x):
    ∃k m:Nat,∃F:Nat→ChartCoef K,(∀j,∀i,S (F j i)) ∧
      simple k (fun j=>script m (F j) l) x:=by
  obtain ⟨n,t⟩:=first_equation ch b f e
  obtain ⟨j,⟨m,F,g,q,z,v,r⟩,mn⟩:=least_cost (P:=seedEquation S l x) t
  match j with
  | 0=>omega
  | 1=>
    rw [show z=0 by omega] at r
    rw [stripe,stripe] at q
    grind only
  | k+2=>
    have lead:script m (F (k+1)) l≠0:=by
      intro u
      have w:z<k+1:=by
        apply Nat.lt_of_not_ge;intro i
        rw [show z=k+1 by omega] at r;exact r u
      have a:seedEquation S l x (k+1):=by
        refine ⟨m,F,g,?_,z,w,r⟩
        rw [← stripe_pad (v₀:=fun j=>script m (F j) l) (n:=k+2) (by omega) (fun _ _=>rfl)
          (fun j l h=>by rw [show j=k+1 by omega];exact u)]
        exact q
      have:=mn _ a;omega
    refine ⟨k,m,F,g,q,lead,?_⟩
    intro hit
    let H:Nat→ChartCoef K:=fun j i=>((j+1:Nat):K)*F (j+1) i
    have d:seedEquation S l x (k+1):=by
      refine ⟨m,H,fun j i=>b.mul (cast_in b _) (g _ _),?_,k,by omega,?_⟩
      · simp only [H,script_scale]; exact hit
      simp only [H,script_scale]
      have h:=ch (k+1) (by omega)
      grind only
    have:=mn _ d;omega

theorem uniform_root (ch:Unramified K) (b:Base S) (f:Free S l) (e:Dep (Gen S l) x):
    ∃N:Nat,∀n:Nat,N≤n→∃k:Nat,k<n ∧ ∃F:Nat→ChartCoef K,(∀j,∀i,S (F j i)) ∧
      simple k (fun j=>script n (F j) l) x:=by
  obtain ⟨k,m,F,u,q⟩:=regular_root ch b f e
  refine ⟨k+m+1,?_⟩
  intro n h
  let G:Nat→ChartCoef K:=fun j i=>if i∈ilist m l.length then F j i else 0
  refine ⟨k,by omega,G,?_,?_⟩
  · intro j i
    unfold G;split
    · exact u _ _
    exact b.zero
  have e:(fun j=>script n (G j) l)=(fun j=>script m (F j) l):=by
    funext j
    exact script_pad (by omega) (fun i z=>by simp [G,z]) (fun i z=>by simp [G,z])
  rw [e];exact q

end Harbor

end
end Aperture101.Motion
