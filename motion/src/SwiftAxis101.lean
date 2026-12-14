import SwiftKnow101
import ApertureHinge101
namespace Array101.Swift
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v i j : K}
  {l l' : List K}

variable {P Q H D:Pen K} {p q o:Mark K} {Y:K→K}

theorem wind (ch:Unramified K) (b:Base F) (d:Diff F):
    ∃P:Pen K,∀⦃i⦄,F i→P i=d.fn i:=by
  obtain ⟨Q,h⟩:=grow_all ch b d
  exact ⟨⟨Q.fn,fun _ _=>Q.sub trivial trivial,fun _ _=>Q.mul trivial trivial⟩,fun _ m=>h m⟩

theorem soar (ch:Unramified K) (b:Base F) (a:¬Dep F x):
    ∃P:Pen K,P.quiet F ∧ P x=1:=by
  obtain ⟨d,j,k⟩:=move_one ch b a (show x∈[x] by simp)
  obtain ⟨P,h⟩:=wind ch (Gen.base _ _) d
  exact ⟨P,fun i e=>(h (Gen.sub _ _ e)).trans (j i e),(h (Gen.has _ (by simp))).trans k⟩

theorem Know.dep (ch:Unramified K) (b:Base F) (f:Know F x):Dep F x:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨P,r,h⟩:=soar ch b no
  have c:=f P r
  grind

theorem Pen.supply (ch:Unramified K) (b:Base F) (f:Free F l) (y:K→K):
    ∃P:Pen K,P.quiet F ∧ ∀i∈l,P i=y i:=by
  induction f generalizing y with
  | nil=>exact ⟨Pen.null K,fun _ _=>rfl,by simp⟩
  | @cons T x l a _ ih=>
    obtain ⟨P,p,t⟩:=soar ch b a
    obtain ⟨Q,q,z⟩:=ih (Gen.base _ _) (fun i=>y i - y x * P i)
    refine ⟨Q.plus P (y x),(q.nest (Gen.sub _ _)).add p _,?_⟩
    intro i hi
    change Q i+y x*P i=y i
    rcases List.mem_cons.mp hi with rfl|u
    · have a:=q (show Gen T [i] i from Gen.has _ (by simp))
      grind
    rw [z _ u];grind

theorem Separate.relay (h:Separate F p q) (ch:Unramified K) (b:Base F) (a:P.quiet F):
    ∃Q:Pen K, Q.quiet F ∧ Q.matching P (Own F p) ∧ Q.quiet (Own F q):=by
  obtain ⟨l,r,_,_,z,m,n⟩:=h
  have g:Free F (r++l):=rank_transport b z (by simp [Nat.add_comm])
    (fun _ u=>Gen.has _ (by rw [List.mem_append];rw [List.mem_append] at u;exact u.symm))
  obtain ⟨Q,v,w⟩:=Pen.supply ch (Gen.base F r) (split_rank b g).2 P.fn
  have d:=v.nest (Gen.sub F r)
  have e:=((d.eq a).gen w)
  exact ⟨Q,d,(d.eq a).gen (fun _ i=>e.dep ch (Gen.base _ _) (m _ i)),
    d.gen (fun _ i=>v.dep ch (Gen.base _ _) (n _ i))⟩

def Clan (F:K→Prop) (p:Mark K):K→Prop:=Know (Own F p)

theorem Clan.base (F:K→Prop) (p:Mark K):Base (Clan F p):=Know.base _
theorem Clan.sub (F:K→Prop) (p:Mark K):Below F (Clan F p):=Arena.sub _ _
theorem Clan.has (F:K→Prop) (i:x∈data p):Clan F p x:=Arena.has _ i

theorem Pen.hold (m:P.quiet F) (a:P q.x=0) (b:P q.y=0)
    (u:P q.u=0) (v:P q.v=0) (l:P q.l=0) (k:P q.m=0):P.quiet (Own F q):=by
  apply m.gen
  simp [data,a,b,u,v,l,k]

theorem directions (ch:Unramified K) (b:Base F) (f:Free F [x,y]):
    ∃P Q:Pen K,P.quiet F ∧ Q.quiet F ∧ P x=1 ∧ P y=0 ∧ Q x=0 ∧ Q y=1:=by
  obtain ⟨u,a,g,h⟩:=pair_diff b f b.one b.zero
  obtain ⟨v,l,m,n⟩:=pair_diff b f b.zero b.one
  obtain ⟨P,p⟩:=wind ch (Gen.base _ _) u
  obtain ⟨Q,q⟩:=wind ch (Gen.base _ _) v
  have j:Gen F [x,y] x:=Gen.has _ (by simp)
  have k:Gen F [x,y] y:=Gen.has _ (by simp)
  exact ⟨P,Q,fun _ e=>(p (Gen.sub _ _ e)).trans (a _ e),
    fun _ e=>(q (Gen.sub _ _ e)).trans (l _ e),(p j).trans g,(p k).trans h,
    (q j).trans m,(q k).trans n⟩
end
end Array101.Swift
#print axioms Array101.Swift.Separate.relay