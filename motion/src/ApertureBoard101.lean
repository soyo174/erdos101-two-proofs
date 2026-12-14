import ApertureChart101
/- Transfer finitely many squarefree root certificates back to the same dense rows without parameter loss. -/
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

theorem transport_simple {z:Nat→K} {a:Nat→Nat→K}
    (u:simple n (fun j=>Germ.mk A (fun k=>a k j)) (Germ.mk A z)):
    A.p (fun k=>simple n (a k) (z k)):=by
  obtain ⟨h,l,g⟩:=u
  rw [stripe_natural] at h
  have h':A.p (fun k=>stripe (n+2) (a k) (z k)=0):=(agree_iff _ _ (fun _=>0)).mp h
  have l':A.p (fun k=>a k (n+1)≠0):=(diff_iff _ _ (fun _=>0)).mp l
  let v:=fun k j=>((j+1:Nat):K)*a k (j+1)
  have g':A.p (fun k=>stripe (n+1) (v k) (z k)≠0):=by
    apply (diff_iff _ _ (fun _=>0)).mp
    rw [← stripe_natural (A:=A) (n+1) z v];exact g
  exact A.more (A.both h' (A.both l' g')) (fun _ p=>p)

def roots (J:Deck V) (l:List (Nat→K)) (z:Nat→K) (m:Nat) (P:Nat→Prop):Prop:=
  ∃k:Nat,k<m ∧ ∃F:Nat→Nat→ChartCoef K,
    ∀n,P n→simple k (fun j=>script m (F (J.board n) j) (l.map (fun g=>g n))) (z n)

theorem local_root (ch:Unramified K) {z:Nat→K}
    (f:Free (fiber A J.board) (l₀.map (Germ.mk A)))
    (e:Dep (Gen (fiber A J.board) (l₀.map (Germ.mk A))) (Germ.mk A z)):
    ∃N:Nat,∀m,N≤m→∃P:Nat→Prop,A.p P ∧ roots J l₀ z m P:=by
  obtain ⟨N,h⟩:=uniform_root (ch.cloud A) (ground _ _) f e
  refine ⟨N,?_⟩
  intro m v
  obtain ⟨k,mk,F,p,t⟩:=h m v
  let G:Nat→Nat→ChartCoef K:=fun n j i=>(p j i).choose n
  let a:=fun n j=>script m (G (J.board n) j) (l₀.map (fun g=>g n))
  have w:(fun j=>Germ.mk A (fun n=>a n j))=(fun j=>script m (F j) (l₀.map (Germ.mk A))):=by
    funext j
    change Germ.mk A (fun n=>script m (G (J.board n) j) (l₀.map (fun g=>g n)))=_
    rw [← script_natural (A:=A) m l₀ (fun n=>G (J.board n) j)]
    have u:(fun i=>Germ.mk A (fun n=>G (J.board n) j i))=F j:=by
      funext i;exact (p j i).choose_spec
    rw [u]
  rw [←w] at t
  exact ⟨_,transport_simple (a:=a) t,k,mk,G,fun _ a=>a⟩

theorem roots.smaller {z:Nat→K} (p:roots J l₀ z m P) (f:∀n,Q n→P n):roots J l₀ z m Q:=by
  obtain ⟨k,g,w,t⟩:=p
  exact ⟨k,g,w,fun n m=>t n (f _ m)⟩

theorem combined_root (ch:Unramified K) {r₀:List (Nat→K)}
    (f:Free (fiber A J.board) (l₀.map (Germ.mk A)))
    (e:∀z∈r₀,Dep (Gen (fiber A J.board) (l₀.map (Germ.mk A))) (Germ.mk A z)):
    ∃N:Nat,∀m,N≤m→∃P:Nat→Prop,A.p P ∧ ∀z∈r₀,roots J l₀ z m P:=by
  induction r₀ with
  | nil=>exact ⟨0,fun _ _=>⟨fun _=>True,A.all (fun _=>trivial),by simp⟩⟩
  | cons z l ih=>
    obtain ⟨a,u⟩:=local_root ch f (e z (by simp))
    obtain ⟨b,v⟩:=ih (fun y h=>e y (by simp [h]))
    refine ⟨a+b,?_⟩
    intro m t
    obtain ⟨p,g,w⟩:=u m (by omega)
    obtain ⟨q,h,r⟩:=v m (by omega)
    refine ⟨_,A.both g h,?_⟩
    intro y k
    rcases List.mem_cons.mp k with rfl|k
    · exact w.smaller (fun _ l=>l.1)
    exact (r y k).smaller (fun _ l=>l.2)

abbrev feeding (J:Deck V) (L:Tracks V K):List (Nat→K):=book J L .A++book J L .B
abbrev wanted (J:Deck V) (L:Tracks V K):List (Nat→K):=book J L .C++book J L .D

theorem transfer (v:∀z∈wanted J L,roots J (feeding J L) z m P) (n:Nat):
    Array101.Meadow.ruled (atBoard L n) (cards J P n) m:=by
  intro i hi g h
  obtain ⟨f,t,rfl⟩:=List.mem_map.mp h
  let z:=fun n=>f (J.board n) (J.slot i n)
  have p:z∈wanted J L:=by
    have y:z∈book J L i:=List.mem_map_of_mem t
    rcases hi with rfl|rfl
    · exact List.mem_append_left _ y
    exact List.mem_append_right _ y
  obtain ⟨k,u,G,b⟩:=v _ p
  refine ⟨k,u,G n,?_⟩
  intro e he
  obtain ⟨a,w⟩:=Array101.Abel.selected.mp he
  have h:=b _ w
  have s:J.board (J.code n e)=n:=by unfold Deck.board;rw [J.recover n e a]
  have r:z (J.code n e)=f n (name i e):=by
    unfold z Deck.slot Deck.row
    rw [s,J.recover n e a]
  unfold feeding at h
  rw [r,List.map_append,slot_read a,slot_read a] at h
  simp only [s] at h
  exact h

end Harbor
end
end Aperture101.Motion
