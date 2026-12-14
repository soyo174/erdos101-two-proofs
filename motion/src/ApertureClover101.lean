import ApertureJunction101
/- Horner specialization to extra center coordinates does not lose a nonzero coefficient. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Atrium
open Array101.Swift (Pen Map2 Know Arena directions)
open Array101.Pearl (xfield yfield)
variable {P Q L:Pen K} {a₀ b₀ u₀ v₀ x₀ y₀:K} {M:Motor K} {A:List (K×K×K)} {o:Bool}
variable {B:List (K×K)} {x₁ x₂ y₁ y₂ z₁ z₂ s t:K}
open Ridge Meridian
variable {F:ChartCoef K} {P₀ Q₀ H₀:Target K} {u₁ u₂:ExpKey}

theorem link_keys (p:u₁∈ilist n m) (q:u₂∈ilist n k):u₁++u₂∈ilist n (m+k):=by
  induction m generalizing u₁ with
  | zero=>
    simp [ilist] at p
    simpa [p] using q
  | succ m ih=>
    obtain ⟨a,t,b,h,rfl⟩:=in_ilist.mp p
    rw [Nat.succ_add]
    exact i_cons t (ih h)

theorem break_keys (p:u₁∈ilist n (m+k)):∃i∈ilist n m,∃j∈ilist n k,u₁=i++j:=by
  induction m generalizing u₁ with
  | zero=> exact ⟨[],by simp [ilist],u₁,by simpa using p,rfl⟩
  | succ m ih=>
    rw [Nat.succ_add] at p
    obtain ⟨a,t,b,h,rfl⟩:=in_ilist.mp p
    obtain ⟨i,p₀,j,l,rfl⟩:=ih h
    exact ⟨a::i,i_cons t p₀,j,l,rfl⟩

def bind (n:Nat) (F:ChartCoef K) (l:List K):ChartCoef K:=
  fun i=>script n (fun j=>F (i++j)) l

theorem script_fuse (n:Nat) (F:ChartCoef K) (l r:List K):
    script n F (l++r)=script n (bind n F r) l:=by
  induction l generalizing F with
  | nil=>rfl
  | cons z l ih=>
    rw [List.cons_append,script,script]
    congr 1
    funext j
    exact ih (fun i=>F (j::i))

def entries (S:K→Prop) (n m:Nat) (F:ChartCoef K):Prop:=
  (∀i∈ilist n m,S (F i)) ∧ ∃i∈ilist n m,F i≠0

theorem entries.freeze (ch:Unramified K) (s:Base S) (p:Free S l)
    (h:entries S n (m+l.length) F):
    entries (Gen S l) n m (bind n F l.reverse):=by
  constructor
  · intro i x
    apply script_valid (Gen.base S l)
    · intro j k
      rw [List.length_reverse] at k
      exact Gen.sub _ _ (h.1 _ (link_keys x k))
    exact fun _ i=>Gen.has _ (by simpa using i)
  obtain ⟨i,x,d⟩:=h.2
  obtain ⟨u,g,v,t,rfl⟩:=break_keys x
  refine ⟨u,g,fun e=>d ?_⟩
  apply script_untied (l:=l.reverse) ch s (by simpa using p) n (fun i=>F (u++i))
     (fun j k=>h.1 _ (link_keys g (by simpa using k))) e v
  simpa using t

theorem entries.seal (ch:Unramified K) (s:Base S) (p:Free S (keys B))
    (h:entries S n (4+2*B.length) F):
    Active (Gen S (keys B)) n (bind n F (keys B).reverse):=
  entries.freeze (m:=4) ch s p (by simpa [keys_len] using h)

end Atrium
end
end Aperture101.Motion
