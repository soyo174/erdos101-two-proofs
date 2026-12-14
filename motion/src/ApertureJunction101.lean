import AperturePeel101
/- Generic coordinates on a free affine line, and coefficient-field transport when fixing a graph coordinate. -/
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

def keys (B:List (K×K)):List K:=B.flatMap (fun u=>[u.1,u.2])
def aug (B:List (K×K)) (x:K):List K:=B.map (fun u=>u.1*x+u.2)
def tip (B:List (K×K)) (a b x:K):List K:=aug B x++[a*x+b,x]
def arm (B:List (K×K)) (a b x y z:K):List K:=keys B++[b,a,x,y,z]

omit [Field K] in
theorem keys_len (B:List (K×K)):(keys B).length=2*B.length:=by
  induction B with
  | nil=>rfl
  | cons p l h=>
    change (p.1::p.2::keys l).length=_
    simp only [List.length_cons,h]
    omega

theorem recover (m:Base T) (f:∀i∈tip B a b x,T i)
    (g:∀i∈B.map Prod.fst++[a,y,z],T i):∀i∈arm B a b x y z,T i:=by
  have l:T x:=f _ (by simp [tip])
  have k:T a:=g _ (by simp)
  have j:T (a*x+b):=f _ (by simp [tip])
  have go (α β:K) (h:T α) (q:T (α*x+β)):T β:=by
    rw [show β=α*x+β-α*x by grind only]
    exact m.sub q (m.mul h l)
  intro i h
  rcases List.mem_append.mp h with e|u
  · obtain ⟨⟨a',b'⟩,t,y₀⟩:=List.mem_flatMap.mp e
    have x₀:T a':=g _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,t,rfl⟩))
    have i₀:T b':=go _ _ x₀ (f _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,t,rfl⟩)))
    simp at y₀;grind only
  have by₀:T y:=g _ (by simp)
  have bz₀:T z:=g _ (by simp)
  have bb:=go a b k j
  simp at u
  grind only

theorem tip_free (r:Base S) (f:Free S (arm B a b x y z)):Free S (tip B a b x):=by
  let m:=tip B a b x
  let n:=B.map Prod.fst++[a,y,z]
  have g:=Gen.base S (m++n)
  have q:=recover (B:=B) (x:=x) (y:=y) (z:=z) (a:=a) (b:=b) g
    (fun _ i=>Gen.has _ (List.mem_append_left _ i))
    (fun _ i=>Gen.has _ (List.mem_append_right _ i))
  have j:=rank_transport r f (r:=m++n) (by simp [m,n,tip,arm,aug,keys_len];omega) q
  exact (split_rank r j).1

def live (S:K→Prop) (B:List (K×K)) (a b x u v:K):Prop:=
  Arena S (tip B a b x) u ∧ Arena S (tip B a b x) v

theorem change_base:
    Below (Arena S (tip ((s,t)::B) a b x)) (Arena (Gen S [s,t]) (tip B a b x)):=by
  let F:=Gen S [s,t]
  let H:=tip B a b x
  let T:=Arena F H
  have r:=Arena.base F H
  have j:Below F T:=Arena.sub _ _
  have m:T s:=j (Gen.has _ (by simp))
  have n:T t:=j (Gen.has _ (by simp))
  have k:T x:=Arena.has F (by simp [H,tip])
  apply Arena.absorb ((Gen.sub S [s,t]).trans j)
  intro u l
  change u∈(s*x+t)::H at l
  rcases List.mem_cons.mp l with rfl|w
  · exact r.add (r.mul m k) n
  exact Arena.has F w

theorem live.lower (h:live S ((s,t)::B) a b x u v):
    live (Gen S [s,t]) B a b x u v:=
  ⟨change_base h.1,change_base h.2⟩

theorem live.bare (ch:Unramified K) (h:live S [] a b x u v):traveling S a b x u v:=by
  have e:Below (Arena S (tip [] a b x)) (Arena S [x,a*x+b]):=by
    apply Arena.absorb (Arena.sub S [x,a*x+b])
    intro i j
    exact Arena.has _ (by simp [tip,aug] at j ⊢;grind only)
  exact fun _=>⟨Know.dep ch (Gen.base _ _) (e h.1),Know.dep ch (Gen.base _ _) (e h.2)⟩

theorem many_triple (ch:Unramified K) (p:Base S) (g:Free S (arm B a b x y z))
    (h₁:live S B a b x x₁ x₂) (h₂:live S B a b y y₁ y₂) (h₃:live S B a b z z₁ z₂)
    (l₁:x₂-a*x₁=c*x+d) (l₂:y₂-a*y₁=c*y+d) (l₃:z₂-a*z₁=c*z+d):
    ∃M:Motor K,∃A:List (Rail K),Stamps (Know S) M ∧ Marked (Know S) A ∧ A.length=B.length ∧
      painted M A x (a*x+b) (aug B x) x₁ x₂ ∧
      painted M A y (a*y+b) (aug B y) y₁ y₂ ∧
      painted M A z (a*z+b) (aug B z) z₁ z₂:=by
  induction B generalizing S with
  | nil=>
    obtain ⟨p₀,q₀,r₀,t₀,u₀,v₀,i₀,j₀,t,h,j,k⟩:=projected_triple ch p
      (show Free S [b,a,x,y,z] from g) (h₁.bare ch) (h₂.bare ch) (h₃.bare ch) l₁ l₂ l₃
    refine ⟨⟨p₀,q₀,r₀,t₀,u₀,v₀,i₀,j₀⟩,[],?_,(by intro _ q;cases q),rfl,?_⟩
    · have i:∀x∈[p₀,q₀,r₀,t₀,u₀,v₀,i₀,j₀],Know S x:=fun x a=>Know.of_dep ch p (t x a)
      simpa [Stamps] using i
    · simp only [painted,draw,Semiring.add_zero,Motor.X,Motor.Y]
      exact ⟨h,j,k⟩
  | cons w B ih=>
    obtain ⟨s,t⟩:=w
    have q:Free (Gen S [s,t]) (arm B a b x y z):=(split_rank (l:=[s,t]) p g).2
    obtain ⟨M,A,C,D,N,h,j,k⟩:=ih (Gen.base _ _) q h₁.lower h₂.lower h₃.lower
    have f:Free S ([s,t]++tip B a b x):=by
      have v:Free S ([s,t]++tip B a b x++(B.map Prod.fst++[a,y,z])):=by
        apply rank_transport p g
        · simp [arm,tip,aug,keys_len];omega
        intro i m
        change i∈s::t::arm B a b x y z at m
        let W:=([s,t]++tip B a b x++(B.map Prod.fst++[a,y,z]))
        have r:=Gen.base S W
        rcases List.mem_cons.mp m with h|m
        · exact Gen.has _ (by simp [h])
        rcases List.mem_cons.mp m with h|m
        · exact Gen.has _ (by simp [h])
        exact recover r (fun _ h=>Gen.has _ (List.mem_append_left _
          (List.mem_append_right [s,t] h))) (fun _ h=>Gen.has _ (List.mem_append_right _ h)) i m
      exact (split_rank p v).1
    have n:A.length=(aug B x).length:=by simp [aug,N]
    obtain ⟨L,A',m,q,p',w⟩:=through ch p f C D n h h₁.1 h₁.2
    exact ⟨L,A',m,q,by simp [p',N],w _ _ _ _ _ h,w _ _ _ _ _ j,w _ _ _ _ _ k⟩

end Atrium
end
end Aperture101.Motion
