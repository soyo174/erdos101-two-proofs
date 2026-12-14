import ApertureClover101
/- Changing the base to all extra slopes and intercepts via one independent anchor. -/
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

def mark (B:List (K×K)) (x y:K):List K:=aug B x++[x,y]

theorem aug_keys (g:Base T) (m:∀i∈B.map Prod.fst,T i)
    (f:∀i∈mark B x y,T i):∀i∈keys B,T i:=by
  have p:T x:=f _ (by simp [mark])
  intro i h
  obtain ⟨⟨u,v⟩,e,q⟩:=List.mem_flatMap.mp h
  have w:T u:=m _ (List.mem_map.mpr ⟨_,e,rfl⟩)
  have z:T (u*x+v):=f _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,e,rfl⟩))
  have k:T v:=by rw [show v=u*x+v-u*x by grind];exact g.sub z (g.mul w p)
  simp at q;grind only

theorem of_keys (g:Base T) (m:∀i∈keys B,T i) (f:T x) (z:T y):∀i∈mark B x y,T i:=by
  intro i h
  rcases List.mem_append.mp h with v|v
  · obtain ⟨⟨u,r⟩,e,rfl⟩:=List.mem_map.mp v
    exact g.add (g.mul (m _ (List.mem_flatMap.mpr ⟨_,e,.head _⟩)) f)
      (m _ (List.mem_flatMap.mpr ⟨_,e,.tail _ (.head _)⟩))
  simp at v;grind only

theorem slope_relay (p:Base T) (f:Free T (mark B x y)) (g:∀i∈mark B z w,T i):
    Free T (B.map Prod.fst) ∧ Free (Gen T (keys B)) [x,y]:=by
  let L:=B.map Prod.fst
  let L₀:=L++[x,y]
  have j:=Gen.base T L₀
  have k:=Gen.base T L
  have m:∀i∈keys B,Gen T L i:=aug_keys k (fun _ v=>Gen.has _ v)
      (fun _ v=>Gen.sub _ _ (g _ v))
  have g₀:Below (Gen T L) (Gen T L₀):=
    Gen.into j (Gen.sub _ _) (fun _ v=>Gen.has _ (List.mem_append_left _ v))
  have q:=rank_transport (r:=L₀) p f (by simp [mark,L,L₀,aug])
    (of_keys j (fun _ v=>g₀ (m _ v)) (Gen.has _ (by simp [L₀])) (Gen.has _ (by simp [L₀])))
  obtain ⟨a,b⟩:=split_rank (l:=L) p q
  exact ⟨a,freeFrom b (Gen.into k (Gen.sub _ _) m)⟩

theorem anchor_relay (p:Base S) (q:Base T) (e:Below S T) (f:Free T (mark B x y))
    (g:∀i∈mark B z w,T i) (v:Free S (mark B z w)):
    Free S (keys B) ∧ Free (Gen S (keys B)) [z,w] ∧ Free (Gen T (keys B)) [x,y]:=by
  obtain ⟨j,k⟩:=slope_relay q f g
  have r:=freeOver v q e g j
  let s:=keys B++[z,w]
  have u:=Gen.base S s
  have l:∀i∈keys B,Gen S s i:=fun _ m=>Gen.has _ (List.mem_append_left _ m)
  have h:=rank_transport (r:=s) p r (by simp [s,mark,aug,keys_len];omega) (by
    intro i t
    rcases List.mem_append.mp t with a|a
    · exact of_keys u l (Gen.has _ (by simp [s])) (Gen.has _ (by simp [s])) i a
    obtain ⟨b,w,rfl⟩:=List.mem_map.mp a
    exact l _ (List.mem_flatMap.mpr ⟨_,w,.head _⟩))
  exact ⟨(split_rank p h).1,(split_rank p h).2,k⟩

theorem viewed (q:Base T) (f:Free T (mark B x y))
    (g:∀i∈mark B z w,T i):
    Below (Gen (Gen T (keys B)) [x,y]) (Gen T (mark B x y)):=by
  let L:=mark B x y
  let F:=Gen T L
  have t:=Gen.base T L
  have p:F x:=Gen.has _ (by simp [L,mark])
  have r:F y:=Gen.has _ (by simp [L,mark])
  have b:T z:=g _ (by simp [mark])
  have d:Below T F:=Gen.sub _ _
  have h:=slope_relay q f g
  have nz:x≠z:=by
    intro c
    cases h.2 with
    | cons n _=>
      have h:=Gen.base T (keys B)
      exact n ((FiniteOver.self _).dep h h (Gen.sub _ _ (c ▸ b)))
  apply Gen.into t _ (by simp;exact ⟨p,r⟩)
  apply Gen.into t d
  intro i m
  obtain ⟨⟨a,b⟩,v,u⟩:=List.mem_flatMap.mp m
  have l:F (a*x+b):=Gen.has _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,v,rfl⟩))
  have r₀:T (a*z+b):=g _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,v,rfl⟩))
  have z₀:T z:=g _ (by simp [mark])
  have c:=Ridge.Base.solve (z:=a) (w:=b) t p (d z₀) nz l (d r₀) (by grind) (by grind)
  simp at u;grind only


def pinboard (l:List K) (e:Target K):List K:=l++[e.x,e.y]

structure Peg (S T:K→Prop) (n:Nat) (F:ChartCoef K)
    (l:List K) (p q:Target K) (a:K):Prop where
  known:Known T q
  tape:∃B:List (K×K), l=aug B p.x ∧
    (∀i∈mark B q.x q.y,T i) ∧ Free S (mark B q.x q.y) ∧
    Shot n (bind n F (keys B).reverse) p q a

theorem Peg.normal (ch:Unramified K) (s:Base S) (t:Base T) (g:Below S T)
    (f:entries S n (4+2*l.length) F) (u:Free T (pinboard l P₀)) (p:Peg S T n F l P₀ Q₀ a):
    Gen T (pinboard l P₀) a ∧ ¬T a ∧ Dep (Gen T (pinboard l P₀)) (P₀.v-a*P₀.u):=by
  obtain ⟨m,B,rfl,j,v,w⟩:=p
  have u₀:Free T (mark B P₀.x P₀.y):=u
  obtain ⟨p₀,q₀,r₀⟩:=anchor_relay s t g u₀ j v
  have z:=Gen.base T (keys B)
  have k:Below T (Gen T (keys B)):=Gen.sub _ _
  have i:Below (Gen S (keys B)) (Gen T (keys B)):=Gen.into z (g.trans k)
    (fun _ v=>Gen.has _ v)
  have d:Known (Gen T (keys B)) Q₀:=⟨k m.1,k m.2.1,k m.2.2.1,k m.2.2.2⟩
  obtain ⟨b,h,r⟩:=w.normal ch (Gen.base _ _) z i
    (entries.seal ch s p₀ (by simpa [aug] using f)) r₀ q₀ d
  have y:=viewed t u₀ j
  exact ⟨y b,fun u=>h (k u),r.lift y⟩

def Leash (S T:K→Prop) (n:Nat) (F:ChartCoef K) (l:List K) (p:Target K):Prop:=
  ∃q h:Target K,q.x≠h.x ∧ ∃a b:K,Peg S T n F l p q a ∧ Peg S T n F l p h b

theorem Leash.control (ch:Unramified K) (s:Base S) (t:Base T) (g:Below S T)
    (f:entries S n (4+2*l.length) F) (u:Free T (pinboard l P₀)) (w:Leash S T n F l P₀):
    Arena T (pinboard l P₀) P₀.u ∧ Arena T (pinboard l P₀) P₀.v:=by
  obtain ⟨q,h,ne,a,b,p,r⟩:=w
  obtain ⟨z,v,m⟩:=p.normal ch s t g f u
  obtain ⟨z',_,m'⟩:=r.normal ch s t g f u
  have nz:a≠b:=by
    intro eq
    subst b
    obtain ⟨_,_,_,_,p₀⟩:=p.tape
    obtain ⟨_,_,_,_,r₀⟩:=r.tape
    obtain ⟨b,_,_,i₁,j₁,_⟩:=p₀.sight
    obtain ⟨b',_,_,i₂,j₂,_⟩:=r₀.sight
    exact v (Ridge.Base.solve (z:=a) (w:=b) t p.known.1 r.known.1 ne
      p.known.2.1 r.known.2.1 (by grind only) (by grind only)).1
  have B:=Arena.base T (pinboard l P₀)
  have G:=Gen.base T (pinboard l P₀)
  exact Ridge.Base.solve B (B.sub B.zero (Know.sub _ z)) (B.sub B.zero (Know.sub _ z'))
    (by grind only) (Know.of_dep ch G m) (Know.of_dep ch G m') (by grind only) (by grind only)

end Atrium
end
end Aperture101.Motion
