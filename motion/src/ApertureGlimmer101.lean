import ApertureVapor101
/- Approximate compatibility: six pivot labels and the limiting escape, before applying uniform transfer. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)
namespace Thick

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mist_edge (g:Thick A E) (h:Mist A R J H ε):∃e,Seen free E e:=by
  obtain ⟨_,d,_,a⟩:=g
  obtain ⟨v,_⟩:=(A.s 0).exists_mem_of_ne_nil (List.ne_nil_of_length_pos (h.big 0))
  have u (n:Nat):∃e:Quad V,A.pay n≤d*(E n).length→e∈E n:=by
    by_cases p:A.pay n≤d*(E n).length
    · have b:0<A.pay n:=Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (h.big n))
      have l:0<(E n).length:=by
        by_cases m:(E n).length=0
        · rw [m,Nat.mul_zero] at p;omega
        omega
      obtain ⟨e,q⟩:=(E n).exists_mem_of_ne_nil (List.ne_nil_of_length_pos l)
      exact ⟨_,fun _=>q⟩
    exact ⟨⟨v,v,v,v⟩,fun b=>False.elim (p b)⟩
  obtain ⟨e,z⟩:=Classical.axiomOfChoice u
  exact ⟨e,free.more a z⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mist_fork (g:Thick A E) (h:Mist A R J H ε) (d:i₀≠j₀):
    ∃(L:Nat→List (Quad V)) (p:Nat→V),(∀n,(L n).Sublist (E n)) ∧ Thick A L ∧
    ∀n,∀e∈L n,∃f∈E n,name i₀ e=name i₀ f ∧ p n=name j₀ f:=by
  obtain ⟨b,D,dp,a⟩:=g
  let w:=fun n v (e:Quad V)=>∃f∈E n,name i₀ e=name i₀ f ∧ v=name j₀ f
  have u (n:Nat):∃v:V,A.pay n≤D*(E n).length→
      A.pay n≤2*D*D*(Net.part (E n) (w n v)).length:=by
    have nn:0<(A.s n).length:=Nat.lt_of_le_of_lt (Nat.zero_le _) (h.big n)
    by_cases ok:A.pay n≤D*(E n).length
    · have r:=(h.raw n).gr
      unfold Album.pay at ok ⊢
      rw [Nat.pow_two] at ok
      have j:=(chart_links r (Ne.symm d)).thin (b n).subset
      obtain ⟨v,_,m⟩:=j.dense r.nv (r.nd.sublist (b n)) nn ok (w n)
        (fun e _ f u b=>.inl ⟨f,u,b,rfl⟩)
      exact ⟨v,fun _=>by simpa only [Nat.pow_two] using m⟩
    obtain ⟨v,_⟩:=(A.s n).exists_mem_of_ne_nil (List.ne_nil_of_length_pos nn)
    exact ⟨v,fun l=>False.elim (ok l)⟩
  obtain ⟨p,q⟩:=Classical.axiomOfChoice u
  refine ⟨fun n=>Net.part (E n) (w n (p n)),p,fun _=>List.filter_sublist,⟨fun n=>
    List.filter_sublist.trans (b n),2*D*D,Nat.mul_pos (by omega) dp,free.more a q⟩,?_⟩
  exact fun _ _ u=>(Net.mem.mp u).2

end Thick

theorem Thick.mist_paths (g:Thick A E) (h:Mist A R J H ε) (L:List (Role×Role))
    (dist:∀z∈L,z.1≠z.2):∃l:List K,∃E':Nat→List (Quad V),
    (∀n,(E' n).Sublist (E n)) ∧ Thick A E' ∧ ∀e,Seen free E' e→∀z∈L,Route A E e l z.1 z.2:=by
  induction L generalizing E with
  | nil=>exact ⟨[],E,fun _=>List.Sublist.refl _,g,by simp⟩
  | cons z L ih=>
    obtain ⟨E₀,p,q,g₀,pivot⟩:=g.mist_fork h (dist z (.head _))
    obtain ⟨l,E',u,b,j⟩:=ih g₀ (fun r m=>dist r (.tail z m))
    refine ⟨atoms (A.pt p)++l,E',fun n=>(u n).trans (q n),b,?_⟩
    intro e y r m
    rcases List.mem_cons.mp m with rfl|a
    · have a (n:Nat):∃f:Quad V,e n∈E₀ n→f∈E n ∧ name r.1 (e n)=name r.1 f ∧ p n=name r.2 f:=by
        by_cases w:e n∈E₀ n
        · obtain ⟨f,t⟩:=pivot n _ w
          exact ⟨f,fun _=>t⟩
        exact ⟨e n,fun z=>False.elim (w z)⟩
      obtain ⟨f,j⟩:=Classical.axiomOfChoice a
      have e₀:=Seen.down u y
      refine ⟨f,free.more e₀ (fun n a=>(j n a).1),
        A.pt_eq (p:=atSlot _ _) (q:=atSlot _ _) (free.more e₀ (fun n a=>(j n a).2.1)),?_⟩
      have v:A.pt p=A.hit r.2 f:=A.pt_eq (free.more e₀ (fun n a=>(j n a).2.2))
      rw [←v]
      exact List.subset_append_left _ _
    obtain ⟨f,seen,eq,sub⟩:=j e y r a
    exact ⟨f,Seen.down q seen,eq,fun _ m=>List.mem_append_right _ (sub m)⟩

namespace Mist

theorem loose (h:Mist A R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J) (g:Library S):
    Fog free A.t A.pay (fun e=>¬Untied S (A.base5 e)):=by
  apply Fog.loose g (k:=5) (fun _=>rfl)
  intro n F u q p
  obtain ⟨N,_,δ,dp,hb⟩:=five r.law r.cg r.bar r.cp (by grind : 0≤R) jp p 0 u
  refine ⟨fun m e=>Box δ (script n F (row5 0 (A.x m) (A.w m) e)),
    free.tails ⟨N,?_⟩,?_⟩
  · intro m v
    exact Nat.le_of_lt (hb (Nat.le_trans v (Nat.le_of_lt (h.big m)))
      (h.raw m) (h.strong m) (h.height m))
  intro e j b
  have c:=(h.ray5 r.cp j).scripted (G:=fun _=>F) (F:=F) (n:=n)
    (fun _ _=>Follows.fixed free _)
  rw [b] at c
  apply free.more (c δ dp)
  intro m a
  simpa only [show ∀z:K,z-0=z by intros;grind] using a

theorem different (h:Mist A R J H ε) (cp:Supremum K) (a:Seen free A.t e)
    (b:Seen free A.t f) (g:Before i₀ j₀):(A.hit i₀ e).x≠(A.hit j₀ f).x:=by
  have u:=(h.label cp (h.visits a i₀)).1
  have v:=(h.label cp (h.visits b j₀)).1
  have p:=compare_limit (follows_add u (Follows.fixed free 1)) v
    (free.more (free.both a b) (fun n d=>g.gap (h.raw n).gp d.1 d.2))
  unfold Album.hit
  grind

theorem glimpse (h:Mist A R J H ε) (cp:Supremum K) (a:Seen free A.t e)
    (b:Base S) (u:Untied S (A.base5 e)):
    Glimpse S (A.hit .A e) (A.hit .B e) (A.hit .C e) (A.az e) (A.bz e) (A.cz e) (A.dz e):=by
  have p:=h.ray cp a
  exact ⟨Untied.free b u,(p .A).1,(p .B).1,(p .C).1,(p .A).2,(p .B).2,(p .C).2⟩

theorem prior (h:Mist A R J H ε) (cp:Supremum K) (a:Seen free A.t e)
    (b:Base S) (u:Untied S (A.base5 e)) (i:First i₀):
    Free S [(A.hit i₀ e).x,(A.hit i₀ e).y]:=by
  obtain ⟨v,j,k,l,_⟩:=h.glimpse cp a b u
  let x:=(A.hit .A e).x
  let y:=(A.hit .B e).x
  let z:=(A.hit .C e).x
  rcases i with rfl|rfl|rfl
  · rw [j]
    exact (independent_angle b (rank_transport (r:=[x,y,z,A.az e,A.bz e]) b v (by simp)
      (fun u m=>Gen.has _ (by simp [x,y,z] at m ⊢;grind)))).1
  · rw [k]
    exact (independent_angle b (rank_transport (r:=[y,x,z,A.az e,A.bz e]) b v (by simp)
      (fun u m=>Gen.has _ (by simp [x,y,z] at m ⊢;grind)))).1
  rw [l]
  exact (independent_angle b (rank_transport (r:=[z,x,y,A.az e,A.bz e]) b v (by simp)
    (fun u m=>Gen.has _ (by simp [x,y,z] at m ⊢;grind)))).1

theorem fire (h:Mist A R J H ε) (cp:Supremum K) (i:Role) (j:First j₀)
    (f:Seen free A.t e) (b:Base S) (u:Untied S (A.base5 e))
    (g:script n F (A.base4 e)=0) (w:∀x∈atoms (A.hit j₀ e),T x):
    Anchor S T n F (A.hit i e) (A.hit j₀ e):=by
  obtain ⟨p,q⟩:=h.ray cp f i
  obtain ⟨v,y⟩:=h.ray cp f j₀
  exact ⟨⟨w _ (by simp [atoms]),w _ (by simp [atoms]),w _ (by simp [atoms]),w _ (by simp [atoms])⟩,
    h.prior cp f b u j,_,⟨_,_,_,p,v,q,y,g⟩⟩

theorem twins (h:Mist A R J H ε) (cp:Supremum K) (b:Base S)
    (over:∀x∈l,T x) (price:∀e,Seen free E e→Seen free A.t e ∧
      Untied S (A.base5 e) ∧ script n F (A.base4 e)=0)
    (d:Before i₀ j₀) (p:Route A E e l o i₀) (q:Route A E e l o j₀):
    Twin S T n F (A.hit o e):=by
  obtain ⟨f,v,w,t⟩:=p
  obtain ⟨g,m,r,z⟩:=q
  obtain ⟨a,u,y⟩:=price f v
  obtain ⟨a',u',y'⟩:=price g m
  have i:First i₀:=by unfold First;unfold Before at d;grind
  have j:First j₀:=by unfold First;unfold Before at d;grind
  exact ⟨_,_,h.different cp a a' d,by rw [w];exact h.fire cp o i a b u y (fun _ h=>over _ (t h)),
    by rw [r];exact h.fire cp o j a' b u' y' (fun _ h=>over _ (z h))⟩

def sixRoutes:List (Role×Role):=[(.A,.B),(.A,.C),(.B,.A),(.B,.C),(.C,.A),(.C,.B)]

theorem escape (h:Mist A R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (untouchable:∀{T:K→Prop},Library T→Fog free A.t A.pay
      (fun e=>∃M:Motor K,(∀x∈M.script8,T x) ∧ Pinned M (A.hit .A e)))
    (g:Thick A E) (v:∃i∈ilist n 4,F i≠0)
    (alarm:∀e,Seen free E e→script n F (A.base4 e)=0):False:=by
  obtain ⟨S,b₀,c₀⟩:=inventory r.cp free (fun _=>(ilist n 4).map F)
  have cost:Active S n F:=⟨fun i j=>c₀ 0 _ (List.mem_map.mpr ⟨i,j,rfl⟩),v⟩
  obtain ⟨L,sub,d,yes⟩:=g.cut (h.loose r rp jp b₀)
  have price:∀e,Seen free L e→Seen free A.t e ∧ Untied S (A.base5 e) ∧ script n F (A.base4 e)=0:=
    fun e w=>⟨Seen.down d.1 w,Classical.byContradiction (yes e w),alarm e (Seen.down sub w)⟩
  have dist:∀z∈sixRoutes,z.1≠z.2:=by simp [sixRoutes]
  obtain ⟨l,L₁,_,d₁,u⟩:=d.mist_paths h sixRoutes dist
  obtain ⟨T,b,t,all⟩:=b₀.extend r.cp free l
  obtain ⟨L₂,sub₂,d₂,p⟩:=d₁.cut ((h.loose r rp jp b).join (untouchable b))
  obtain ⟨e,m⟩:=d₂.mist_edge h
  have hit:=u e (Seen.down sub₂ m)
  have shot:=h.glimpse r.cp (Seen.down d₂.1 m) b.1
    (Classical.byContradiction (fun j=>p e m (.inl j)))
  have got (i j k:Role) (a:Before j k) (x:(i,j)∈sixRoutes) (y:(i,k)∈sixRoutes):=
    h.twins r.cp b₀.1 all price a (hit _ x) (hit _ y)
  obtain ⟨M,coef,z,_⟩:=force_field (characteristic K) b₀.1 b.1 t cost
    (got .A .B .C (by simp [Before]) (by simp [sixRoutes]) (by simp [sixRoutes]))
    (got .B .A .C (by simp [Before]) (by simp [sixRoutes]) (by simp [sixRoutes]))
    (got .C .A .B (by simp [Before]) (by simp [sixRoutes]) (by simp [sixRoutes])) shot
  exact p e m (.inr ⟨M,fun x l=>b.2.1 x (coef x l),z⟩)

end Mist

end Ridge
end
end Aperture101.Motion
