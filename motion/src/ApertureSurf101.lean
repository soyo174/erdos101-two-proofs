import AperturePine101
/- Reading the two anchor rows and the target line in the real residue. -/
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

def First (i:Role):Prop:=i=.A ∨ i=.B ∨ i=.C
def Before (i j:Role):Prop:=(i=.A ∧ j=.B) ∨ (i=.A ∧ j=.C) ∨ (i=.B ∧ j=.C)

theorem Before.gap (g:Before i₀ j₀) (r:Gap Net.dots t X) {e f:Quad V}
    (m:e∈t) (n:f∈t):X (name i₀ e)+1≤X (name j₀ f):=by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (r _ m _ n).1
  · have a:X e.a+1≤X e.b:=(r _ m _ m).1
    have b:X e.b+1≤X f.c:=(r _ m _ n).2.1
    change X e.a+1≤X f.c
    grind
  exact (r _ m _ n).2.1

namespace Clear

theorem different (h:Clear A R J H ε) (cp:Supremum K) (a:Seen free A.t e)
    (b:Seen free A.t f) (g:Before i₀ j₀):(A.hit i₀ e).x≠(A.hit j₀ f).x:=by
  have u:=(h.label cp (h.visits a i₀)).1
  have v:=(h.label cp (h.visits b j₀)).1
  have p:=compare_limit (follows_add u (Follows.fixed free 1)) v
    (free.more (free.both a b) (fun n d=>g.gap (h.raw n).gp d.1 d.2))
  unfold Album.hit
  grind

theorem glimpse (h:Clear A R J H ε) (cp:Supremum K) (a:Seen free A.t e)
    (b:Base S) (u:Untied S (A.base5 e)):
    Glimpse S (A.hit .A e) (A.hit .B e) (A.hit .C e) (A.az e) (A.bz e) (A.cz e) (A.dz e):=by
  have p:=h.ray cp a
  exact ⟨Untied.free b u,(p .A).1,(p .B).1,(p .C).1,(p .A).2,(p .B).2,(p .C).2⟩

theorem prior (h:Clear A R J H ε) (cp:Supremum K) (a:Seen free A.t e)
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

theorem fire (h:Clear A R J H ε) (cp:Supremum K) (i:Role) (j:First j₀)
    (f:Seen free A.t e) (b:Base S) (u:Untied S (A.base5 e))
    (g:script n F (A.base4 e)=0) (w:∀x∈atoms (A.hit j₀ e),T x):
    Anchor S T n F (A.hit i e) (A.hit j₀ e):=by
  obtain ⟨p,q⟩:=h.ray cp f i
  obtain ⟨v,y⟩:=h.ray cp f j₀
  exact ⟨⟨w _ (by simp [atoms]),w _ (by simp [atoms]),w _ (by simp [atoms]),w _ (by simp [atoms])⟩,
    h.prior cp f b u j,_,⟨_,_,_,p,v,q,y,g⟩⟩

theorem twins (h:Clear A R J H ε) (cp:Supremum K) (b:Base S)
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

theorem escape (h:Clear A R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (ep:0<ε) (g:Thick A E) (v:∃i∈ilist n 4,F i≠0)
    (alarm:∀e,Seen free E e→script n F (A.base4 e)=0):False:=by
  obtain ⟨S,b₀,c₀⟩:=inventory r.cp free (fun _=>(ilist n 4).map F)
  have cost:Active S n F:=⟨fun i j=>c₀ 0 _ (List.mem_map.mpr ⟨i,j,rfl⟩),v⟩
  obtain ⟨L,sub,d,yes⟩:=g.cut (h.loose r rp jp b₀)
  have price:∀e,Seen free L e→Seen free A.t e ∧ Untied S (A.base5 e) ∧ script n F (A.base4 e)=0:=
    fun e w=>⟨Seen.down d.1 w,Classical.byContradiction (yes e w),alarm e (Seen.down sub w)⟩
  have dist:∀z∈sixRoutes,z.1≠z.2:=by simp [sixRoutes]
  obtain ⟨l,L₁,_,d₁,u⟩:=d.paths h sixRoutes dist
  obtain ⟨T,b,t,all⟩:=b₀.extend r.cp free l
  obtain ⟨L₂,sub₂,d₂,p⟩:=d₁.cut ((h.loose r rp jp b).join (h.untouchable r rp jp ep b))
  obtain ⟨e,m⟩:=d₂.choose_edge h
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

end Clear
end Ridge
end
end Aperture101.Motion
