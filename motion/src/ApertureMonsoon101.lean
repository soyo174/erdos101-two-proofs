import ApertureDrizzle101
/- Choose six common chart anchors before adjoining their standard parts. -/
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

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

def Tour (P:Prism V K q₀) (A:Album V K) (E:Nat→List (Quad V)) (e:Nat→Quad V) (l:List K) (i j:Role):Prop:=
  ∃f,Seen free E f ∧ A.hit i e=A.hit i f ∧ P.ext (atSlot i e)=P.ext (atSlot i f) ∧
    (atoms (A.hit j f)++P.ext (atSlot j f))⊆l

theorem Thick.wide_paths (g:Thick A E) (h:Plate A P R J H ε) (L:List (Role×Role))
    (dist:∀z∈L,z.1≠z.2):∃l:List K,∃E':Nat→List (Quad V),
    (∀n,(E' n).Sublist (E n)) ∧ Thick A E' ∧ ∀e,Seen free E' e→∀z∈L,Tour P A E e l z.1 z.2:=by
  induction L generalizing E with
  | nil=>exact ⟨[],E,fun _=>List.Sublist.refl _,g,by simp⟩
  | cons z L ih=>
    obtain ⟨E₀,p,q,g₀,pivot⟩:=g.mist_fork h.cloud (dist z (.head _))
    obtain ⟨l,E',u,b,j⟩:=ih g₀ (fun r m=>dist r (.tail z m))
    refine ⟨(atoms (A.pt p)++P.ext p)++l,E',fun n=>(u n).trans (q n),b,?_⟩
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
        A.pt_eq (p:=atSlot _ _) (q:=atSlot _ _) (free.more e₀ (fun n a=>(j n a).2.1)),
        P.ext_eq (p:=atSlot _ _) (q:=atSlot _ _) (free.more e₀ (fun n a=>(j n a).2.1)),?_⟩
      have v:A.pt p=A.hit r.2 f:=A.pt_eq (free.more e₀ (fun n a=>(j n a).2.2))
      have w:P.ext p=P.ext (atSlot r.2 f):=P.ext_eq (free.more e₀ (fun n a=>(j n a).2.2))
      unfold Album.hit at v
      unfold Album.hit
      rw [←v,←w]
      exact List.subset_append_left _ _
    obtain ⟨f,seen,eq,zq,sub⟩:=j e y r a
    exact ⟨f,Seen.down q seen,eq,zq,fun _ m=>List.mem_append_right _ (sub m)⟩


namespace Plate

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem independent (u:Untied S (P.coat A e)) (s:Base S):
    Free S (Atrium.arm (P.rows e) (A.az e) (A.bz e) (A.hit .A e).x (A.hit .B e).x (A.hit .C e).x):=by
  apply Untied.free s
  simpa [Atrium.arm,Prism.coat,Album.base5] using u

theorem distinct (h:Plate A P R J H ε) (cp:Supremum K)
    (f:Seen free A.t e) (b:Base S) (u:Untied S (P.coat A e)) (j:First j₀):
    Free S (Atrium.mark (P.rows e) (A.hit j₀ e).x (A.hit j₀ e).y):=by
  rw [(h.cloud.ray cp f j₀).1]
  have v:=independent u b
  have a:Free S (Atrium.tip (P.rows e) (A.az e) (A.bz e) (A.hit j₀ e).x):=by
    rcases j with rfl|rfl|rfl
    · exact tip_free b v
    · exact tip_free b (Atrium.cycle b v)
    exact tip_free b (Atrium.cycle b (Atrium.cycle b v))
  apply rank_transport b a (by simp [Atrium.mark,Atrium.tip])
  exact fun _ v=>Gen.has _ (by simp [Atrium.mark,Atrium.tip] at v ⊢;grind only)

theorem peg (h:Plate A P R J H ε) (cp:Supremum K) (i:Role) (j:First j₀)
    (f:Seen free A.t e) (b:Base S) (u:Untied S (P.coat A e))
    (g:script n F (P.face4 A e)=0)
    (w:∀x∈atoms (A.hit j₀ e)++P.ext (atSlot j₀ e),T x):
    Peg S T n F (P.ext (atSlot i e)) (A.hit i e) (A.hit j₀ e) (A.az e):=by
  obtain ⟨p,q⟩:=h.cloud.ray cp f i
  obtain ⟨v,y⟩:=h.cloud.ray cp f j₀
  unfold Prism.face4 at g
  rw [script_fuse] at g
  refine ⟨⟨w _ (by simp [atoms]),w _ (by simp [atoms]),w _ (by simp [atoms]),w _ (by simp [atoms])⟩,
    P.rows e,h.tones_eq cp f i,?_,h.distinct cp f b u j,⟨_,_,_,p,v,q,y,g⟩⟩
  rw [h.tones_eq cp f j₀] at w
  intro x a
  exact w x (by simp [Atrium.mark,atoms] at a ⊢;grind only)

theorem pair (h:Plate A P R J H ε) (cp:Supremum K) (b:Base S)
    (over:∀x∈l,T x) (price:∀e,Seen free E e→Seen free A.t e ∧
      Untied S (P.coat A e) ∧ script n F (P.face4 A e)=0)
    (d:Before i₀ j₀) (p:Tour P A E e l o i₀) (q:Tour P A E e l o j₀):
    Leash S T n F (P.ext (atSlot o e)) (A.hit o e):=by
  obtain ⟨f,v,w,ew,t⟩:=p
  obtain ⟨g,m,r,er,z⟩:=q
  obtain ⟨a,u,y⟩:=price f v
  obtain ⟨a',u',y'⟩:=price g m
  have i:First i₀:=by unfold First;unfold Before at d;grind
  have j:First j₀:=by unfold First;unfold Before at d;grind
  exact ⟨_,_,h.cloud.different cp a a' d,_,_,
    by rw [w,ew];exact h.peg cp o i a b u y (fun _ h=>over _ (t h)),
    by rw [r,er];exact h.peg cp o j a' b u' y' (fun _ h=>over _ (z h))⟩


theorem escape (h:Plate A P R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J) (ep:0<ε)
    (g:Thick A E) (v:∃i∈ilist n (4+2*q₀),F i≠0)
    (alarm:∀e,Seen free E e→script n F (P.face4 A e)=0):False:=by
  obtain ⟨S,b₀,c₀⟩:=inventory r.cp free (fun _=>(ilist n (4+2*q₀)).map F)
  have cost:entries S n (4+2*q₀) F:=⟨fun i j=>c₀ 0 _ (List.mem_map.mpr ⟨i,j,rfl⟩),v⟩
  obtain ⟨L,sub,d,yes⟩:=g.cut (h.loose r rp jp b₀)
  have price:∀e,Seen free L e→Seen free A.t e ∧ Untied S (P.coat A e) ∧ script n F (P.face4 A e)=0:=
    fun e w=>⟨Seen.down d.1 w,Classical.byContradiction (yes e w),alarm e (Seen.down sub w)⟩
  have dist:∀z∈Mist.sixRoutes,z.1≠z.2:=by simp [Mist.sixRoutes]
  obtain ⟨l,L₁,_,d₁,u⟩:=d.wide_paths h Mist.sixRoutes dist
  obtain ⟨T,b,t,all⟩:=b₀.extend r.cp free l
  obtain ⟨L₂,sub₂,d₂,p⟩:=d₁.cut ((h.loose r rp jp b).join (h.all_motors r rp jp ep b))
  obtain ⟨e,m⟩:=d₂.mist_edge h.cloud
  have mm:=Seen.down d₂.1 m
  have hit:=u e (Seen.down sub₂ m)
  have good:Free T (Atrium.arm (P.rows e) (A.az e) (A.bz e) (A.hit .A e).x (A.hit .B e).x (A.hit .C e).x):=
    independent (Classical.byContradiction (fun j=>p e m (.inl j))) b.1
  have got (i j k:Role) (a:Before j k) (x:(i,j)∈Mist.sixRoutes) (y:(i,k)∈Mist.sixRoutes):
      Leash S T n F (aug (P.rows e) (A.hit i e).x) (A.hit i e):=by
    rw [←h.tones_eq r.cp mm i]
    exact h.pair r.cp b₀.1 all price a (hit _ x) (hit _ y)
  have eq:entries S n (4+2*(P.rows e).length) F:=by rw [P.rows_len];exact cost
  obtain ⟨M,J₁,c,g,l,p₀,_⟩:=landed (characteristic K) b₀.1 b.1 t eq good
    (h.cloud.ray r.cp mm .A) (h.cloud.ray r.cp mm .B) (h.cloud.ray r.cp mm .C)
    (got .A .B .C (by simp [Before]) (by simp [Mist.sixRoutes]) (by simp [Mist.sixRoutes]))
    (got .B .A .C (by simp [Before]) (by simp [Mist.sixRoutes]) (by simp [Mist.sixRoutes]))
    (got .C .A .B (by simp [Before]) (by simp [Mist.sixRoutes]) (by simp [Mist.sixRoutes]))
  rw [←h.tones_eq r.cp mm .A] at p₀
  have ξ:Below (Array101.Swift.Know T) T:=
    fun x h=>b.2.1 _ (h.dep (characteristic K) b.1)
  refine p e m (.inr ⟨M,?_,J₁,?_,l.trans (P.rows_len e),p₀⟩)
  · intro x u
    apply ξ
    simp only [Motor.script8,List.mem_cons,List.not_mem_nil] at u
    unfold Stamps at c
    grind only
  intro z hz
  have u:=g z hz
  exact ⟨ξ u.1,ξ u.2.1,ξ u.2.2⟩

end Plate
end Ridge
end
end Aperture101.Motion
