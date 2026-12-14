import FoilFlux101
import SailTower101
namespace Array101.Foil
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

variable {o z h:E→K} {u v:V→K}

def motion (t:List E) (a b c:E→V) (o:E→K) (u v:V→K) (z:E→K) :=
  ∀e∈t,v (a e)=z e+o e*u (a e) ∧ v (b e)=z e+o e*u (b e) ∧ v (c e)=z e+o e*u (c e)

def defect (a b c:E→V) (x u:V→K) (e:E):=
  (x (a e)-x (c e))*(u (b e)-u (c e))-(x (b e)-x (c e))*(u (a e)-u (c e))

def fixed (t:List E) (a b c:E→V) (o:E→K) (x:V→K) (e:E) :=
  ∀u v z,motion t a b c o u v z → defect a b c x u e=0

theorem motion.sweep (g:motion t a b c o x y z) (q:motion t a b c o u v h)
    (pa:∀e∈t,x (a e)≠x (b e)) (pb:∀e∈t,x (a e)≠x (c e))
    (pc:∀e∈t,x (b e)≠x (c e)) :
    Course t a b c (sky x u) (sky y v) o (fun i=>(z i,h i)):=by
  exact ⟨fun _ i=>⟨(g _ i).1,(q _ i).1⟩,
    fun _ i=>⟨(g _ i).2.1,(q _ i).2.1⟩,fun _ i=>⟨(g _ i).2.2,(q _ i).2.2⟩,
    pa,pb,pc⟩

theorem motion.mix {h:E→K} (q:motion t a b c o x y z) (f:motion t a b c o u v h)
    (b₀:K):motion t a b c o (fun i=>x i+b₀*u i) (fun i=>y i+b₀*v i) (fun e=>z e+b₀*h e):=by
  intro e he
  have:=q _ he
  have:=f _ he
  grind
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem large (A B:K) (p:A≠0 ∨ B≠0) : ∃M:K,∀r:K,M<r→A+r*B≠0:=by
  by_cases z:B=0
  · exact ⟨0,fun _ _=>by grind⟩
  refine ⟨(0-A)*B⁻¹,?_⟩
  intro r h u
  have:=Field.mul_inv_cancel z
  have e:r=(0-A)*B⁻¹:=by
    rw [show 0-A=r*B by grind]
    grind
  grind

theorem preserve (l:List E) (f g:E→K): ∃M:K,∀r:K,M<r→∀e∈l,
    f e+r*g e=0 → f e=0 ∧ g e=0:=by
  induction l with
  | nil=>exact ⟨0,fun _ _ _ i=>by cases i⟩
  | cons e l ih=>
    obtain ⟨M,h⟩:=ih
    have e0:∃A:K,∀r:K,A<r→f e+r*g e=0→f e=0 ∧ g e=0:=by
      by_cases u:f e≠0 ∨ g e≠0
      · obtain ⟨A,z⟩:=large _ _ u
        exact ⟨A,fun r j q=>False.elim (z r j q)⟩
      exact ⟨0,fun _ _ _=>by grind⟩
    obtain ⟨A,u⟩:=e0
    refine ⟨if A<M then M else A,?_⟩
    intro r hr x hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact u _ (by grind)
    exact h _ (by grind) x q

theorem fan (l:List E) (t:List E) (a b c:E→V) (o:E→K) (x:V→K):
    ∃u v z,motion t a b c o u v z ∧ ∀e∈l,defect a b c x u e=0→fixed t a b c o x e:=by
  induction l with
  | nil=>
    refine ⟨fun _=>0,fun _=>0,fun _=>0,fun _ _=>by grind,fun _ h=>?_⟩
    cases h
  | cons e l ih=>
    obtain ⟨u,v,z,p,w⟩:=ih
    by_cases h:fixed t a b c o x e
    · exact ⟨_,_,_,p,fun g i k=> (List.mem_cons.mp i).elim (fun j=>j.symm ▸ h) (fun m=>w _ m k)⟩
    unfold fixed at h
    obtain ⟨U,r⟩:=Classical.not_forall.mp h
    obtain ⟨V,r⟩:=Classical.not_forall.mp r
    obtain ⟨Z,r⟩:=Classical.not_forall.mp r
    obtain ⟨q,ne⟩:=Classical.not_imp.mp r
    obtain ⟨M,u0⟩:=preserve (e::l) (defect a b c x u) (defect a b c x U)
    refine ⟨_,_,_,p.mix q (M+1),?_⟩
    intro j hj e0
    have d:defect a b c x u j+(M+1)*defect a b c x U j=0:=by unfold defect at *;grind
    obtain ⟨g,k⟩:=u0 (M+1) (by grind) j hj d
    rcases List.mem_cons.mp hj with rfl|r
    · exact False.elim (ne k)
    exact w _ r g

theorem rare (z:Ready s t a b c) (g:motion t a b c o x y h)
    (pa:∀e∈t,x (a e)≠x (b e)) (pb:∀e∈t,x (a e)≠x (c e))
    (pc:∀e∈t,x (b e)≠x (c e)) (np:0<s.length)
    (quiet:∀q:K×K,need (toll d)*(block t (fun e=>(o e,h e)) q).length<s.length^2) :
    d*Hol.count t (fun e=>¬fixed t a b c o x e)<s.length^2:=by
  obtain ⟨u,v,H,r,j⟩:=fan t t a b c o x
  let P:=Hol.select t (fun e=>¬fixed t a b c o x e)
  have m:P.Sublist t:=List.filter_sublist
  apply Nat.lt_of_not_ge
  intro size
  have nonflat (e:E) (he:e∈P):area (sky x u (a e)) (sky x u (b e)) (sky x u (c e))≠0:=by
    intro no
    obtain ⟨q,l⟩:=select_in he
    apply l
    apply j _ q
    unfold area sky cross dif at no
    unfold defect
    grind
  have a:=Course.flux (z.cut m) ((g.sweep r pa pb pc).cut m) np size nonflat
  obtain ⟨q,le⟩:=a.extend m (Nat.le_refl _)
  exact Nat.not_lt_of_ge le (quiet q)

end
end Array101.Foil
#print axioms Array101.Foil.rare