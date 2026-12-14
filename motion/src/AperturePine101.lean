import ApertureValley101
/- Six independent anchor choices at a fixed cost in density. The anchors are frozen before the second generic thinning. -/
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

def Thick (A:Album V K) (E:Nat→List (Quad V)):Prop:=
  (∀n,(E n).Sublist (A.t n)) ∧ ∃D:Nat,0<D ∧ free.p (fun n=>A.pay n≤D*(E n).length)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Seen.down {A:Ultra} {t l:Nat→List V} (sub:∀n,(l n).Sublist (t n))
    {e:Nat→V} (u:Seen A l e):Seen A t e:=A.more u (fun n h=>(sub n).subset h)

namespace Thick

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cut {P:(Nat→Quad V)→Prop} (g:Thick A E) (u:Fog free A.t A.pay P):
    ∃L:Nat→List (Quad V),(∀n,(L n).Sublist (E n)) ∧ Thick A L ∧
     ∀e,Seen free L e→¬P e:=by
  obtain ⟨b,d,p,k⟩:=g
  obtain ⟨l,y,z,v⟩:=u.crop p b k
  exact ⟨l,y,⟨fun n=>(y n).trans (b n),2*d,by omega,z⟩,v⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem choose_edge (g:Thick A E) (h:Clear A R J H ε):∃e,Seen free E e:=by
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
theorem fork (g:Thick A E) (h:Clear A R J H ε) (d:i₀≠j₀):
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

def atoms (p:Target K):List K:=[p.x,p.y,p.u,p.v]
def Route (A:Album V K) (E:Nat→List (Quad V)) (e:Nat→Quad V) (l:List K) (i j:Role):Prop:=
  ∃f,Seen free E f ∧ A.hit i e=A.hit i f ∧ atoms (A.hit j f)⊆l

theorem Thick.paths (g:Thick A E) (h:Clear A R J H ε) (L:List (Role×Role))
    (dist:∀z∈L,z.1≠z.2):∃l:List K,∃E':Nat→List (Quad V),
    (∀n,(E' n).Sublist (E n)) ∧ Thick A E' ∧ ∀e,Seen free E' e→∀z∈L,Route A E e l z.1 z.2:=by
  induction L generalizing E with
  | nil=>exact ⟨[],E,fun _=>List.Sublist.refl _,g,by simp⟩
  | cons z L ih=>
    obtain ⟨E₀,p,q,g₀,pivot⟩:=g.fork h (dist z (.head _))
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

end Ridge
end
end Aperture101.Motion
