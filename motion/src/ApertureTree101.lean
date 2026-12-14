import ApertureRanch101
/- Exact cloud identities for the green chart and all bounded coefficients. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

variable {C:Nat→Green V K}

def stump (C:Nat→Green V K) (m:Nat):Nat→List (K×K):=fun n=>(C n).tape m
def crop (C:Nat→Green V K):Nat→Board V K:=fun n=>(C n).hollow

def sky (A:Ultra) (C:Nat→Green V K) (E:Nat→Quad V) :=
  mk A (fun n=>(C n).c (E n))

def soil (A:Ultra) (C:Nat→Green V K) (E:Nat→Quad V) :=
  mk A (fun n=>(C n).d (E n))

theorem green_air (A:Ultra)
    (g:∀n,Fresh cp D k m n R (C n) (E n)) :
    Free (records A cp (stump C m))
      [intercept A (crop C) E,gradient A (crop C) E,freeze A (crop C) E k .A,freeze A (crop C) E k .B,freeze A (crop C) E k .C]:=by
  let a:List (Nat→K):=[fun n=>(C n).x (pick k .C (E n)),fun n=>(C n).x (pick k .B (E n)),
    fun n=>(C n).x (pick k .A (E n)),fun n=>((C n).w (E n)).1,fun n=>((C n).w (E n)).2]
  apply Untied.free (records_base A cp (stump C m))
  change Untied _ (a.map (mk A))
  intro d f h u i mem₀
  change ∀j∈ilist d 5,records A cp (stump C m) (f j) at h
  change i∈ilist d 5 at mem₀
  let b (n:Nat) (j:ExpKey):=rep A (f j) n
  have p:=storage_cofinal (G:=(ilist d 5).map f)
    (fun v w=>let ⟨j,t,e⟩:=List.mem_map.mp w;e ▸ h j t)
  have v:=script_natural (A:=A) d a b
  rw [show (fun i=>mk A (fun n=>b n i))=f from funext (fun i=>rep_eq A (f i)),u] at v
  apply Classical.byContradiction
  intro z
  obtain ⟨j,⟨F,q,c⟩,w,n,o⟩:=Ultra.exists_at (A.both p (A.both
    ((agree_iff A (fun j=>script d (b j) (a.map (fun x=>x j))) (fun _=>0)).mp v.symm)
    (A.both ((diff_iff A (rep A (f i)) (fun _=>0)).mp (by rw [rep_eq];exact z))
     (A.tails (P:=fun j=>d≤j) ⟨d,fun _ h=>h⟩))))
  rw [List.map_map] at c
  exact (g j).clear d o F q ⟨b j,c.symm,⟨i,mem₀,n⟩,w⟩


theorem recorded_root {L:Nat→List (K×K)} {a:Cloud A K}
    (h:Dep (records A cp L) a) :
    A.p (fun n=>rep A a n∈coffer cp n (L n)):=by
  rcases A.side (fun n=>rep A a n∈coffer cp n (L n)) with u|u
  · exact u
  have j:=no_equation (L:=L) (cp:=cp) (g:=rep A a) u
  rw [rep_eq] at j
  exact (j h).elim

theorem fresh_no_plane (g:∀n,Fresh cp D k m n R (C n) (E n))
    {u v a:Cloud A K} (i:Dep (records A cp (stump C m)) u)
    (j:Dep (records A cp (stump C m)) v) (h:Dep (records A cp (stump C m)) a)
    (q:sky A C E=u+v*gradient A (crop C) E)
    (p:soil A C E=v*intercept A (crop C) E+a):False:=by
  have h₁:mk A (fun n=>(C n).c (E n))=mk A (fun n=>rep A u n+rep A v n*((C n).w (E n)).1):=by
    change sky A C E=mk A (rep A u)+mk A (rep A v)*gradient A (crop C) E
    rw [rep_eq,rep_eq];exact q
  have h₂:mk A (fun n=>(C n).d (E n))=mk A (fun n=>rep A v n*((C n).w (E n)).2+rep A a n):=by
    change soil A C E=mk A (rep A v)*intercept A (crop C) E+mk A (rep A a)
    rw [rep_eq,rep_eq];exact p
  obtain ⟨n,c,d,f,l,r⟩:=Ultra.exists_at (A.both (recorded_root i) (A.both (recorded_root j)
    (A.both (recorded_root h) (A.both ((agree_iff A _ _).mp h₁) ((agree_iff A _ _).mp h₂)))))
  exact (g n).fend _ c _ d _ f ⟨l,r⟩

theorem fresh_to_leaf (A:Ultra) (g:∀n,Fresh cp D k m n R (C n) (E n))
    {i:Role} (is:i≠.D)
    (fr:Free (records A cp (stump C m)) [freeze A (crop C) E k i,
      gradient A (crop C) E*freeze A (crop C) E k i+intercept A (crop C) E]):
    leaf (records A cp (stump C m)) (gradient A (crop C) E) (intercept A (crop C) E)
      (sky A C E) (soil A C E) (freeze A (crop C) E k i):=by
  let p n:=pick k i (E n)
  let x n:=(C n).x (p n)
  let y n:=((C n).w (E n)).1*x n+((C n).w (E n)).2
  let z n:=(C n).c (E n)*x n+(C n).d (E n)
  let f:ChartCoef (Cloud A K):=fun j=>mk A (fun n=>(C n).f i j)
  apply graph_dep (n:=m) (f:=f) ((characteristic K).cloud A) (records_base _ _ _) fr
  · intro l b
    exact (records_hold cp (L:=stump C m) (a:=fun n=>(C n).f i l) (b:=fun _=>0)
      (m:=(pairs roster (ilist m 3)).length)
      (A.all (fun n=>⟨List.mem_map.mpr ⟨(i,l),pair_in (all_names i) b,rfl⟩,by
        simp [stump,Green.tape]⟩))).1
  · obtain ⟨l,a,u⟩:=A.some (ilist m 3) (fun n l=>(C n).f i l≠0)
      (A.all (fun n=>(g n).cross.1 _ is))
    exact ⟨l,a,(diff_iff A _ (fun _=>0)).mpr u⟩
  have b:=script_natural (A:=A) m [z,x,y] (fun n=>(C n).f i)
  change script m f (List.map (mk A) [z,x,y])=0
  rw [b]
  apply (agree_iff A _ (fun _=>0)).mpr
  apply A.all
  intro n
  have e:(C n).y (p n)=y n:=by
    apply (g n).raw.sh _ (g n).em
    unfold p pick
    cases spinRole k i <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert]
  have a:(C n).z (p n)=z n:=(g n).onstar _ (g n).em i
  change script m ((C n).f i) [z n,x n,y n]=0
  rw [←e,←a]
  exact (g n).cross.2 _ (g n).em i is

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tripleLeaves (o:Unramified K) (b₀:Base S)
    (p:Free S [b,a,x,y,z])
    (g:Free S [x,a*x+b]→leaf S a b c d x)
    (h:Free S [y,a*y+b]→leaf S a b c d y)
    (k:Free S [z,a*z+b]→leaf S a b c d z):
    ∃u v w:K,Dep S u ∧ Dep S v ∧ Dep S w ∧ c=u+v*a ∧ d=v*b+w:=by
  have i:x-y≠0:=by
    intro e
    have v:x=y:=by grind
    have r:=rank_shortens b₀ p (r:=[b,a,y,z]) (fun u m=>Gen.has _ (by simp [v] at m ⊢;grind))
    simp at r
  have j:y-z≠0:=by
    intro e
    have v:y=z:=by grind
    have r:=rank_shortens b₀ p (r:=[b,a,x,z]) (fun u m=>Gen.has _ (by simp [v] at m ⊢;grind))
    simp at r
  have v:=rank_transport (r:=[x,y,z,a,b]) b₀ p (by simp)
    (fun u m=>Gen.has _ (by simp at m ⊢;grind))
  have w:=rank_transport (r:=[y,z,x,a,b]) b₀ p (by simp)
    (fun u m=>Gen.has _ (by simp at m ⊢;grind))
  have u:=rank_transport (r:=[z,y,x,a,b]) b₀ p (by simp)
    (fun u m=>Gen.has _ (by simp at m ⊢;grind))
  exact leaf_plane o b₀ v i j (g (points_free b₀ v i).1) (h (points_free b₀ w j).1)
    (k (points_free b₀ u (by grind)).1)

theorem fresh_false (A:Ultra) (g:∀n,Fresh cp D k m n R (C n) (E n)):False:=by
  obtain ⟨u,v,w,p,q,h,y,z⟩:=tripleLeaves ((characteristic K).cloud A)
    (records_base A cp (stump C m)) (green_air A g)
    (fresh_to_leaf A g (i:=.A) (by intro e;cases e))
    (fresh_to_leaf A g (i:=.B) (by intro e;cases e))
    (fresh_to_leaf A g (i:=.C) (by intro e;cases e))
  exact fresh_no_plane g p q h y z

theorem planes (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (D k m:Nat) :
    ∃N Q:Nat,0<N ∧ 0<Q ∧
    ∀{s:List V} {t:List (Quad V)} {x y z:V→K} {w:Quad V→K×K}
      {c d:Quad V→K} {f:Role→ChartCoef K}, Raw s t x y w R → N≤s.length →
      s.length^2 ≤ D*t.length → canopy t k x z c d → cuts3 m f k t x y z →
      ∃u v a:K,t.length≤Q*count t (leans w c d u v a):=by
  apply Classical.byContradiction
  intro p
  have h:Abound V R D k m:=by
    intro N Q
    apply Classical.byContradiction
    intro e
    apply p
    refine ⟨N+1,Q+1,by omega,by omega,?_⟩
    intro s t x y z w c d f raw len cost star cut
    apply Classical.byContradiction
    intro no
    exact e ⟨⟨s,t,x,y,z,w,c,d,f⟩,⟨raw,cost,cut,star⟩,Nat.le_of_succ_le len,fun u v a=>
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ Q))
        (Nat.lt_of_not_ge (fun y=>no ⟨u,v,a,y⟩))⟩
  let b:=plant law cg bar cp h
  exact fresh_false (C:=fun n=>choose (b n)) (E:=fun n=>choose (choose_spec (b n)))
    Germ.free (fun n=>choose_spec (choose_spec (b n)))

end
end Aperture101.Motion
