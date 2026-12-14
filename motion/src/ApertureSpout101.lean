import ApertureHatchery101
/- Two independent algebraic velocity sheets transfer exactly through the common coefficient book. -/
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

variable {C:Nat→Sheet V K}
def mint_book (C:Nat→Sheet V K) (m:Nat):Nat→List (K×K):=fun n=>(C n).book m
def mint_board (C:Nat→Sheet V K):Nat→Board V K:=fun n=>(C n).see

def streak (A:Ultra) (C:Nat→Sheet V K) (E:Nat→Quad V) :=
  mk A (fun n=>(C n).c (E n))

def drip (A:Ultra) (C:Nat→Sheet V K) (E:Nat→Quad V) :=
  mk A (fun n=>(C n).d (E n))

theorem mint_air (A:Ultra)
    (g:∀n,Mint cp D k m n R (C n) (E n)) :
    Free (records A cp (mint_book C m))
      [intercept A (mint_board C) E,gradient A (mint_board C) E,freeze A (mint_board C) E k .A,freeze A (mint_board C) E k .B,freeze A (mint_board C) E k .C]:=by
  let a:List (Nat→K):=[fun n=>(C n).x (pick k .C (E n)),fun n=>(C n).x (pick k .B (E n)),
    fun n=>(C n).x (pick k .A (E n)),fun n=>((C n).w (E n)).1,fun n=>((C n).w (E n)).2]
  apply Untied.free (records_base A cp (mint_book C m))
  change Untied _ (a.map (mk A))
  intro d f h u i mem₀
  change ∀j∈ilist d 5,records A cp (mint_book C m) (f j) at h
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



def edge₁ (A:Ultra) (C:Nat→Sheet V K) (E:Nat→Quad V) (k:Nat) (i:Role):=
  mk A (fun n=>(C n).u (pick k i (E n)))

def edge₂ (A:Ultra) (C:Nat→Sheet V K) (E:Nat→Quad V) (k:Nat) (i:Role):=
  mk A (fun n=>(C n).v (pick k i (E n)))

theorem Mint.place {g:Sheet V K} (h:Mint cp D k m n R g e') (i:Role):
    g.y (pick k i e')=(g.w e').1*g.x (pick k i e')+(g.w e').2:=by
  apply h.raw.sh e' h.em
  unfold pick
  cases spinRole k i <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert]

theorem mint_part (A:Ultra) (g:∀n,Mint cp D k m n R (C n) (E n))
    {i:Role} (is:i≠.D)
    (fr:Free (records A cp (mint_book C m)) [freeze A (mint_board C) E k i,
      gradient A (mint_board C) E*freeze A (mint_board C) E k i+intercept A (mint_board C) E])
    {z:Nat→V→K} {f:Nat→Role→ChartCoef K}
    (cu:∀n,cuts3 m (f n) k (C n).t (C n).x (C n).y (z n))
    (base:∀l∈ilist m 3,records A cp (mint_book C m) (mk A (fun n=>f n i l))):
    Dep (Gen (records A cp (mint_book C m)) [freeze A (mint_board C) E k i,
      gradient A (mint_board C) E*freeze A (mint_board C) E k i+intercept A (mint_board C) E])
      (mk A (fun n=>z n (pick k i (E n)))):=by
  let p n:=pick k i (E n)
  let x n:=(C n).x (p n)
  let y n:=((C n).w (E n)).1*x n+((C n).w (E n)).2
  let w n:=z n (p n)
  let t:ChartCoef (Cloud A K):=fun j=>mk A (fun n=>f n i j)
  apply graph_dep (n:=m) (f:=t) ((characteristic K).cloud A)
    (records_base _ _ _) fr base
  · obtain ⟨l,a,u⟩:=A.some (ilist m 3) (fun n l=>f n i l≠0)
      (A.all (fun n=>(cu n).1 _ is))
    exact ⟨l,a,(diff_iff A _ (fun _=>0)).mpr u⟩
  have b:=script_natural (A:=A) m [w,x,y] (fun n=>f n i)
  change script m t (List.map (mk A) [w,x,y])=0
  rw [b]
  apply (agree_iff A _ (fun _=>0)).mpr
  apply A.all
  intro n
  have e:(C n).y (p n)=y n:=(g n).place i
  change script m (f n i) [w n,x n,y n]=0
  rw [←e]
  exact (cu n).2 _ (g n).em i is

theorem mint_travel (A:Ultra) (g:∀n,Mint cp D k m n R (C n) (E n))
    {i:Role} (is:i≠.D):
    traveling (records A cp (mint_book C m)) (gradient A (mint_board C) E)
      (intercept A (mint_board C) E) (freeze A (mint_board C) E k i) (edge₁ A C E k i) (edge₂ A C E k i):=by
  intro fr
  have known (l:ExpKey)(b:l∈ilist m 3):=
    records_hold cp (A:=A) (L:=mint_book C m) (a:=fun n=>(C n).f i l) (b:=fun n=>(C n).g i l)
      (m:=(pairs roster (ilist m 3)).length)
      (A.all (fun n=>⟨List.mem_map.mpr ⟨(i,l),pair_in (all_names i) b,rfl⟩,by
        simp [mint_book,Sheet.book]⟩))
  exact ⟨mint_part A g is fr (fun n=>(g n).left) (fun l m=>(known l m).1),
    mint_part A g is fr (fun n=>(g n).right) (fun l m=>(known l m).2)⟩

theorem mint_flex (A:Ultra) (g:∀n,Mint cp D k m n R (C n) (E n))
    {i:Role} (is:i≠.D):
    edge₂ A C E k i-gradient A (mint_board C) E*edge₁ A C E k i=
    streak A C E*freeze A (mint_board C) E k i+drip A C E:=by
  let p n:=pick k i (E n)
  exact (agree_iff A (fun n=>(C n).v (p n)-((C n).w (E n)).1*(C n).u (p n))
    (fun n=>(C n).c (E n)*(C n).x (p n)+(C n).d (E n))).mpr
      (A.all (fun n=>(g n).star _ (g n).em i is))

end
end Aperture101.Motion
