import AperturePebble101
import MeadowTask101
/- A fixed certificate for a minimum-cost tuple excludes every extra coordinate relation on a thick refinement. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Harbor
open Census Pendulum Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A B:Ultra} {J:Deck V} {R:K}
  {X Y Z:Table K} {i j o:Role}
  {P Q:Nat→Prop} {l₀:List (Nat→K)} {u₀:Nat→ChartCoef K}
  {d h D:Nat} {L:Role→List (Nat→V→K)}

abbrev Tracks (V K:Type):=Role→List (Nat→V→K)

def book (J:Deck V) (L:Tracks V K):Table K:=
  fun i=>(L i).map (fun f n=>f (J.board n) (J.slot i n))

def atBoard (L:Tracks V K) (n:Nat):Role→List (V→K):=fun i=>(L i).map (fun f=>f n)

def cards (J:Deck V) (P:Nat→Prop) (n:Nat):List (Quad V):=
  Array101.Hol.select (J.t n) (fun e=>P (J.code n e))

omit [Field K] in
theorem slot_read {e:Quad V} (m:e∈J.t n) (L:Tracks V K) (i:Role):
    (book J L i).map (fun f=>f (J.code n e))=Array101.Meadow.read (atBoard L n i) (name i e):=by
  simp only [book,List.map_map,Function.comp_def,Deck.board,Deck.slot,Deck.row,J.recover n e m,
    Array101.Meadow.read,atBoard]

theorem minimal (w:Best J X Y A) (s:∀B:Ultra,J.Thick B→B.p P→budget B J.board id X Y)
    (v:J.Thick B) (e:B.p P) (i:Role):Free (fiber B J.board) ((Y i).map (Germ.mk B)):=by
  exact Best.single (A:=B) ⟨⟨v,w.sub,s B v e⟩,w.best⟩ i

theorem undamaged (ch:Unramified K) (w:Best J X Y A)
    (s:∀B:Ultra,J.Thick B→B.p P→budget B J.board id X Y)
    (i:Role) (m:Nat) (f:Nat→ChartCoef K):
    J.Rare (fun n=>P n ∧ Valid m (f (J.board n)) ((Y i).map (fun g=>g n))):=by
  apply Classical.byContradiction; intro no
  obtain ⟨B,h,p⟩:=Deck.Thick.focus no
  have u:=minimal w s h (B.more p (fun _ t=>t.1)) i
  have t:=rank_transport (r:=((Y i).map (Germ.mk B)).reverse) (ground _ _) u (by simp)
    (fun a m=>Gen.has _ (by simp [m]))
  have z:=script_untied (ch.cloud B) (ground _ _) t
  obtain ⟨j,r,e⟩:=B.some (ilist m (Y i).length) (fun n j=>f (J.board n) j≠0)
    (B.more p (fun _ h=>by have a:=h.2.1;unfold Census.Active at a;rw [List.length_map] at a;exact a))
  let F:ChartCoef (Cloud B K):=fun j=>Germ.mk B (fun n=>f (J.board n) j)
  have y:script m F ((Y i).map (Germ.mk B))=0:=by
    rw [script_natural (A:=B) m _ (fun n=>f (J.board n))]
    exact (agree_iff B _ (fun _=>0)).mpr (B.more p (fun _ t=>t.2.2))
  have ne:F j≠0:=(diff_iff B _ (fun _=>0)).mpr e
  exact ne (z m F (fun j _=>⟨fun n=>f n j,rfl⟩) y j (by rw [List.length_map];exact r))


theorem uniform (ch:Unramified K) (w:Best J X (book J L) A)
    (s:∀B:Ultra,J.Thick B→B.p P→budget B J.board id X (book J L))
    (i:Role) (len:(L i).length=d) (q m:Nat):
    ∃N:Nat,∀n,N≤n→∀f:ChartCoef K,Census.Active m d f→
      q*count (cards J P n) (fun e=>script m f (Array101.Meadow.read (atBoard L n i) (name i e))=0)
        ≤(J.s n).length^2:=by
  let U (n:Nat) (f:ChartCoef K):Prop:=Census.Active m d f ∧
    (J.s n).length^2<q*count (cards J P n)
      (fun e=>script m f (Array101.Meadow.read (atBoard L n i) (name i e))=0)
  let f:Nat→ChartCoef K:=fun n=>if h:∃u,U n u then h.choose else fun _=>0
  obtain ⟨N,hN⟩:=undamaged ch w s i m f q
  refine ⟨N,?_⟩
  intro n v g hg
  apply Nat.le_of_not_gt;intro bad
  have b:U n (f n):=by
    have h:∃u,U n u:=⟨g,hg,bad⟩
    simp only [f,dif_pos h];exact h.choose_spec
  have a:count (cards J P n) (fun e=>script m (f n) (Array101.Meadow.read (atBoard L n i) (name i e))=0)
      ≤J.mass (fun u=>P u ∧ Valid m (f (J.board u)) ((book J L i).map (fun g=>g u))) n:=by
    unfold cards Array101.Hol.select count
    rw [List.filter_filter]
    let g (e:Quad V):Prop:=P (J.code n e) ∧ script m (f n) (Array101.Meadow.read (atBoard L n i) (name i e))=0
    have e:count (J.t n) g≤J.mass (fun u=>P u ∧ Valid m (f (J.board u)) ((book J L i).map (fun g=>g u))) n:=by
      apply count_mono
      intro e me z
      refine ⟨z.1,?_⟩
      rw [slot_read me,show J.board (J.code n e)=n by unfold Deck.board;rw [J.recover n e me]]
      refine ⟨?_,z.2⟩
      rw [show (Array101.Meadow.read (atBoard L n i) (name i e)).length=d by simp only [Array101.Meadow.read,atBoard,List.length_map,len]]
      exact b.1
    refine Nat.le_trans (Nat.le_of_eq ?_) e
    unfold count
    congr 2
    have eq:(fun a=>decide (script m (f n) (Array101.Meadow.read (atBoard L n i) (name i a))=0)
        && decide (P (J.code n a)))=(fun a=>decide (g a)):=by
      funext a
      by_cases h:P (J.code n a) <;> simp [g,h]
    rw [eq]
    funext a
    apply Bool.eq_iff_iff.mpr
    simp
  exact Nat.lt_asymm b.2 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ a) (hN n v))


theorem regular (ch:Unramified K) (w:Best J X (book J L) A)
    (s:∀B:Ultra,J.Thick B→B.p P→budget B J.board id X (book J L))
    (len:∀i,(L i).length=d) (q m:Nat):
    ∃N:Nat,∀n,N≤n→Array101.Meadow.rare (atBoard L n) (cards J P n) (J.s n).length d q m:=by
  obtain ⟨a,ha⟩:=uniform ch w s .A (len .A) q m
  obtain ⟨b,hb⟩:=uniform ch w s .B (len .B) q m
  obtain ⟨c,hc⟩:=uniform ch w s .C (len .C) q m
  obtain ⟨d,hd⟩:=uniform ch w s .D (len .D) q m
  refine ⟨a+b+c+d,?_⟩
  intro n g i
  cases i
  · exact ha n (by omega)
  · exact hb n (by omega)
  · exact hc n (by omega)
  · exact hd n (by omega)

end Harbor

end
end Aperture101.Motion
