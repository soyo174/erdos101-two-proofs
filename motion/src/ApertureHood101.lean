import ApertureDeck101
import LinnetJoin101
/- Uniform finite degree certificates on all diagrams of bounded support, then on arbitrary Strong charts. -/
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

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Bird (Travel still)
open Array101.Wave (Strong)
variable {t₁:List (Quad V)} {D₀:Diff T} {J₀:Nat} {M:Motor K}


def witness (T:K→Prop) (s:List V) (t:List (Quad V)) (g h:V→K) (Z:Quad V→K×K) (k:Nat) :=
  ∃J:V→Jet K,Travel t g Z J ∧ Brace T s g h J k

omit [Field K] in
theorem name_rename (p:V→I) (e:Quad V) (i:Role) : name i (rowMap p e)=p (name i e) := by
  cases i <;> rfl

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rename_dia (r:Raw s t g h w' R) {p:V→I} {q:I→V} (u:Back s p q) :
    Diagram (s.map p) (t.map (rowMap p)) (g∘q) (h∘q) (w'∘rowMap q) := by
  intro a ha i
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp ha
  have o:=designate r.gr i _ he
  simp only [name_rename,Function.comp_apply,rowBack u r.gr he,u _ o]
  exact ⟨List.mem_map_of_mem o,r.sh e he _ (chosen i e)⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rename_witness (r:FrameGraph s t (point g h)) {p:V→I} {q:I→V} (u:Back s p q)
    (a:witness T (s.map p) (t.map (rowMap p)) (g∘q) (h∘q) (w'∘rowMap q) k):
    witness T s t g h w' k := by
  obtain ⟨F,a,b⟩:=a
  refine ⟨F∘p,⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨v,d,A,B,z⟩:=a.moves _ (List.mem_map_of_mem he)
    refine ⟨v,d,A,B,?_⟩
    intro i
    have h₀:=z i
    simp only [Function.comp_apply,name_rename,rowBack u r he,u _ (designate r i _ he)] at h₀
    exact h₀
  · intro e he i
    have h₀:=a.fixed _ (List.mem_map_of_mem he) i
    simp only [name_rename] at h₀
    exact h₀
  intro v hv
  have h₀:=b _ (List.mem_map_of_mem hv)
  simp only [Fasten,Function.comp_apply,u _ hv] at h₀
  exact h₀

theorem witness_limit (V:Type) (R:K) (k:Nat):
    ∃q:Nat,∀ (a:Snapshot V K) (T:K→Prop),Base T→a.s.length≤k→
      Raw a.s a.t a.x a.y a.z R→witness T a.s a.t a.x a.y a.z q := by
  apply Classical.byContradiction
  intro no'
  have f (n:Nat):∃a:Snapshot V K,∃T:K→Prop,Base T ∧ a.s.length≤k ∧
      Raw a.s a.t a.x a.y a.z R ∧ ¬witness T a.s a.t a.x a.y a.z n:=by
    apply Classical.byContradiction
    intro h
    exact no' ⟨n,fun a T b j r=>Classical.byContradiction (fun p=>h ⟨a,T,b,j,r,p⟩)⟩
  obtain ⟨v,f⟩:=axiomOfChoice f
  obtain ⟨T₀,g⟩:=axiomOfChoice f
  let L:=fun n=>(v n).s.map (no (v n).s)
  let E:=fun n=>(v n).t.map (rowMap (no (v n).s))
  have z:=fun n=>Germ.freeze (g n).2.2.1.gr (g n).2.1
  obtain ⟨s,_,a⟩:=free.some (tuples (List.range k) k) (fun n l=>L n=l)
    (free.all (fun n=>⟨_,(z n).1,rfl⟩))
  obtain ⟨t,_,b⟩:=free.some (tuples (palette (List.range k)) (k*k))
    (fun n l=>E n=l) (free.all (fun n=>⟨_,(z n).2,rfl⟩))
  by_cases ne:Nonempty V
  case neg =>
    exact (g 0).2.2.2 ⟨fun i=>(ne ⟨i⟩).elim,⟨fun e _=>(ne ⟨e.a⟩).elim,
      fun e _=>(ne ⟨e.a⟩).elim⟩,fun i _=>(ne ⟨i⟩).elim⟩
  let v₀:=Classical.choice ne
  let q:=fun n=>readAt v₀ (v n).s
  let X:=fun n=>(v n).x∘q n
  let Y:=fun n=>(v n).y∘q n
  let Z:=fun n=>(v n).z∘rowMap (q n)
  have t₀:=free.both a b
  have p:=descent_jet (characteristic K) (A:=free) (fun n=>(g n).1)
    (s:=s) (t:=t) (X:=X) (Y:=Y) (Z:=Z)
    (free.more t₀ (fun n hn=>by rw [←hn.1,←hn.2];exact rename_dia (g n).2.2.1 (Germ.back _ _)))
  obtain ⟨n,⟨hs,ht⟩,w⟩:=Ultra.exists_at (free.both t₀ p)
  rw [←hs,←ht] at w
  exact (g n).2.2.2 (rename_witness (g n).2.2.1.gr (Germ.back v₀ _) w)

theorem personal (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (D B:Nat) (rp:0≤R) (dp:0<D) (bp:0<B):
    ∃m Q:Nat,0<Q ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      m≤s.length→Raw s t x y w R→Strong s t D→∀T:K→Prop,Base T→
      s.length≤B*count s (Fasten T x y)→∀p∈s,Budget T (Gen T [x p,y p]) Q:=by
  obtain ⟨m,k,_,f⟩:=Array101.Linnet.certificates law cg bar cp R D B rp dp bp
  obtain ⟨q,b⟩:=witness_limit V R k
  refine ⟨m,q+1,by omega,?_⟩
  intro s t x y w n r j T a l p hp
  obtain ⟨u,us,pu,uk,z⟩:=f n r j _ l p hp
  let P:=fun i=>i∈u
  have d:=Array101.Wave.slice r P
  have sz:(Array101.Hol.select s P).length≤k:=by
    exact Nat.le_trans (d.gr.nv.length_le_of_subset (l₂:=u) (fun _ h=>(select_in h).2)) uk
  obtain ⟨J,v,e⟩:=b ⟨_,_,x,y,w⟩ T a sz d
  have y₀:=(z P (fun _ h=>h)).pins d v (fun i hi=>(e i hi).1)
  exact ((e p (Array101.Abel.selected.mpr ⟨hp,pu⟩)).2 y₀).more (by omega)

end
end Aperture101.Motion
