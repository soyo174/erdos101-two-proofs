import ApertureBeaconTrail101
/- Uniform arithmetic conclusion on the host templates of the given palette tree. The tree itself is not constructed here. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Chime (Echoes unlock)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R:K} {d₀:Nat}


structure Ready (table:Book V (Quad V) B) (s:List V) (t:List (Quad V))
    (X Y:V→K) (W:Quad V→K×K) (R:K) (d z N M:Nat) : Prop where
  zeta:table.z=z
  raw:∀b,Raw (table.sh b) (table.rows b) X Y W R
  strong:∀b,Strong (table.sh b) (table.rows b) d
  low:∀b,N≤(table.sh b).length
  high:∀b,(table.sh b).length≤M
  full:∀b,Hull.Full (table.rows b) X Y W
  sub:∀b,table.rows b⊆t
  echo:∀b,Echoes s t (table.sh b) (table.rows b) X

theorem lists (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d z:Nat) (rp:0≤R) (hd:0<d) (hz:0<z) :
    ∃N:Nat,0<N ∧ ∀M:Nat,∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{B:Type} {table:Book V (Quad V) B} {s:List V} {t:List (Quad V)}
      {X Y:V→K} {W:Quad V→K×K}, Ready table s t X Y W R d z N M→
      ∃A₀,Family table X A₀ (Scalar t X) l:=by
  obtain ⟨N,hn,C,hc,test⟩:=Array101.Wave.force law cg bar cp R d z rp hd hz
  refine ⟨N,hn,?_⟩
  intro M
  obtain ⟨l,a,k⟩:=fixed cp M
  have r:=closed (characteristic K)
  have c:∀x∈0::1::l,Algebraic K x:=by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact r.zero
    rcases List.mem_cons.mp m with rfl|m
    · exact r.one
    exact a _ m
  refine ⟨l++bill (0::1::l) M,?_,?_⟩
  · intro x m
    exact (List.mem_append.mp m).elim (a x) (bill_clean r c M x)
  intro B table s t X Y W g
  have see:∀b,Hull.Seen (table.sh b) (table.rows b):=by
    intro b e m i
    have j:=(g.raw b).gr.g.vertices e m
    cases i <;> simp [name,j]
  obtain ⟨A₀,h⟩:=Classical.axiomOfChoice
    (fun b=>k (g.high b) (see b) (g.raw b).sh (g.full b))
  refine ⟨A₀,?_,see,fun b=>⟨(h b).1,fun e m i j k=>List.mem_append_left _ ((h b).2 e m i j k)⟩⟩
  intro b
  have q:=g.raw b
  have n:=(h b).1
  refine ⟨n,q.gr.nv,?_,fun {f} z=>(g.echo b).2 f z,?_,?_⟩
  · rintro f ⟨s₀,t₀,w⟩
    exact ⟨s₀,t₀,fun e he=>w e (g.sub b he)⟩
  · intro F a d m
    rw [g.zeta] at m
    exact unlock (test (g.low b) q (g.strong b)) (by grind) a d (Nat.le_of_lt m)
  · intro F a₀ h₀
    have j:∀e∈table.rows b,∀i,charge X (A₀ b) (name i e) e.a e.b∈l ∧
        charge X (A₀ b) (name i e) e.b e.a∈l:=
      fun e m i=>⟨(h b).2 _ m i .A .B,(h b).2 _ m i .B .A⟩
    have p:=fun f:V→K=>interpolate (f:=f) n (fun _ m=>Hull.distinct q.gp m)
    obtain ⟨u,L,f,w⟩:=fitted (see b) j (g.high b) n p a₀ h₀
    exact ⟨u,L,f,w.sub,w.nd,w.nonzero,w.eye,
      fun i a p b=>List.mem_append_right _ (w.price i a p b),w.columns,w.iff⟩

theorem synchronize (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d z:Nat) (rp:0≤R) (hd:0<d) (hz:0<z) :
    ∃N:Nat,0<N ∧ ∀M:Nat,∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{B E:Type} {table:Book V (Quad V) B} {s:List V} {t:List (Quad V)}
      {X Y:V→K} {W:Quad V→K×K}, Ready table s t X Y W R d z N M→
      ∀y:Tree table E,∀O:K→Prop,Place O→Good O l→
      ∀{p x},Trail (Marked y) X p p x→Native O x:=by
  obtain ⟨N,hn,k⟩:=lists law cg bar cp R d z rp hd hz
  refine ⟨N,hn,?_⟩
  intro M
  obtain ⟨l,L,k⟩:=k M
  refine ⟨l,L,?_⟩
  intro B E table s t X Y W g
  obtain ⟨A₀,f⟩:=k g
  exact fun y _ v h {_ _} u=>f.unit y v h u

end Beacon
end
end Aperture101.Motion
