import ApertureUmber101
/- Freeze a bounded strong physical neighbourhood through an edge without varying the ambient vertex type. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A:Ultra} {J:Deck V} {R:K}

variable [LE K]

open Array101.Wave (Strong)
variable {σ τ:List V} {B C:List (Quad V)} {X₁ Y₁:V→K} {w₁:Quad V→K×K}

def Inside (R:K) (m d N M:Nat) (x y:V→K) (w:Quad V→K×K) (D:Pen K)
    (f:ChartCoef K) (e:Quad V) (s:List V) (t:List (Quad V)):Prop:=
  e∈t ∧ Raw s t x y w R ∧ Strong s t d ∧ s.length^2≤(2*d)*t.length ∧
    N≤s.length ∧ s.length≤M ∧ ∀j∈t,Chart m x y w D f j

def Packet (R:K) (m d N M:Nat):Test (ChartCoef K) V K:=fun x y w D f e=>
  ∃s t,Inside R m d N M x y w D f e s t

variable {d N M:Nat} {X' Y':Nat→V→K} {W':Nat→Quad V→K×K}
  {G:Nat→Pen K} {F:Nat→ChartCoef K} {E:Nat→Quad V}

theorem gather_packet (g:A.p (fun n=>Packet R m d N M (X' n) (Y' n) (W' n) (G n) (F n) (E n))):
    ∃s:Nat→List V,∃t:Nat→List (Quad V),A.p (fun n=>
      Inside R m d N M (X' n) (Y' n) (W' n) (G n) (F n) (E n) (s n) (t n)):=by
  have h (n:Nat):∃s t,Packet R m d N M (X' n) (Y' n) (W' n) (G n) (F n) (E n)→
      Inside R m d N M (X' n) (Y' n) (W' n) (G n) (F n) (E n) s t:=by
    by_cases u:Packet R m d N M (X' n) (Y' n) (W' n) (G n) (F n) (E n)
    · obtain ⟨s,t,j⟩:=u
      exact ⟨s,t,fun _=>j⟩
    exact ⟨[],[],fun v=>(u v).elim⟩
  obtain ⟨s,v⟩:=axiomOfChoice h
  obtain ⟨t,v⟩:=axiomOfChoice v
  exact ⟨s,t,A.more g (fun n u=>v n u)⟩

theorem freeze_packet (g:A.p (fun n=>Packet R m d N M (X' n) (Y' n) (W' n) (G n) (F n) (E n))):
    ∃s:List V,∃t:List (Quad V),∃e∈t,Strong s t d ∧ s.length^2≤2*d*t.length ∧
    N≤s.length ∧ s.length≤M ∧ ∃p:Nat→V→V,A.p (fun n=>
      rowMap (p n) e=E n ∧ Raw s t (X' n ∘ p n) (Y' n ∘ p n) (W' n ∘ rowMap (p n)) R ∧
      ∀i∈t,Chart m (X' n ∘ p n) (Y' n ∘ p n) (W' n ∘ rowMap (p n)) (G n) (F n) i):=by
  obtain ⟨s,t,a⟩:=gather_packet g
  let j (n:Nat):=no (s n)
  have u:=A.more a (fun n h=>Germ.freeze h.2.1.gr h.2.2.2.2.2.1)
  obtain ⟨l,_,v⟩:=A.some (tuples (List.range M) M) (fun n i=>(s n).map (j n)=i)
    (A.more u (fun n m=>⟨_,m.1,rfl⟩))
  obtain ⟨o,_,w⟩:=A.some (tuples (palette (List.range M)) (M*M))
    (fun n i=>(t n).map (rowMap (j n))=i) (A.more u (fun n m=>⟨_,m.2,rfl⟩))
  obtain ⟨e,_,k⟩:=A.some o (fun n i=>rowMap (j n) (E n)=i)
    (A.more (A.both a w) (fun n m=>⟨_,m.2 ▸ List.mem_map_of_mem m.1.1,rfl⟩))
  have f:=A.both a (A.both v (A.both w k))
  obtain ⟨r,⟨i,p,q,b,y,z,_⟩,l₀,o₀,e₀⟩:=Ultra.exists_at f
  refine ⟨s r,t r,E r,i,q,b,y,z,fun n=>move (E r).a (s r) (s n),A.more f ?_⟩
  intro n h
  obtain ⟨⟨m₀,p₀,_,_,_,_,c⟩,u₁,u₂,u₃⟩:=h
  have back':=inverse_move (v:=(E r).a) (u₁.trans l₀.symm)
  have i₁:=shiftlist (v:=(E r).a) (u₁.trans l₀.symm)
  have i₂:=shiftrows (v:=(E r).a) p.gr (u₂.trans o₀.symm)
  have e₁:=renamed_raw p₀ back'
  have e₂:=renamed_chart p₀.gr back' c
  rw [i₁,i₂] at e₁
  rw [i₂] at e₂
  exact ⟨shifted p₀.gr m₀ (e₀.trans u₃.symm),e₁,e₂⟩

end Pendulum

end
end Aperture101.Motion
