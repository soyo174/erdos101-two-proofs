import SailLog101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}

theorem ban (cg:Cages V K) (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (jp:0<J) (R:K) (k:Nat) :
    ∃M:Nat,∀{A:Ultra} {H:Signal K} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
    {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {G:Type} [IntModule G] {f g h:V→G},
    M<t.length → Spray A R H J ((ceiling (tax (tax J)))^2) t x y w X Y W → ¬Log t x k f g h := by
  let D:=totalDue J+1
  have pos:0<J*D := Nat.mul_pos jp (Nat.succ_pos _)
  obtain ⟨U,m⟩:=no_led cg bar cp pos R k
  obtain ⟨L,o⟩:=no_read law bar cp pos R k
  refine ⟨D*(U+L),?_⟩
  intro A H t x y w X Y W G inst f g h size z book
  have p:=tide z
  obtain ⟨n,s,r,den⟩:=Ultra.exists_at p.real
  have cap: t.length≤s.length^2:=(sides r.gr).2.2
  have np:0<s.length:=by
    have:=Nat.lt_of_lt_of_le size cap
    by_cases zero:s.length=0
    · simp [zero] at this
    omega
  have cold:quiet t w (ceiling (tax (tax J))) s.length:=fun v=>Nat.le_trans (z.thin v) cap
  obtain ⟨l,q,bd,u⟩:=(seats r.gr k).compass (chart z k) book.latin np jp den cold
  have pay:t.length≤D*l.length:= Nat.le_trans cap
    (Nat.le_trans bd (Nat.mul_le_mul_right _ (Nat.le_succ (totalDue J))))
  have big := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le size pay)
  exact u.elim (o (by omega) (p.cut q pay) (book.cut q)) (m (by omega) (p.cut q pay))

def Books (A:Ultra) (t:List (Quad V)) (X:Nat→V→K) (k:Nat) :=
  ∀x:V→K,(∀e∈t,∀i:Role,Follows A (fun n=>X n (name i e)) (x (name i e))) →
      ∃G:Type,∃_:IntModule G,∃f g h:V→G,Log t x k f g h

theorem dry (cg:Cages V K) (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (k:Nat)
    (ng:∀{t:List (Quad V)} {X:Nat→V→K} {W:Nat→Quad V→K×K},
      (∀e∈t,free.p (fun n=>shinesOn H n (X n) (W n) e))→ Books free t X k) :
    ¬Flow V R d H := by
  intro z
  obtain ⟨J,jp,win⟩:=spray cp z
  obtain ⟨M,no⟩:=ban cg law bar cp jp R k
  obtain ⟨t,x,y,w,X,Y,W,big,p⟩:=win _ M (Nat.pow_pos (bound_pos (fee (fee jp))) (n:=2))
  have ok (e) (he:e∈t):free.p (fun n=>shinesOn H n (X n) (W n) e):=
    free.more p.native_chart fun _ ⟨_,_,_,j⟩=>j e he
  obtain ⟨G,inst,f,g,h,q⟩:=ng ok x (tide p).axis
  exact no big p q

end
end Array101.Sail
#print axioms Array101.Sail.ban
#print axioms Array101.Sail.dry