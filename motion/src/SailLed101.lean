import SailTide101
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

theorem sat {f g h:V→K} (p:Tide A R d t x X Y W)
    (ep:0<δ) (m:e∈t)
    (q:Report x (pick k .A) (pick k .B) (pick k .C) e
      (f (pick k .A e)) (g (pick k .B e)) (h (pick k .C e))) :
    A.p (fun n=>held (X n) f g h δ (roll k e)) := by
  obtain ⟨nz,one,two⟩:=q
  have rad:0<Net.rad (h (pick k .C e)):=by unfold Net.rad;grind
  have pos:=OrderedRing.mul_pos ep rad
  have r: Follows A (fun n=>X n (pick k .A e)*f (pick k .A e)+
      X n (pick k .B e)*g (pick k .B e) - X n (pick k .C e)*h (pick k .C e))
      (x (pick k .A e)*f (pick k .A e)+
      x (pick k .B e)*g (pick k .B e)-x (pick k .C e)*h (pick k .C e)) :=
    (follows_add ((p.axis _ m _).prod (Follows.fixed A _))
      ((p.axis _ m _).prod (Follows.fixed A _))).sub ((p.axis _ m _).prod (Follows.fixed A _))
  have a:(roll k e).a=pick k .A e:=(spin_label e .A k).symm
  have b:(roll k e).b=pick k .B e:=(spin_label e .B k).symm
  have c:(roll k e).c=pick k .C e:=(spin_label e .C k).symm
  rw [two] at r
  refine A.more (r _ pos) ?_
  intro n z
  unfold held
  rw [a,b,c]
  exact ⟨nz,by unfold Box;grind,by unfold Box at *;grind⟩

theorem no_led (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (dp:0<d) (R:K) (k:Nat) : ∃N:Nat,∀{A:Ultra} {t:List (Quad V)} {x:V→K}
    {X Y:Nat→V→K} {W:Nat→Quad V→K×K},
    N<t.length → Tide A R d t x X Y W →
    ¬led t (pick k .A) (pick k .B) (pick k .C) x := by
  obtain ⟨m,_,job⟩:=spinning cg bar cp dp (by decide : 0<2) k
  obtain ⟨B,big⟩:=Sundial.arch cp R
  obtain ⟨δ,pos,small⟩:=job ((B:K)+1) (by have l:0≤(B:K):=OrderedRing.natCast_nonneg;grind)
  refine ⟨m^2,?_⟩
  intro A t x X Y W hi p l
  obtain ⟨f,g,h,q⟩:=l
  let L:=fun (n:Nat) (e:Quad V)=>held (X n) f g h δ (roll k e)
  obtain ⟨n,o,s,u,r,z⟩:=p.show_at (Nat.le_of_lt hi)
    (every t L (fun _ i=>sat p pos i (q _ i)))
  rw [Nat.pow_two] at r
  have P:=small z r u.gr u.th u.sh u.gp (fun i m=> by have:=u.bx i m;unfold Box at *;grind) f g h
  have eq:count t (L n)=t.length:=by
    unfold count
    have f:Hol.select t (L n)=t:=List.filter_eq_self.mpr (fun _ he=>_root_.decide_eq_true (o _ he))
    exact congrArg List.length f
  change 2*count t (L n)≤t.length at P
  omega

end
end Array101.Sail
#print axioms Array101.Sail.no_led