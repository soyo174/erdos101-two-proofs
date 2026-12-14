import TiltRay101
namespace Array101.Tilt
open Array101.Sail Array101.Affinity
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
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}

theorem back (k:Nat) (i:Role) : spinRole k (go (go (go i)))=spinRole (k+3) i := by
  induction k with
  | zero=>rfl
  | succ k ih => exact congrArg go ih

theorem start (V:Type) (k:Nat):
    View (k+3) (V:=V) (pick k .D) (pick k .B) (pick k .A) (pick k .C):=by
  have u (i:Role) (e:Quad V):pick k (go (go (go i))) e=name i (roll (k+3) e):=by
    unfold Sail.pick;rw [back,spin_label]
  exact ⟨u .A,u .D,.inr ⟨u .C,u .B⟩⟩

variable {U Y:V→K}

theorem Loom.guard (l:Loom t x y μ α z k) (g:Raw s t x y w R)
    (cu:clean s α U) (cv:clean s μ Y) :
    Sides s t (pick k .D) (pick k .B) (pick k .A) U Y ∧
    Guard t (pick k .D) (pick k .B) (pick k .A) (pick k .C) U Y (route z Y) ∧
    (∀e∈t,∀f∈t,U (pick k .D e)=U (pick k .D f)→Y (pick k .B e)=Y (pick k .B f)→e=f):=by
  have pair {r j:Role} (ne:r≠j):OrderCut.Clear t (pick k r) (pick k j):=
    fun _ a _ b=>role_unique g.gr (spin_ne k ne) a b
  have u {e f:Quad V} (h:e∈t) (i:f∈t) (a:U (pick k .D e)=U (pick k .D f)):
      pick k .D e=pick k .D f:=by
    have b:=l.tie _ h
    have c:=(l.lift _ h).side
    have y:α (pick k .D e)≠0:=by grind
    exact cu _ (designate g.gr _ _ h) _ (designate g.gr _ _ i) y a
  have v {e f:Quad V} (h:e∈t) (i:f∈t) (b:Y (pick k .B e)=Y (pick k .B f)):
      pick k .B e=pick k .B f:=
    cv _ (designate g.gr _ _ h) _ (designate g.gr _ _ i) (l.lift _ h).nz' b
  refine ⟨⟨g.gr.nd,designate g.gr _,designate g.gr _,designate g.gr _,
    pair (by simp),pair (by simp),pair (by simp),?_⟩,?_,?_⟩
  · intro e h f i b
    constructor
    · intro r
      rw [pair (show Role.A≠.D by simp) _ h _ i b (u h i r)]
    intro r
    rw [pair (show Role.A≠.B by simp) _ h _ i b (v h i r)]
  · intro e h f i b r
    rcases r with r|r
    · rw [pair (show Role.C≠.B by simp) _ h _ i b (v h i r)]
    have d:Y (pick k .A e)=Y (pick k .A f):=congrArg Map.c r
    have q:=cv _ (designate g.gr _ _ h) _ (designate g.gr _ _ i) (l.lift _ h).nz d
    rw [pair (show Role.C≠.A by simp) _ h _ i b q]
  exact fun _ h _ i p q=>pair (show Role.D≠.B by simp) _ h _ i (u h i p) (v h i q)

theorem ban (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K) (D k:Nat) (R:K)
    (dp:0<D) :∃m:Nat,0<m ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {μ α z:V→K},
      m≤s.length → s.length^2≤D*t.length → Raw s t x y w R → Loom t x y μ α z k→False:=by
  obtain ⟨B,big⟩:=Sundial.arch cp R
  obtain ⟨J,P,j,_,act⟩:=Band.coalesce law bar cp dp (Nat.succ_pos B) (k+3)
  refine ⟨J+P+1,by omega,?_⟩
  intro s t x y w μ α z n b g l
  have f:Raw s t x y w ((B+1:Nat):K):=by
    refine ⟨g.gr,g.th,g.sh,g.gp,?_⟩
    intro i hi
    have :=g.bx _ hi
    rw [Semiring.natCast_succ]
    unfold Box at *
    grind
  obtain ⟨i,o,p⟩:=tinting g.gr [α,μ]
  obtain ⟨u,v,a⟩:=l.guard g (p _ (List.mem_cons_self ..)) (p μ (by simp))
  obtain ⟨L,r,c,h⟩:=act (by omega:J≤s.length) b f u (l.rides i o) v (start V k)
  have lim:L.length≤1:=by
    refine Abel.charge (m:=[()]) (f:=fun _=>()) (g.gr.nd.sublist r) (fun _ _=>by simp) ?_
    exact fun e x f y _=>a _ (r.subset x) _ (r.subset y) (h e x f y).1 (h e x f y).2
  have y:=Nat.le_trans c (Nat.mul_le_mul_left P lim)
  have u:s.length≤s.length^2:=by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem forbid (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K) (D k:Nat) (R:K) :
    ∃m:Nat,0<m ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      m≤s.length → s.length^2≤D*t.length → Raw s t x y w R →
      ∀β:V→K,(∀e∈t,∃z:K,z≠0 ∧ ∀i:Role,i≠.D→β (pick k i e)=z*(x (pick k i e)-x (pick k .D e)))→False:=by
  obtain ⟨m,mp,act⟩:=ban law bar cp (2*Moss.fee (12*D)*4+1) k R (Nat.succ_pos _)
  refine ⟨m+2*Moss.fee (12*D)+1,by omega,?_⟩
  intro s t x y w h b g β v
  have dp:0<D:=Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le
    (Nat.pow_pos (show 0<s.length by omega)) b)
  obtain ⟨l,r,c,α,z,u⟩:=threaded g (k:=k) (β:=β) v dp (by omega) b
  exact act (by omega:m≤s.length) (Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    (g.restrict r) u

end
end Array101.Tilt
#print axioms Array101.Tilt.ban
#print axioms Array101.Tilt.forbid
