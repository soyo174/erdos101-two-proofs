import ApertureOar101
/- An independent bounded menu on every star; its length never depends on the mesh. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

variable {q':Quad V→V} {P₂:K→K→K} {p₀:K×K}
    {L₀ L₁':V→List (K×K)} {ℓ:List (K×K)}

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

def Guided (t:List (Quad V)) (k:Nat) (δ:K) (M:Nat→Quad V→K) (g:Quad V→K) :=
  ∀e∈t,Normed k (fun i=>M i e) ∧ Box δ (stripe k (fun i=>M i e) (g e))

def Menu (t:List (Quad V)) (q:Quad V→V) (k:Nat) (ε:K) (g:Quad V→K) :=
  ∃a:Nat→V→K,(∀i v,0<a i v) ∧ ∀e∈t,∃i<k,Box ε (g e-a i (q e))

theorem menus {l:List K} {T':K}
    (gauge:∀x y:K,Box 1 x→Box 1 y→(∀u∈l,(x≤u↔y≤u))→Box δ (x-y))
    (estimate:∀u:Nat→K,Normed k u→∃l:List K,l.length≤k ∧ CloseRoots k R ε δ u l)
    (u:Guided t k δ M g) (b:∀e∈t,Box R (g e) ∧ T'≤g e)
    (sm:ε<T') (s:Single t q (requests M k l)) :
    Menu t q k ε g:=by
  have j (v:V):∃a:Nat→K,(∀i,0<a i) ∧ ∀e∈t,q e=v→∃i<k,Box ε (g e-a i):=by
    by_cases d:∃e∈t,q e=v
    · obtain ⟨f,h,rfl⟩:=d
      obtain ⟨L,m,n⟩:=estimate _ (u f h).1
      let A:=fun i:Nat=>(L[i]?).getD (1:K)
      refine ⟨fun i=>if 0<A i then A i else 1,fun i=>by dsimp only;split <;> grind,?_⟩
      intro e p j
      have cls(i:Nat) (hi:i<k):Box δ (M i e-M i f):=by
        apply gauge _ _ ((u _ p).1.1 i hi) ((u _ h).1.1 i hi)
        intro m b
        exact s _ p _ h j _ (List.mem_flatMap.mpr
          ⟨i,List.mem_range.mpr hi,List.mem_map_of_mem b⟩)
      obtain ⟨a,i,z⟩:=n _ _ cls (b _ p).1 (u _ p).2
      obtain ⟨i,s,r⟩:=List.mem_iff_getElem.mp i
      have y:A i=a:=by simp only [A,List.getD_getElem?,dif_pos s,r]
      have c:0<a:=by have:=(b _ p).2;unfold Box at z;grind
      exact ⟨i,by omega,by simp only [y,if_pos c];exact z⟩
    exact ⟨fun _=>1,fun _=>by grind,fun e m b=>(d ⟨_,m,b⟩).elim⟩
  exact ⟨fun i v=>(j v).choose i,fun i v=>(j v).choose_spec.1 i,
    fun e h=>(j (q e)).choose_spec.2 e h rfl⟩

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem size_lift (h:m^2≤24*(4*D)*n^2) (e:m=J+24*(4*D)*J+16) : J≤n:=by
  apply Nat.le_of_not_gt
  intro low
  have b:n<m:=by omega
  have c:24*(4*D)*n<m:=by
    have:=Nat.mul_le_mul_left (24*(4*D)) (Nat.le_of_lt low)
    omega
  have r:=Nat.mul_lt_mul_of_lt_of_le c (Nat.le_of_lt b) (by omega)
  rw [Nat.mul_assoc,←Nat.pow_two,←Nat.pow_two] at r
  omega

def Band (t:List (Quad V)) (L R:K) (g:Quad V→K):=∀e∈t,Box R (g e) ∧ L≤g e

theorem conference (cg:Cages V K) (cp:Supremum K) (ep:0<ε) (sm:ε<Lw)
    (D J k h:Nat) (R:K):
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀ {s:List V} {t:List (Quad V)} {x y:V→K} {Z w:Quad V→K×K}
      {M₁ M₂ M₃:Nat→Quad V→K} {g₁ g₂ g₃:Quad V→K},
      Raw s t x y Z T → serial t w Z → s.length^2≤D*t.length → N≤s.length →
      Markers t Quad.a w h k M₁ → Markers t Quad.b w h k M₂ → Markers t Quad.c w h k M₃ →
      Guided t k δ M₁ g₁ → Guided t k δ M₂ g₂ → Guided t k δ M₃ g₃ →
      Band t Lw R g₁ → Band t Lw R g₂ → Band t Lw R g₃ →
      ∃(U:List V) (F:List (Quad V)), U.Sublist s ∧ F.Sublist t ∧ Raw U F x y Z T ∧
        J≤U.length ∧ U.length^2≤pane D*F.length ∧
        Menu F Quad.a k ε g₁ ∧ Menu F Quad.b k ε g₂ ∧ Menu F Quad.c k ε g₃:=by
  obtain ⟨δ,y,z⟩:=sieve cp k R ep
  obtain ⟨l,p⟩:=gauges cp 1 y
  let m:=J+24*(4*D)*J+16
  refine ⟨m+4*D*(h*(k*l.length))*(2*(16*m)+1),δ,y,?_⟩
  intro s t x y Z w M₁ M₂ M₃ g₁ g₂ g₃ g o n j p₁ p₂ p₃ u₁ u₂ u₃ v₁ v₂ v₃
  have lift {M:Nat→Quad V→K} {q:Quad V→V} (a:Markers t q w h k M):
      Informs t q w (h*(k*l.length)) (requests M k l):=by
    simpa only [requests_length] using requested (l:=l) a
  obtain ⟨U,F,r,b,d,f,c,r₁,r₂,r₃⟩:=triad cg g o (lift p₁) (lift p₂) (lift p₃)
    n (m:=m) (by unfold m;omega) (by omega) (by omega)
  have seq {M:Nat→Quad V→K} {q:Quad V→V} {g':Quad V→K}
      (a:Guided t k δ M g') (v:Band t Lw R g') (j:Single F q (requests M k l)):
      Menu F q k ε g':=menus p z (fun _ i=>a _ (b.subset i)) (fun _ i=>v _ (b.subset i)) sm j
  exact ⟨U,F,r,b,d,size_lift f rfl,c,seq u₁ v₁ r₁,seq u₂ v₂ r₂,seq u₃ v₃ r₃⟩

end
end Aperture101.Glint
