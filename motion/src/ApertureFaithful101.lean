import ApertureCradle101
/- A real physical chart is its own spray, using an off-table normalization marker. -/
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

open Array101.Abel Array101.Abel.Palette
variable {θ:Role→K} {α:Nat→Role→K} {S:K→Prop} {L:Nat→List K} {i₀ i₁ i₂:Nat}

variable {M₀:Index3→K} {C₀:Nat→Index3→K}


variable {o:Role}

theorem identity (A:Ultra) (g:Raw s t x y w R) (n:0<t.length)
    (den:s.length^2 ≤ D*t.length) :
    ∃ W : Nat → Quad V → K×K, Spray A R (fun _ _ _ _ _ _=>True) D t.length
      t x y w (fun _=>x) (fun _=>y) W := by
  obtain ⟨a,m⟩:=List.exists_mem_of_ne_nil t (by intro h;rw[h] at n;simp at n)
  let b : Quad V := ⟨a.a,a.a,a.a,a.a⟩
  have off : b ∉ t := by
    intro u
    have q:x a.a+1≤x a.a :=(g.gp _ u _ u).1
    grind
  let Z : Quad V → K×K := fun e=>if e∈t then w e else (0,0)
  have atZ (e:Quad V) (u:e∈t) : Z e=w e:=if_pos u
  have bZ : Z b=(0,0):=if_neg off
  have ac : Array101.OrderCut.Clear t dots.A dots.C := fun _ m _ n =>
    role_unique (l:=.A) (q:=.C) g.gr (by intro h; cases h) m n
  have bd : Array101.OrderCut.Clear t dots.B dots.D := fun _ m _ n =>
    role_unique (l:=.B) (q:=.D) g.gr (by intro h; cases h) m n
  have shot:Raw s t x y Z R :=
    ⟨g.gr,g.th,fun e u=>by rw [atZ e u];exact g.sh _ u,g.gp,g.bx⟩
  refine ⟨fun _=>Z, ⟨g.gr.nd,ac,bd,g.gp,fun _ _ _ _=>Follows.fixed A _,
    fun _ he v att=>A.all fun _=>(native shot).sh _ he v att,
    fun _ he _ hf ne=>A.all fun _ eq=>ne (shot.collision he hf eq)⟩,
    (native g).sh,⟨b,fun _=>1,?_⟩,A.all fun _=>⟨s,shot,den,fun _ _=>trivial⟩,?_⟩
  · intro i h
    simp only [atZ _ h,bZ,Semiring.mul_one]
    rw [show (w i).1-0=(w i).1 by grind,show (w i).2-0=(w i).2 by grind]
    exact ⟨Follows.fixed A _,Follows.fixed A _⟩
  intro u
  have claim:(block t w u).length≤1:=by
    by_cases h:block t w u=[]
    · simp[h]
    obtain ⟨f,z⟩:=List.exists_mem_of_ne_nil _ h
    obtain ⟨fm,fe⟩:=select_in z
    exact ((show (block t w u).Sublist t from List.filter_sublist).nodup g.gr.nd).length_le_of_subset
      (l₂:=[f]) (fun e em=>List.mem_singleton.mpr (g.collision (select_in em).1 fm
        ((select_in em).2.trans fe.symm)))
  simpa using Nat.mul_le_mul_left t.length claim

theorem authentic (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (o:Role) (B D Q k d:Nat) (b:0<B) (d₀:0<D) (q:0<Q):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      Raw s t x y w (B:K) → N≤s.length → s.length^2≤D*t.length →
      evasion x w t o k d Q δ:=by
  obtain ⟨N,δ,a,j⟩:=granted law cg bar cp o B D Q k d b d₀ q
  let L:=edgeLimit (2*Q) d D
  refine ⟨D*(N+L*L)+1,Nat.succ_pos _,δ,a,?_⟩
  intro s t x y w g n den
  have r:s.length≤D*t.length:=
    Nat.le_trans (Nat.le_mul_self _) (by rw [←Nat.pow_two];exact den)
  have h:N+L*L<t.length:=Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le n r)
  obtain ⟨_,p⟩:=identity free g (by omega) den
  exact j p (by omega) (by unfold L at h;omega)

end
end Aperture101.Glint
