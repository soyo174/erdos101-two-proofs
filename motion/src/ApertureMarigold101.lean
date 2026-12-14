import ApertureHundred101
/- Uniform five-coordinate polynomial exclusion on moving centers and one surviving triple. -/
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

variable {M' : Index3→Quad V→K}

variable {p':Role} {r₀:Trio} {σ:Role→Trio}

variable {G₃:Index3→K→K→K}

def readings (w:Quad V→K×K) (G:Index3→K→K→K) (i:Index3) (e:Quad V):=
  G i (w e).1 (w e).2

def radiant (k d:Nat) (G:Index3→K→K→K):=
  (∀i∈sectors k,ScreenPoly K d (G i)) ∧ ∀p:Role,∃i∈cube k,liveCurve (G (p,i))

def varnish (x:V→K) (w:Quad V→K×K) (k:Nat) (δ:K) (G:Index3→K→K→K) (e:Quad V):=
  ∀p:Role,∃i∈cube k,Box (δ*magnitude (readings w G (p,i) e))
    (surface k (fun j=>readings w G j e) (anglesAt x e) p)

def bouquet (x:V→K) (w:Quad V→K×K) (t:List (Quad V)) (k d Q:Nat) (δ:K):=
  ∀G:Index3→K→K→K,radiant k d G → Q*count t (varnish x w k δ G)<t.length

theorem alive_test (z:0<δ) (h:varnish x w k δ G₃ e)
    (a:∀p:Role,σ p∈cube k):
    shell_near k δ (fun i=>readings w G₃ i e) (anglesAt x e) ∨
      ∃p∈roster,onCurve (G₃ (p,σ p)) w e:=by
  by_cases b:∃p∈roster,onCurve (G₃ (p,σ p)) w e
  · exact .inr b
  left
  intro p
  obtain ⟨i,f,r⟩:=h p
  by_cases n:readings w G₃ (p,i) e=0
  · refine ⟨σ p,a p,fun d=>b ⟨p,all_names _,d⟩,?_⟩
    apply r.widen
    rw [n]
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (Std.le_of_lt z)
    unfold magnitude;split <;> split <;> grind
  exact ⟨i,f,n,r⟩

theorem polygons (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (B D Q k d:Nat) (b:0<B) (d₀:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K},
      Spray A (B:K) H D I t x y w X Y W → N<t.length →
      edgeLimit (5*Q) d D*edgeLimit (5*Q) d D≤I →
      bouquet x w t k d Q δ:=by
  obtain ⟨N,δ,u,g⟩:=near_trio law cg bar cp B D (5*Q) k (d+d) b d₀ (by omega)
  refine ⟨N,δ,u,?_⟩
  intro A I H t x y w X Y W s n z G f
  let M:=readings w G
  let P:=fun e=>shell_near k δ (fun j=>M j e) (anglesAt x e)
  let v:=part t P
  have sub:v.Sublist t:=List.filter_sublist
  have a:5*Q*count t P<t.length:=g (M:=M) s n sub
    (fun i b=>(along s (fun _=>.inl rfl) (f.1 i b)).restrict sub.subset)
    (fun i b=>(along s (fun _=>.inr (.inl rfl)) (f.1 i b)).restrict sub.subset)
    (fun _ b=>(mem.mp b).2)
  obtain ⟨σ,m⟩:=Classical.axiomOfChoice f.2
  let F₀:=fun p=>onCurve (G (p,σ p)) w
  let E:=fun e=>∃p∈roster,F₀ p e
  have fees (p:Role) (_:p∈roster):5*Q*count t (F₀ p)≤t.length:=
    Nat.le_of_lt (anti_curve s (by omega) z (f.1 _ (in_sector.mpr (m p).1)) (m p).2)
  have e:5*Q*count t E≤roster.length*t.length:=
    collect (b:=F₀) (v:=part t E) fees (fun _ b=>(mem.mp b).2) List.filter_sublist s.sample.nd
  have l:=Radar.count_union (p:=varnish x w k δ G) (q:=P) (w:=E) t
    (fun _ _ r=>alive_test u r (fun p=>(m p).1))
  have w₀:=Nat.mul_le_mul_left Q l
  rw [Nat.mul_add] at w₀
  rw [Nat.mul_assoc] at a e
  rw [show roster.length=4 by rfl] at e
  change Q*count t (varnish x w k δ G) ≤ Q*count t P+Q*count t E at w₀
  omega

theorem marigold (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (b:0<B) (g:Flow V (B:K) D H):
    ∃J:Nat,0<J ∧ ∀Q k d:Nat,0<Q→∃δ:K,0<δ ∧
      ∀I N:Nat,∃t:List (Quad V),∃ x y w X Y W,
        N<t.length ∧ Spray free (B:K) H J I t x y w X Y W ∧ bouquet x w t k d Q δ:=by
  obtain ⟨J,p,h⟩:=spray cp g
  refine ⟨J,p,?_⟩
  intro Q k d q
  obtain ⟨z,δ,l,v⟩:=polygons law cg bar cp B J Q k d b p q
  refine ⟨δ,l,?_⟩
  intro I N
  let L:=edgeLimit (5*Q) d J
  obtain ⟨t,x,y,w,X,Y,W,j,b⟩:=h (I+L*L+1) (N+z) (by omega)
  exact ⟨_,_,_,_,_,_,_,by omega,b.trim (by omega),v b (by omega) (by unfold L at *;omega)⟩

end
end Aperture101.Glint
