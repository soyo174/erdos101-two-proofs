import ApertureTally101
/- An absolute one-eighth fraction loses a single angle and still has five-coordinate polynomial avoidance. -/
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

def living (k d:Nat) (G:Trio→K→K→K):=
  (∀i∈cube k,ScreenPoly K d (G i)) ∧ ∃i∈cube k,liveCurve (G i)

def instanceAt (x:V→K) (w:Quad V→K×K) (k:Nat) (δ:K) (p:Role) (G:Trio→K→K→K) (e:Quad V):=
  ∃i∈cube k,Box (δ*magnitude (G i (w e).1 (w e).2))
    (prism k (fun j=>G j (w e).1 (w e).2)
      (x (name (go p) e)) (x (name (go (go p)) e)) (x (name (go (go (go p))) e)))

def evasion (x:V→K) (w:Quad V→K×K) (t:List (Quad V)) (p:Role) (k d Q:Nat) (δ:K):=
  ∀G:Trio→K→K→K,living k d G → Q*count t (instanceAt x w k δ p G)<t.length

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bouquet.pick (tp:0<t.length) (nd:t.Nodup) (q:0<Q)
    (h:bouquet x w t k d (3*(8*Q)^4) δ):
    ∃p:Role,∃v:List (Quad V),v.Sublist t ∧ t.length≤8*v.length ∧ evasion x w v p k d Q δ:=by
  let Z₀:Type:={G:Trio→K→K→K // living k d G}
  let b:=fun p (G:Z₀)=>instanceAt x w k δ p G.val
  have sp (σ:Role→Z₀):(3*(8*Q)^4)*count t (fun e=>∀p,b p (σ p) e)<t.length:=by
    apply h (fun i=>(σ i.1).val i.2)
    exact ⟨fun i m=>(σ i.1).property.1 _ (in_sector.mp m),fun p=>(σ p).property.2⟩
  obtain ⟨p,v,j,m,a⟩:=choose_triple (b:=b) tp nd q sp
  exact ⟨p,v,j,m,fun G h=>a ⟨G,h⟩⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Spray.retained (p:Spray A R H D (8*I) t x y w X Y W) (h:v.Sublist t)
    (size:t.length≤8*v.length) : Spray A R H (D*8) I v x y w X Y W:=by
  obtain ⟨e,u,b⟩:=p.normal
  refine ⟨p.sample.restrict h,fun _ i=>p.rows _ (h.subset i),
    ⟨e,u,fun _ r=>b _ (h.subset r)⟩,A.more p.native_chart ?_,?_⟩
  · intro n m
    obtain ⟨s,a,c,fg⟩:=m
    exact ⟨s,a.restrict h,by rw [Nat.mul_assoc];exact Nat.le_trans c (Nat.mul_le_mul_left _ size),
      fun _ i=>fg _ (h.subset i)⟩
  intro z
  have r:(block v w z).Sublist (block t w z):=h.filter _
  apply Nat.le_of_mul_le_mul_left _ (by decide:0<8)
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ r.length_le) (Nat.le_trans (p.thin z) size)

theorem retort (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (b:0<B) (g:Flow V (B:K) D H):
    ∃J:Nat,0<J ∧ ∀Q k d:Nat,0<Q→∃δ:K,0<δ ∧ ∃p:Role,
      ∀I N:Nat,∃t:List (Quad V),∃ x y w X Y W,
        N<t.length ∧ Spray free (B:K) H J I t x y w X Y W ∧ evasion x w t p k d Q δ:=by
  obtain ⟨J,l,m⟩:=marigold law cg bar cp b g
  refine ⟨J*8,by omega,?_⟩
  intro Q k d q
  obtain ⟨δ,dp,r⟩:=m (3*(8*Q)^4) k d (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  let F:Nat→Role→Prop:=fun n p=>∃t:List (Quad V),∃ x y w X Y W,
      n<t.length ∧ Spray free (B:K) H (J*8) n t x y w X Y W ∧ evasion x w t p k d Q δ
  have good(n:Nat) : ∃p∈roster,F n p:=by
    obtain ⟨t,x,y,w,X,Y,W,o,s,u⟩:=r (8*n) (8*n)
    obtain ⟨p,v,i,a,j⟩:=u.pick (by omega) s.sample.nd q
    exact ⟨p,all_names p,v,x,y,w,X,Y,W,by omega,s.retained i a,j⟩
  obtain ⟨p,_,z⟩:=free.some roster F (free.all good)
  refine ⟨δ,dp,p,?_⟩
  intro I N
  obtain ⟨n,a,⟨t,x,y,w,X,Y,W,u,s,r⟩⟩:=Ultra.exists_at (free.both
    (free.tails (P:=fun n=>I+N≤n) ⟨I+N,fun _ v=>v⟩) z)
  exact ⟨t,x,y,w,X,Y,W,by omega,s.trim (by omega),r⟩

end
end Aperture101.Glint
