import ApertureFirebreak101
/- A two-slot charging argument for sets meeting each dual line at boundedly many locations. -/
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

theorem capacity_tiny {n k p a b:Nat} (c:p≤a*b) (m:k*k*p≤n*n):
    k*p≤n*(a+b):=by
  apply Nat.le_of_not_gt
  intro bad
  have left:n*a<k*p:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.le_add_right a b)) bad
  have right:n*b<k*p:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.le_add_left b a)) bad
  have t:=Nat.mul_lt_mul_of_lt_of_le left (Nat.le_of_lt right) (show 0<k*p by omega)
  have q:=Nat.mul_le_mul m c
  grind

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ink (s:List V) (ℓ:List (K×K)) (L:V→List (K×K))
    (nd:ℓ.Nodup) (b:∀i,(L i).length≤d):
    total ℓ (fun p=>count s (fun i=>p∈L i))≤s.length*d:=by
  simp only [count_total]
  rw [total_flip ℓ s (fun p i=>yes (p∈L i))]
  apply total_le
  intro i _
  rw [←count_total ℓ (fun p=>p∈L i)]
  have u : select ℓ (fun p=>p∈L i)⊆L i:=fun _ e=>(select_in e).2
  exact Nat.le_trans ((show (select ℓ (fun p=>p∈L i)).Nodup from
    List.filter_sublist.nodup nd).length_le_of_subset u) (b i)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bill_line (s:List V) (t:List (Quad V)) (w:Quad V→K×K) (q:Quad V→V)
    (hit:∀e∈t,q e∈s) (g:∀e∈t,w e∈L₀ (q e)) (p:K×K):
    (bank (block t w p) q).length≤count s (fun i=>p∈L₀ i):=by
  apply (nodup _ _).length_le_of_subset (l₂:=select s (fun i=>p∈L₀ i))
  intro i m
  obtain ⟨e,j,rfl⟩:=bank_in.mp m
  obtain ⟨a,rfl⟩:=select_in j
  exact picked.mpr ⟨hit _ a,g _ a⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem two_lines (p:Spray A R H D I t x y w X Y W) (a:k*k≤I)
    (s:List V) (l:t.length≤s.length*s.length) (b:s.length^2≤D*t.length)
    (e:v.Sublist t) (aq:∀e∈v,q e∈s) (bq:∀e∈v,q' e∈s)
    (pair:Array101.OrderCut.Clear t q q')
    (u:∀i,(L₀ i).length≤d) (u':∀i,(L₁' i).length≤d)
    (hi:∀e∈v,w e∈L₀ (q e)) (hj:∀e∈v,w e∈L₁' (q' e)):
    k*v.length≤2*d*D*t.length:=by
  let α:=fun r=>count s (fun i=>r∈L₀ i)
  let β:=fun r=>count s (fun i=>r∈L₁' i)
  have count_one (z:K×K) :
      k*(block v w z).length≤s.length*(α z + β z):=by
    have j:(block v w z).Sublist t:=Array101.OrderCut.sub.trans e
    have u:=capacity (p.sample.nd.sublist j)
      (show Array101.OrderCut.Clear (block v w z) q q' from
        fun _ i _ f=>pair _ (j.subset i) _ (j.subset f))
    apply capacity_tiny
    · exact Nat.le_trans u (Nat.mul_le_mul (bill_line s v w q aq hi z)
        (bill_line s v w q' bq hj z))
    have r:(block v w z).Sublist (block t w z):=e.filter _
    exact Nat.le_trans (Nat.mul_le_mul a r.length_le) (Nat.le_trans (p.thin z) l)
  let r:=sites v w
  have m:=Array101.OrderCut.complete v (z:=w) (s:=r) (fun _ i=>site.mpr ⟨_,i,rfl⟩)
  apply Nat.le_trans (Nat.mul_le_mul_left _ m)
  rw [←total_const]
  apply Nat.le_trans (total_mono r (fun i _=>count_one i))
  rw [total_const,total_plus]
  have u₁:=ink s r L₀ (sites_stable v w) u
  have u₂:=ink s r L₁' (sites_stable v w) u'
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add u₁ u₂))
  rw [Nat.pow_two] at b
  have:=Nat.mul_le_mul_left (2*d) b
  grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pins (p:Spray A R H D I t x y w X Y W) (a:k≤I)
    (e:v.Sublist t) (u:∀e∈v,w e∈ℓ):
    k*v.length≤ℓ.length*t.length:=by
  apply Nat.le_trans (Nat.mul_le_mul_left k (Array101.OrderCut.complete v u))
  rw [←total_const]
  apply total_le
  intro r _
  have z:(block v w r).Sublist (block t w r):=e.filter _
  exact Nat.le_trans (Nat.mul_le_mul a z.length_le) (p.thin r)

end
end Aperture101.Glint
