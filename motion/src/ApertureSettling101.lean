import ApertureCrest101
/- Closed convergence of a family of finite sets built by field operations of bounded complexity. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

def Settles (A:Ultra) (f:Nat→K→Prop) (S:K→Prop) :=
  ∀u:Nat→K, A.p (fun n=>f n (u n)) → ∃x:K, S x ∧ Follows A u x

def binary (op:K→K→K) (S T:K→Prop) (z:K) :=
  ∃x y,S x ∧ T y ∧ z=op x y

def invert (r:K) (S:K→Prop) (z:K) :=
  Box r z ∧ ∃x, S x ∧ z*x=1

def Pilots (A:Ultra) (L:Nat→List K) (s:List K) :=
  Settles A (fun n x=>x∈L n) (fun x=>x∈s)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem transfer (h:Follows A u x) (w:A.p (fun n=>v n=u n)) : Follows A v x:=by
  intro d p
  apply A.more (A.both w (h d p))
  intro n b
  rw [b.1];exact b.2

theorem compare (h:Follows A u x) (p:Follows A v y)
    (w:A.p (fun n=>u n≤v n)) : x≤y:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,o,e⟩:=scale_down (w:=(3:K)) (by grind) (show 0<x-y by grind)
  obtain ⟨n,a,b,c⟩:=Ultra.exists_at (A.both w (A.both (h d o) (p d o)))
  unfold Box at *
  grind

theorem sealed (h:Follows A u x) (w:A.p (fun n=>Box r (u n))) : Box r x:=
  ⟨compare (Follows.fixed A (-r)) h (A.more w fun _ q=>q.1),
    compare h (Follows.fixed A r) (A.more w fun _ q=>q.2)⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Settles.union (h:Settles A f S) (p:Settles A g T) :
    Settles A (fun n x=>f n x ∨ g n x) (fun x=>S x ∨ T x):=by
  intro u w
  rcases Ultra.either w with b|b
  · obtain ⟨x,a,c⟩:=h u b;exact ⟨x,.inl a,c⟩
  · obtain ⟨x,a,c⟩:=p u b;exact ⟨x,.inr a,c⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Settles.operation (h:Settles A f S) (p:Settles A g T)
    {op:K→K→K} (m:∀{u v:Nat→K} {x y},Follows A u x→Follows A v y→
      Follows A (fun n=>op (u n) (v n)) (op x y)) :
    Settles A (fun n=>binary op (f n) (g n)) (binary op S T):=by
  intro u w
  unfold binary at w
  obtain ⟨i,b⟩:=Ultra.get A 0 _ w
  obtain ⟨j,c⟩:=Ultra.get A 0 _ b
  obtain ⟨x,s,d⟩:=h i (A.more c (fun _ v=>v.1))
  obtain ⟨y,t,e⟩:=p j (A.more c (fun _ v=>v.2.1))
  exact ⟨_,⟨x,y,s,t,rfl⟩,transfer (m d e) (A.more c (fun _ v=>v.2.2))⟩

theorem Settles.inv (h:Settles A f S) (cp:Supremum K) (r:K) :
    Settles A (fun n=>invert r (f n)) (invert r S):=by
  intro u w
  have z:=A.more w (fun _ v=>v.1)
  obtain ⟨x,a⟩:=bounded cp z
  obtain ⟨j,c⟩:=Ultra.get A 0 _ (A.more w (fun _ v=>v.2))
  obtain ⟨y,t,e⟩:=h j (A.more c (fun _ v=>v.1))
  have l:Follows A (fun _=>1:Nat→K) (x*y):=transfer (a.prod e)
    (A.more c (fun _ v=>v.2.symm))
  exact ⟨x,⟨sealed a z,y,t,same_limit l (Follows.fixed A 1) rfl⟩,a⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem single (h:Follows A u x) : Settles A (fun n y=>y=u n) (fun y=>y=x) :=
  fun _ w=>⟨_,rfl,transfer h w⟩

theorem pilots (A:Ultra) (s:List K) : Pilots A (fun _=>s) s:=by
  intro u w
  obtain ⟨x,h,p⟩:=A.some s (fun n y=>u n=y) (A.more w fun n z=>⟨_,z,rfl⟩)
  exact ⟨x,h,transfer (Follows.fixed A x) p⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Pilots.cons (h:Pilots A L s) (w:Follows A u x) :
    Pilots A (fun n=>u n::L n) (x::s):=by
  unfold Pilots
  simp only [List.mem_cons]
  exact (single w).union h

theorem lift_pow (h:Follows A u x) (n:Nat) : Follows A (fun k=>u k^n) (x^n):=by
  induction n with
  | zero=>simp only [Semiring.pow_zero];exact Follows.fixed A 1
  | succ n ih=>simp only [Semiring.pow_succ];exact ih.prod h

theorem pilots_powers (h:Follows A u x) (n:Nat) :
    Pilots A (fun k=>powers (u k) n) (powers x n):=by
  induction n with
  | zero=>exact pilots A []
  | succ n ih=>exact ih.cons (lift_pow h n)

end
end Aperture101.Dial
