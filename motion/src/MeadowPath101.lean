import MeadowTilt101
namespace Array101.Meadow
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

def Turn (A:Ultra) (s u:Nat→K) (x y:K):Prop:=
  ∃v:Nat→K,Follows A v y ∧ A.p (fun n=>u n-x=s n*v n)

theorem Turn.limit (h:Turn A s U a a') (p:Follows A s 0):Follows A U a:=by
  obtain ⟨v,w,k⟩:=h
  have z:=approaching (Follows.fixed A a) (p.prod w)
  rw [show a+0*a'=a by grind] at z
  exact aligned z (A.more k fun i q=>by grind)

theorem Turn.fixed (A:Ultra) (s:Nat→K) (x:K):Turn A s (fun _=>x) x 0:=
  ⟨_,Follows.fixed A 0,A.all fun _=>by grind⟩

theorem Turn.sub (p:Turn A s U a a') (q:Turn A s V' c c'):
    Turn A s (fun i=>U i-V' i) (a-c) (a'-c'):=by
  obtain ⟨u,k,e⟩:=p;obtain ⟨v,l,m⟩:=q
  exact ⟨_,k.sub l,A.more (A.both e m) fun i t=>by grind⟩

theorem Turn.add (p:Turn A s U a a') (q:Turn A s V' c c'):
    Turn A s (fun i=>U i+V' i) (a+c) (a'+c'):=by
  obtain ⟨u,k,e⟩:=p;obtain ⟨v,l,m⟩:=q
  exact ⟨_,approaching k l,A.more (A.both e m) fun i t=>by grind⟩

theorem Turn.prod (p:Turn A s U a a') (q:Turn A s V' c c') (h:Follows A s 0):
    Turn A s (fun i=>U i*V' i) (a*c) (a'*c+a*c'):=by
  have l:=q.limit h
  obtain ⟨u,k,e⟩:=p;obtain ⟨v,o,m⟩:=q
  exact ⟨_,approaching (k.prod l) ((Follows.fixed A a).prod o),A.more (A.both e m) fun i t=>by grind⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Turn.shift (a:K) (s:Nat→K) (p:Follows A U c):Turn A s (fun i=>a+s i*U i) a c:=
  ⟨_,p,A.all fun _=>by grind⟩

theorem Turn.still (h:Turn A s U a a') (p:A.p (fun i=>s i≠0)) (u:A.p (fun i=>U i=a)):a'=0:=by
  obtain ⟨_,w,e⟩:=h
  apply Classical.byContradiction;intro n
  obtain ⟨i,f,q,x,y⟩:=Ultra.exists_at (A.both p (A.both u (A.both e (stays w n))))
  grind

theorem Crop.limit {U:Nat→E} {z:E} (h:Crop xs n f)
    (p:∀x∈xs,Follows A (fun i=>x (U i)) (x z)):
    Follows A (fun i=>f (U i)) (f z):=by
  induction h with
  | lit c=>exact Follows.fixed _ _
  | step _ q ih=>exact ih.prod (p _ q)
  | sub _ _ a b=>exact a.sub b
  | more _ _ t=>exact t

def Speed (A:Ultra) (T:E→(Nat→K)→(Nat→E)→Prop) (f:E→K) (q:E→K):Prop:=
  ∀z:E,∀s:Nat→K,∀u:Nat→E,Follows A s 0→T z s u→Turn A s (fun i=>f (u i)) (f z) (q z)

theorem Crop.drive {T:E→(Nat→K)→(Nat→E)→Prop}
    (h:Crop xs n f) (p:∀x∈xs,∃q,Crop ys d q ∧ Speed A T x q)
    (v:xs⊆ys):∃q,Crop ys (n+d) q ∧ Speed A T f q:=by
  induction h with
  | lit c=>exact ⟨_,.const 0,fun _ _ _ _ _=>Turn.fixed _ _ _⟩
  | @step n f g a m ih=>
    obtain ⟨u,h,k⟩:=ih
    obtain ⟨w,l,c⟩:=p g m
    have q:Crop ys (n+1+d) (fun z=>u z*g z):=(h.step (v m)).more (by omega)
    exact ⟨_,q.plus (((a.weaken v).prod l).more (by omega)),
      fun x t b m j=>(k x t b m j).prod (c x t b m j) m⟩
  | sub _ _ ih im=>
    obtain ⟨a,p,h⟩:=ih;obtain ⟨b,q,l⟩:=im
    exact ⟨_,p.sub q,fun x s u t e=>(h x s u t e).sub (l x s u t e)⟩
  | more _ l ih=>
    obtain ⟨a,p,h⟩:=ih
    exact ⟨a,p.more (Nat.add_le_add_right l _),h⟩

end
end Array101.Meadow
#print axioms Array101.Meadow.Crop.drive