import RillPair101
namespace Array101.Rill
open Array101.Rail
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}

variable {z:K×K}

def toll (k:Nat) := k*(2*k^3)

def span (d:Nat) := 2*d*2700

def rent (d:Nat) := (toll (span d))^4

def peak (d:Nat) := 2*(2*d)*(2*(2*d))

def between (s:List V) (t:List E) (a b:E→V) (x y:V→K) (w:E→K×K) (k:Nat) (e:E) :=
  near s t a b x y w k e ∧ near s t b a x y w k e

theorem both (ds:s.Nodup) (h:e∈t) (q:between s t a b x y w k e) :
    Comparable s a b (sky x y) (sky x y) (toll k) e ∧
    Comparable s b a (sky x y) (sky x y) (toll k) e :=
  ⟨Nat.le_trans (cost_le ds h rfl) q.2,Nat.le_trans (cost_le ds h rfl) q.1⟩

def tuned (s:List V) (t:List E) (a b c j:E→V) (x y:V→K) (w:E→K×K) (k:Nat) (e:E) :=
  between s t a b x y w k e ∧ between s t c b x y w k e ∧ between s t j b x y w k e

structure Track (s:List V) (l:List E) (a b c j:E→V) (x y:V→K) (w:E→K×K) (d m:Nat) : Prop where
  mp:0<m
  den:s.length*s.length≤peak d*l.length
  one:Level s l a (sky x y) (rent d) m
  two:Level s l b (sky x y) (rent d) m
  three:Level s l c (sky x y) (rent d) m
  four:Level s l j (sky x y) (rent d) m
  limit:∀p,(block l w p).length ≤ (toll (span d)*m)^2

theorem gather (dp:0<d) (ds:s.Nodup) (sp:0<s.length) (r:Ready s t a b c)
    (i:l.Sublist t) (ok:∀e∈l,tuned s t a b c j x y w (span d) e)
    (den:s.length*s.length≤2*d*l.length) :
    ∃u:List E,u.Sublist t ∧ ∃m,Track s u a b c j x y w d m := by
  let k:=toll (span d)
  have op:0<span d:=by unfold span; omega
  have kp:0<k:=Nat.mul_pos op (Nat.mul_pos (by decide) (Nat.pow_pos op))
  obtain ⟨u,v,q,g,h,f⟩:=Foil.seat (r.cut i) den sp
  let m:=fiber s (sky x y) (a g)
  have mp:0<m:=List.length_pos_of_mem (picked.mpr ⟨r.ka _ (i.subset h),rfl⟩)
  have low (e:E) (he:e∈u):m≤ k*fiber s (sky x y) (b e) ∧ fiber s (sky x y) (b e)≤k*m:=by
    obtain ⟨t',h',d',z⟩:=f _ he
    have j:=both ds (i.subset h') (ok _ h').1
    unfold Comparable at j
    rw [d',z] at j
    exact j
  have lock {a:E→V} (g:∀e∈u,between s t a b x y w (span d) e):
      Level s u a (sky x y) (rent d) (k*k*m):=
    connect (fun e p=>both ds (i.subset (v.subset p)) (g _ p)) low (Nat.le_refl _)
  have A:=lock (a:=a) (fun e v' => (ok _ (v.subset v')).1)
  have B:Level s u b (sky x y) (rent d) (k*k*m):=connect
    (fun _ _=>⟨Nat.le_mul_of_pos_left _ kp,Nat.le_mul_of_pos_left _ kp⟩) low (Nat.le_refl _)
  refine ⟨u,v.trans i,_,⟨Nat.mul_pos (Nat.mul_pos kp kp) mp,q,A,B,
    lock (fun _ y' => (ok _ (v.subset y')).2.1),
    lock (fun _ y' => (ok _ (v.subset y')).2.2),?_⟩⟩
  intro p
  by_cases z:block u w p=[]
  · rw [z];exact Nat.zero_le _
  obtain ⟨e,p'⟩:=List.exists_mem_of_ne_nil _ z
  obtain ⟨a',b'⟩:=select_in p'
  have bu:(block u w p).length ≤ (block t w p).length:=by
    apply (r.nd.sublist (sub.trans (v.trans i))).length_le_of_subset
    intro f j'
    exact picked.mpr ⟨i.subset (v.subset (select_in j').1),(select_in j').2⟩
  obtain ⟨p₁,p₂⟩:=(ok _ (v.subset a')).1
  unfold near at p₁ p₂
  rw [b'] at p₁ p₂
  rw [Nat.pow_two]
  exact Nat.le_trans bu (Nat.le_trans (cover (x:=x) (y:=y) r.nd r.ka r.kb r.ab)
    (Nat.mul_le_mul (Nat.le_trans p₂ (Nat.mul_le_mul_left _ (B.high _ a')))
      (Nat.le_trans p₁ (Nat.mul_le_mul_left _ (A.high _ a')))))

variable [Field K]
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem adjust (kp:0<k) (ds:s.Nodup) (sp:0<s.length)
    (r:Ready s t a b c) (A:trace t a x y w) (B:trace t b x y w) (C:trace t c x y w)
    (ab:wide t a b x) (bc:wide t b c x) (ac:wide t a c x)
    (sz:∀p,price k*(block t w p).length≤s.length^2) :
    Trim k 900 s t (between s t a b x y w k) := by
  have g:Ready s t b a c:=⟨r.nd,r.kb,r.ka,r.kc,fun _ h _ p u v=>r.ab _ h _ p v u,r.bc,r.ac⟩
  exact (shave kp ds sp r A B C ab bc sz).join (shave kp ds sp g B A C ab.turn ac sz)

theorem tune (dp:0<d) (ds:s.Nodup) (sp:0<s.length) (den:s.length*s.length≤d*t.length)
    (r:Ready s t a b c) (r':Ready s t a b j)
    (A:trace t a x y w) (B:trace t b x y w) (C:trace t c x y w) (J:trace t j x y w)
    (ab:wide t a b x) (bc:wide t b c x) (ac:wide t a c x)
    (bj:wide t b j x) (aj:wide t a j x)
    (sz:∀p,price (span d)*(block t w p).length≤s.length^2) :
    ∃u:List E,u.Sublist t ∧ ∃m,Track s u a b c j x y w d m := by
  have kp:0<span d:=by unfold span; omega
  have turn {c:E→V} (r:Ready s t a b c) : Ready s t c b a :=
    ⟨r.nd,r.kc,r.kb,r.ka,fun _ h _ i u v=>r.bc _ h _ i v u,fun _ h _ i u v=>r.ac _ h _ i v u,
      fun _ h _ i u v=>r.ab _ h _ i v u⟩
  have p:=adjust kp ds sp r A B C ab bc ac sz
  have q:=adjust kp ds sp (turn r) C B A bc.turn ab.turn ac.turn sz
  have v:=adjust kp ds sp (turn r') J B A bj.turn ab.turn aj.turn sz
  obtain ⟨l,i,r₁,r₂⟩:=(p.join (q.join v)).keep den kp (Nat.le_refl _)
  exact gather dp ds sp r i r₁ r₂

end
end Array101.Rill
#print axioms Array101.Rill.tune
