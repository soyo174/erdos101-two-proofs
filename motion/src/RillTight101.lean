import RillCell101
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

theorem shrink (i:l.Sublist t) (ds:s.Nodup) (h:near s t a b x y w k e) :
    near s l a b x y w k e :=by
  refine Nat.le_trans ?_ h
  refine (ds.sublist List.filter_sublist).length_le_of_subset ?_
  intro o j
  obtain ⟨g,q,r,p⟩:=select_in j
  exact selected.mpr ⟨g,q,i.subset r,p⟩

def burst (s:List V) (t:List E) (a b c j:E→V) (x y:V→K) (w:E→K×K) (d m:Nat) :=
  ∀e∈t,cap s t a x y w (w e)≤toll (span d)*m ∧ cap s t b x y w (w e)≤toll (span d)*m ∧
    cap s t c x y w (w e)≤toll (span d)*m ∧ cap s t j x y w (w e)≤toll (span d)*m


def intake (d:Nat):=(rent d)^2*peak d

def bundle (d:Nat):=(4*toll (span d))^2*intake d

theorem Track.sealed (G:Track s t a b c j x y w d m) (sp:0<s.length) :
    ∃l:List E,l.Sublist t ∧ m^2≤intake d*l.length ∧
      ∃i∈l,∀e∈l,sky x y (a e)=sky x y (a i) ∧ sky x y (b e)=sky x y (b i) := by
  let L:=box (cols t a (sky x y)) (cols t b (sky x y))
  let P:=fun o:(K×K)×(K×K)=>fun e=>sky x y (a e)=o.1 ∧ sky x y (b e)=o.2
  have cost:L.length*m^2≤(rent d)^2*s.length^2:=by
    unfold L
    rw [box_length,←Nat.mul_pow]
    exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans
      (Nat.mul_le_mul G.one.thin G.two.thin) (Nat.le_of_eq (by grind)))
  have cov:∀e∈t,True→∃i∈L,P i e:=fun e h _ =>
    ⟨(sky x y (a e),sky x y (b e)),mem_box.mpr ⟨bank_in.mpr ⟨_,h,rfl⟩,bank_in.mpr ⟨_,h,rfl⟩⟩,rfl,rfl⟩
  have pos:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos sp sp) G.den)
  have c:count t (fun _=>True)=t.length:=by simp [count]
  obtain ⟨p,_,r⟩:=Abel.witness cov (by rwa [c])
  rw [c] at r
  let l:=select t (P p)
  have n:t.length≤L.length*l.length:=r
  have b:=Nat.le_trans G.den (Nat.mul_le_mul_left _ n)
  have tmp:=Nat.mul_le_mul_right (m^2) b
  have R:=Nat.mul_le_mul_left (peak d*l.length) cost
  have g:m^2≤intake d*l.length:=by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos sp sp)
    refine Nat.le_trans tmp (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans R (Nat.le_of_eq ?_)))
    · grind
    unfold intake
    grind
  obtain ⟨i,z⟩:=List.exists_mem_of_length_pos (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le pos n))
  have s:P p i:=(select_in z).2
  exact ⟨l,List.filter_sublist,g,i,z,fun e h=>⟨(select_in h).2.1.trans s.1.symm,
    (select_in h).2.2.trans s.2.symm⟩⟩

variable [Field K]
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem tight (dp:0<d) (ds:s.Nodup) (sp:0<s.length) (den:s.length*s.length≤d*t.length)
    (r:Ready s t a b c) (r':Ready s t a b j)
    (A:trace t a x y w) (B:trace t b x y w) (C:trace t c x y w) (J:trace t j x y w)
    (ab:wide t a b x) (bc:wide t b c x) (ac:wide t a c x)
    (bj:wide t b j x) (aj:wide t a j x)
    (sz:∀p,price (span d)*(block t w p).length≤s.length^2) :
    ∃u:List E,u.Sublist t ∧ ∃m,Track s u a b c j x y w d m ∧ burst s u a b c j x y w d m := by
  have kp:0<span d:=by unfold span; omega
  have turn {c:E→V} (r:Ready s t a b c) : Ready s t c b a :=
    ⟨r.nd,r.kc,r.kb,r.ka,fun _ h _ i u v=>r.bc _ h _ i v u,fun _ h _ i u v=>r.ac _ h _ i v u,
      fun _ h _ i u v=>r.ab _ h _ i v u⟩
  have p:=adjust kp ds sp r A B C ab bc ac sz
  have q:=adjust kp ds sp (turn r) C B A bc.turn ab.turn ac.turn sz
  have v:=adjust kp ds sp (turn r') J B A bj.turn ab.turn aj.turn sz
  obtain ⟨l,i,r₁,r₂⟩:=(p.join (q.join v)).keep den kp (Nat.le_refl _)

  have y' (e) (h:e∈l):tuned s l a b c j x y w (span d) e:=
    let v:=r₁ e h
    ⟨⟨shrink i ds v.1.1,shrink i ds v.1.2⟩,
     ⟨shrink i ds v.2.1.1,shrink i ds v.2.1.2⟩,
     ⟨shrink i ds v.2.2.1,shrink i ds v.2.2.2⟩⟩
  obtain ⟨u,sub,m,G⟩:=gather dp ds sp (r.cut i) (List.Sublist.refl l) y' r₂
  refine ⟨u,sub.trans i,m,G,?_⟩
  intro e h
  have z:=r₁ e (sub.subset h)
  have vb {a b:E→V} (q:near s t a b x y w (span d) e)
      (r:Level s u a (sky x y) (rent d) m):
      cap s u b x y w (w e)≤toll (span d)*m:=
    Nat.le_trans (shrink (sub.trans i) ds q) (Nat.mul_le_mul_left _ (r.high _ h))
  exact ⟨vb z.1.2 G.two,vb z.1.1 G.one,vb z.2.1.2 G.two,vb z.2.2.2 G.two⟩


end
end Array101.Rill
#print axioms Array101.Rill.tight

#print axioms Array101.Rill.Track.sealed
