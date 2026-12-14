import RillRay101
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
variable [Field K]
variable {z:K×K}
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

def limit (d M:Nat):=guard (rate d)*M

structure Group (t:List E) (a b c j:E→V) (deck:V→List V)
    (d m k:Nat) : Prop where
  mass:k*k≤8*d*t.length
  one:(bank t a).length≤m*k
  two:(bank t b).length≤m*k
  three:(bank t c).length≤m*k
  four:(bank t j).length≤m*k
  gather:∀e∈t,∀f∈t,j f∈deck (j e)

theorem pages (g:Track s t a b c j x y w d m) (sp:0<s.length) (dt:t.Nodup)
    (A:known s t a) (B:known s t b) (C:known s t c) (J:known s t j)
    (p:Plot t a b c j x y w) (aj:Sail.split t a j x) (bj:Sail.split t b j x)
    (fix:∀e∈t,x (j e)=X)
    (i:l.Sublist t) (h:t.length≤2*l.length) (kp:0<k) (mp:m≤M)
    (small:∀p,I*(block t w p).length≤s.length^2) (ip:k*k*(peak d*2)≤I) :
    ∃u:List E,u.Sublist l ∧ Group u a b c j (file t j y k) (rate d) (limit d M) k:=by
  obtain ⟨r,v,f,rn,q⟩:=g.sieve dt sp i h small ip
  let S:=stars t a b c x y X
  let T:=calendar t j y
  have frame:=Screen.image p.four p aj bj fix dt (v.trans i) f
  have den:(S.length+T.length)^2≤rate d*r.length:=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (stars_size t a b c x y X) T.length) _) q
  obtain ⟨z,u,o,y',view⟩:=crop frame den kp rn
  have e:=o.trans (v.trans i)
  let S':=narrow S k (rate d) z
  have w₁:S'.length*m≤limit d M*k:=Nat.le_trans
    (Nat.mul_le_mul (narrow_size kp frame.ns (rate d) z) mp) (Nat.le_of_eq (by unfold limit;grind))
  have w₂:k*m≤limit d M*k:=by
    have q:0<guard (rate d):=by unfold guard; omega
    unfold limit
    rw [Nat.mul_comm k m]
    exact Nat.mul_le_mul_right _ (Nat.le_trans mp (Nat.le_mul_of_pos_left M q))
  have cc (f) (hf:f∈u):y (j f)∈slot T k z.1:=view.pic.2.2 _ hf
  refine ⟨_,o.trans v,⟨y',Nat.le_trans (daylight A g.one e aj fix view.ua) w₁,
    Nat.le_trans (daylight B g.two e bj fix view.ub) w₁,
    Nat.le_trans (daylight C g.three e p.cj fix view.uc) w₁,?_,?_⟩⟩
  · obtain ⟨e',h'⟩:=List.exists_mem_of_length_pos
      (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos kp kp) y'))
    refine Nat.le_trans (bank_small (s:=file t j y k (j e')) ?_)
      (Nat.le_trans (file_size J g.four fix kp _) w₂)
    exact fun f hf=>bank_in.mpr ⟨_,picked.mpr ⟨e.subset hf,twins (cc _ h') (cc _ hf)⟩,rfl⟩
  exact fun _ h f hf=>bank_in.mpr ⟨_,picked.mpr ⟨e.subset hf,twins (cc _ h) (cc _ hf)⟩,rfl⟩

end
end Array101.Rill
#print axioms Array101.Rill.pages
