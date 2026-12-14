import RailDyadic101
import BandAxes101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}

structure Latin (t : List E) (a b c : E→V) (u:V→K) : Prop where
  ab : ∀e∈t,∀f∈t,u (a e)=u (a f) → u (b e)=u (b f) → u (c e)=u (c f)
  ac : ∀e∈t,∀f∈t,u (a e)=u (a f) → u (c e)=u (c f) → u (b e)=u (b f)
  bc : ∀e∈t,∀f∈t,u (b e)=u (b f) → u (c e)=u (c f) → u (a e)=u (a f)

theorem Latin.cut (z:Latin t a b c u) (p:l.Sublist t) : Latin l a b c u :=
  ⟨fun _ i _ j => z.ab _ (p.subset i) _ (p.subset j),
   fun _ i _ j => z.ac _ (p.subset i) _ (p.subset j),
   fun _ i _ j => z.bc _ (p.subset i) _ (p.subset j)⟩

structure Ready (s:List V) (t:List E) (a b c:E→V) : Prop where
  nd : t.Nodup
  ka : known s t a
  kb : known s t b
  kc : known s t c
  ab : Clear t a b
  ac : Clear t a c
  bc : Clear t b c

theorem Ready.cut (z:Ready s t a b c) (p:l.Sublist t) : Ready s l a b c :=
  ⟨z.nd.sublist p,fun _ h=>z.ka _ (p.subset h),fun _ h=>z.kb _ (p.subset h),
   fun _ h=>z.kc _ (p.subset h),fun _ i _ j => z.ab _ (p.subset i) _ (p.subset j),
   fun _ i _ j => z.ac _ (p.subset i) _ (p.subset j),
   fun _ i _ j => z.bc _ (p.subset i) _ (p.subset j)⟩

theorem Ready.legs (z:Ready s t a b c) (g:Latin t a b c u) :
    Sides s t a b c u u ∧ Sides s t c b a u u := by
  refine ⟨⟨z.nd,z.ka,z.kb,z.kc,z.ab,z.ac,z.bc,?_⟩,⟨z.nd,z.kc,z.kb,z.ka,
    fun _ i _ j h k=>z.bc _ i _ j k h,fun _ i _ j h k=>z.ac _ i _ j k h,
    fun _ i _ j h k=>z.ab _ i _ j k h,?_⟩⟩
  · intro e he f hf h
    exact ⟨fun k => g.ac _ he _ hf k (congrArg u h),fun k => g.bc _ he _ hf k (congrArg u h)⟩
  intro e he f hf h
  exact ⟨g.ac _ he _ hf (congrArg u h),g.ab _ he _ hf (congrArg u h)⟩

structure Level (s:List V) (t:List E) (a:E→V) (u:V→K) (d m:Nat) : Prop where
  high : ∀e∈t, fiber s u (a e)≤m
  low : ∀e∈t, m≤d*fiber s u (a e)

theorem Level.cut (z:Level s t a u d m) (p:l.Sublist t) : Level s l a u d m :=
  ⟨fun _ e => z.high _ (p.subset e),fun _ e=>z.low _ (p.subset e)⟩

theorem Level.thin (z:Level s t a u d m) : (cols t a u).length*m≤d*s.length :=
  bins z.low

structure Aligned (s:List V) (t:List E) (a b c:E→V) (u:V→K) (d m:Nat) : Prop where
  one : Level s t a u d m
  two : Level s t b u d m
  three : Level s t c u d m

theorem Aligned.cut (z:Aligned s t a b c u d m) (p:l.Sublist t) : Aligned s l a b c u d m :=
  ⟨z.one.cut p,z.two.cut p,z.three.cut p⟩

def tax (d:Nat) := (8*d)^4+(8*d)^2

theorem fee (dp : 0<d) : 0<tax d := Nat.lt_of_lt_of_le
  (Nat.pow_pos (by omega : 0<8*d)) (Nat.le_add_right ..)

theorem connect (hs:∀e∈t, Comparable s a b u u k e ∧ Comparable s b a u u k e)
    (mid : ∀e∈t, m ≤ k*fiber s u (b e) ∧ fiber s u (b e)≤k*m)
    (j : k^4≤d) : Level s t a u d (k*k*m) := by
  constructor
  · intro e h
    rw [Nat.mul_assoc]
    exact Nat.le_trans (hs e h).1 (Nat.mul_le_mul_left _ (mid _ h).2)
  intro e h
  have w := Nat.le_trans (mid _ h).1 (Nat.mul_le_mul_left k (hs _ h).2)
  refine Nat.le_trans (Nat.mul_le_mul_left (k*k) w) ?_
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.mul_le_mul_right _ j)

theorem align (z:Ready s t a b c) (g:Latin t a b c u)
    (den:s.length^2≤d*t.length) (np:0<s.length) (dp:0<d) :
    ∃l:List E,l.Sublist t ∧ ∃m:Nat,0<m ∧ s.length^2≤tax d*l.length ∧
      Aligned s l a b c u (tax d) m := by
  obtain ⟨y,z'⟩ := z.legs g
  obtain ⟨T,sub,x,q⟩ := y.steady (d:=d) (by rwa [←Nat.pow_two])
  obtain ⟨L,h,y',q'⟩ := (z'.thin sub).steady x
  obtain ⟨U,v,w,i,hi,bk⟩ := star (y.thin (h.trans sub)) y' np
  let k := 8*d
  let j := fiber s u i
  have ip : 0<j := List.length_pos_of_mem (picked.mpr ⟨hi,rfl⟩)
  have kp : 0<k := by unfold k;omega
  have k4 : k^4≤tax d := Nat.le_add_right ..
  have low : 4*d≤k := by unfold k;omega
  have kk : 4*(2*d)=k := by unfold k;omega
  rw [kk] at q'
  have turn {a b:E→V} (e:E) (d : Comparable s a b u u (4*d) e) :
      Comparable s a b u u k e := Nat.le_trans d (Nat.mul_le_mul_right _ low)
  have md (e:E) (m:e∈U) : j≤k*fiber s u (b e) ∧ fiber s u (b e)≤k*j := by
    obtain ⟨f,n,l,r⟩ := bk _ m
    obtain ⟨A,B⟩ := q f (h.subset n)
    unfold Comparable at A B
    rw [l,r] at A B
    exact ⟨Nat.le_trans A (Nat.mul_le_mul_right _ low),Nat.le_trans B (Nat.mul_le_mul_right _ low)⟩
  refine ⟨_,v.trans (h.trans sub),_,Nat.mul_pos (Nat.mul_pos kp kp) ip,?_,
    connect (fun e p=> ⟨turn _ (q _ (h.subset (v.subset p))).1,turn _ (q _ (h.subset (v.subset p))).2⟩) md k4,
    connect (fun _ _ => ⟨Nat.le_mul_of_pos_left _ kp,Nat.le_mul_of_pos_left _ kp⟩) md k4,
    connect (fun e p => q' e (v.subset p)) md k4⟩
  rw [Nat.pow_two]
  exact Nat.le_trans w (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq (by grind))
    (show (8*d)^2≤tax d from Nat.le_add_left ..)))

end
end Array101.Sail
#print axioms Array101.Sail.align