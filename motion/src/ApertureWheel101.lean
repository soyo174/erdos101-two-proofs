import ApertureChordal101
/- Finite relative-error transfer through arbitrarily many cyclic rotations. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Net (dots Shines)
open Array101.Hol Array101.Hol.Physical
variable {s:List V} {x y:V→K} {Z:Quad V→K×K}
    {H R t a b c d u v w ε:K} {f₁ f₂ f₃:V→K}

variable {δ:K} {Q m:Nat}


def paid (d:K) (x f:V→K) := fun i=>pole d (x i)*f i

theorem Well.rescaled (h:Well s W x y Z R) (r:1≤R) (p:North x W R d)
    (v:0<δ) (eq:δ*(2*R+2+rr R)=ε)
    (lst:∀i,attends e i→i∈s) (z:held x f₁ f₂ f₃ δ e) :
    held (rise (rr R) d x) (paid d x f₁) (paid d x f₂) (paid d x f₃) ε e := by
  have hh:=rr_big r
  have ie:=lst _ (.inl rfl)
  have je:=lst _ (.inr (.inl rfl))
  have ke:=lst _ (.inr (.inr (.inl rfl)))
  have c:=h.nonzero p _ ke
  have cv:=z.1
  have b:=h.away p _ ke
  have am:=Burst.mag_nonneg (f₃ e.c)
  have hn:=OrderedRing.mul_nonneg (Std.le_of_lt v) am
  have pp:=OrderedRing.mul_pos v (show 0<2*R+2+rr R by grind)
  have mg : Net.rad (f₃ e.c) ≤ Net.rad (paid d x f₃ e.c) := by
    unfold paid
    rw [Burst.mag_mul]
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1≤Net.rad (pole d (x e.c)) by unfold Net.rad;grind) am
    grind
  have cmp:=OrderedRing.mul_le_mul_of_nonneg_left mg (show 0≤ε by grind)
  have all:=congrArg (fun v=>v*Net.rad (f₃ e.c)) eq
  have q:=OrderedRing.mul_nonneg (show 0≤rr R by grind) hn
  have w:=OrderedRing.mul_nonneg (show 0≤2*R+2 by grind) hn
  obtain ⟨_,t,u⟩:=z
  refine ⟨by unfold paid;grind,Box.widen ?_ cmp,Box.widen ?_ cmp⟩
  · have m:=p.bound.prod t
    unfold Box at m u ⊢
    unfold paid pole
    grind
  have a:= (show Box (rr R) (rr R) by unfold Box;grind).prod t
  have id (i:V) (is_:i∈s) (f:V→K) :
      rise (rr R) d x i * paid d x f i=rr R*f i := by
    have m : rise (rr R) d x i*pole d (x i)=rr R := Field.div_mul_cancel (h.nonzero p _ is_)
    unfold paid
    rw [←Semiring.mul_assoc,m]
  rw [id _ ie,id _ je,id _ ke]
  unfold Box at a ⊢
  grind

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem count_next (U:Quad V→Prop) (W:List (Quad V)) :
    count (W.map next) U=count W (fun e=>U (next e)) := by
  unfold count
  rw [List.filter_map,List.length_map]
  rfl

theorem Forbid.succ (h:Forbid V K k D Q) : Forbid V K (k+1) D Q := by
  obtain ⟨m,t,l⟩:=h
  refine ⟨m,t,?_⟩
  intro R r
  have u:=rr_big r
  obtain ⟨ε,p,b⟩:=l (rr R) u.1
  obtain ⟨δ,v,eq⟩:=scale_down (w:=2*R+2+rr R) (by grind) p
  refine ⟨δ,v,?_⟩
  intro s W x y Z sn dn h f₁ f₂ f₃
  have nz:W≠[] := by
    intro no
    rw [no,List.length_nil,Nat.mul_zero] at dn
    have u:=Nat.mul_pos (Nat.lt_of_lt_of_le t sn) (Nat.lt_of_lt_of_le t sn)
    omega
  obtain ⟨d,np⟩:=h.north nz
  have cost:= b sn (by simpa only [List.length_map] using dn) (h.rotates r np)
    (paid d x f₁) (paid d x f₂) (paid d x f₃)
  rw [count_next,List.length_map] at cost
  refine Nat.le_trans (Nat.mul_le_mul_left _ (count_mono _ ?_)) cost
  intro e i q
  have e' : ∀j,attends (roll (k+1) e) j→j∈s :=
    fun _ a=>incident_mem h.graph i ((roll_attends _ _ _).mp a)
  exact h.rescaled r np v eq e' q

theorem wheel (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K) (hd:0<D) (hq:0<Q) :
    ∀k:Nat,Forbid V K k D Q
  | 0=>straight cg bar cp hd hq
  | k+1=>(wheel cg bar cp hd hq k).succ
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem chair_count (h:FrameGraph s W (point x y)) :
    W.length≤s.length*s.length := by
  rw [←Net.prod_len]
  refine Net.fit (f:=fun e:Quad V=>(e.a,e.b)) h.nd
    (fun e a=>pair_in (h.g.vertices _ a).1 (h.g.vertices _ a).2.1) ?_
  intro e a f b g
  have m:(e.a,e.b)∈CapAD101.edges f := by rw [g]; exact List.mem_cons_self ..
  exact h.uq _ a _ b _ (List.mem_cons_self ..) m

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem seats (gr:FrameGraph s W (point x y)) (th:ThinLines s (point x y))
    (sh:Shines W x y Z) (gp:Gap dots W x) (bx:∀i∈s,Box R (x i)) :
    ∃s' : List V,s'.Sublist s ∧ W.length ≤ s'.length*s'.length ∧ Well s' W x y Z R := by
  let s':=part s fun i=>∃e∈W,attends e i
  have sl:s'.Sublist s := List.filter_sublist
  have b (e:Quad V) (m:e∈W) (i:V) (t:attends e i) : i∈s' :=
    mem.mpr ⟨incident_mem gr m t,e,m,t⟩
  have g:=gr.restrict sl (List.Sublist.refl W) fun e m=>
    ⟨b e m _ (.inl rfl),b e m _ (.inr (.inl rfl)),b e m _ (.inr (.inr (.inl rfl))),
      b e m _ (.inr (.inr (.inr rfl)))⟩
  exact ⟨s',sl,chair_count g,g,Burst.thin_down th sl,sh,gp,
    fun i t=>bx _ (sl.subset t),fun i t=>(mem.mp t).2⟩

theorem spinning (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (hd:0<D) (hq:0<Q) (k:Nat) :
    ∃m:Nat,0<m ∧ ∀R:K,1≤R→∃δ:K,0<δ∧
    ∀{s:List V} {W:List (Quad V)} {x y:V→K} {Z:Quad V→K×K},
      m≤s.length → s.length*s.length≤D*W.length →
      FrameGraph s W (point x y)→ThinLines s (point x y)→
      Shines W x y Z→Gap dots W x→ (∀i∈s,Box R (x i)) →
      ∀f g h:V→K,Q*count W (fun e=>held x f g h δ (roll k e))≤W.length := by
  obtain ⟨m,_,w⟩:=wheel cg bar cp hd hq k
  refine ⟨D*(m*m)+1,by omega,?_⟩
  intro R r
  obtain ⟨δ,p,l⟩:=w R r
  refine ⟨δ,p,?_⟩
  intro s W x y Z n d g t u a b
  obtain ⟨s',e,f,h⟩:=seats g t u a b
  have ap:m≤s'.length := by
    apply Nat.le_of_not_gt;intro no
    have z:=Nat.mul_le_mul_left D (Nat.le_trans f (Nat.mul_le_mul
      (Nat.le_of_lt no) (Nat.le_of_lt no)))
    have j:=Nat.le_mul_of_pos_right s.length (show 0<s.length by omega)
    omega
  exact l ap (Nat.le_trans (Nat.mul_le_mul e.length_le e.length_le) d) h
end
end Aperture101.Meridian
