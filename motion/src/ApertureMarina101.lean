import ApertureInstrument101
/- Finite extension costs over a changing coefficient field. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Meridian

def Budget (S T:K→Prop) (n:Nat):Prop :=
  ∃b:List K,b.length≤n ∧ Below T (Span S b)

theorem Budget.more (h:Budget S T n) (e:n≤m) : Budget S T m := by
  obtain ⟨b,hl,q⟩:=h
  exact ⟨b,Nat.le_trans hl e,q⟩

theorem Budget.thin (h:Budget S T n) (e:Below U T) : Budget S U n := by
  obtain ⟨b,hl,q⟩:=h
  exact ⟨b,hl,fun _ a=>q (e a)⟩

theorem Budget.self (S:K→Prop) : Budget S S 1 :=
  ⟨[1],by simp,fun _ h=>by simpa only [Semiring.mul_one] using
    (Span.smul h (Span.use (by simp : (1:K)∈[1])))⟩

theorem Budget.tower (h:Budget S T n) (t:Base T) (g:Budget T U m) : Budget S U (n*m) := by
  obtain ⟨b,bl,bh⟩:=h
  obtain ⟨q,ql,qh⟩:=g
  refine ⟨times b q,by rw [times_size];exact Nat.mul_le_mul bl ql,?_⟩
  intro x hx
  suffices claim : ∀y,Span T q y → ∀c,T c → Span S (times b q) (c*y) by
    simpa only [Semiring.one_mul] using claim x (qh hx) 1 t.one
  intro z hz
  induction hz with
  | zero => intro c _;rw [Semiring.mul_zero];exact .zero
  | use a => intro c hc;exact (bh hc).prod (.use a)
  | @sub v w _ _ i j =>
    intro c hc
    rw [show c*(v-w)=c*v-c*w by grind];exact .sub (i c hc) (j c hc)
  | smul h _ j =>
    intro c hc
    rw [←Semiring.mul_assoc]
    exact j _ (t.mul hc h)

theorem Budget.pow (s:Base S) (h:Span S (powers x n) (x^n)) :
    Budget S (Gen S [x]) n := by
  have fs:=field_span s h
  have sub : Below S (Span S (powers x n)) := by
    intro u a
    simpa only [Semiring.mul_one] using Span.smul a fs.one
  refine ⟨powers x n,?_,Gen.into fs sub ?_⟩
  · suffices (powers x n).length=n by omega
    clear fs sub h
    induction n with
    | zero=>rfl
    | succ n ih=>simp [powers,ih]
  intro u hu
  rw [List.mem_singleton.mp hu]
  simpa only [Semiring.one_mul] using pow_closed h fs.one

theorem Budget.pair (h:Budget S (Gen S [x]) n)
    (j:Span S (powers y m) (y^m)) : Budget S (Gen S [x,y]) (n*m) := by
  have a:=Gen.base S [x]
  have b:=h.tower a (Budget.pow a ((Gen.sub S [x]).jump j))
  rwa [adjoin] at b

theorem joint_mixed (t:Base T) (u:Base U) (b:List K)
    (r:Below U (Span T b)) : Base (mixedSpan T U) := by
  have bound : Below (mixedSpan T U) (Span T b) := by
    rintro w ⟨l,p,d⟩
    exact Drift.transfer d (fun y h=>r (p y h))
  have scalar : ∀x y,T x→mixedSpan T U y→mixedSpan T U (x*y) := by
    rintro x y a ⟨l,p,d⟩
    exact ⟨l,p,.smul a d⟩
  refine ⟨mixed_entry _ u.zero,mixed_entry _ u.one,fun h i=>mixed_sub h i,
    fun h i=>mixed_product u h i,?_⟩
  intro v hv vn
  have all (i:Nat) : mixedSpan T U (v^i) := by
    induction i with
    | zero=>rw [Semiring.pow_zero];exact mixed_entry _ u.one
    | succ i ih=>rw [Semiring.pow_succ];exact mixed_product u ih hv
  obtain ⟨j,w⟩:=dependence t b (fun i=>bound (all i))
  have fs:=field_span t w
  have vv:Span T (powers v j) v := by simpa only [Semiring.one_mul] using pow_closed w fs.one
  suffices stay:Below (Span T (powers v j)) (mixedSpan T U) from stay (fs.inv vv vn)
  intro z hz
  induction hz with
  | zero=>exact mixed_entry _ u.zero
  | use h=>obtain ⟨k,_,rfl⟩:=powers_in.mp h;exact all k
  | sub _ _ p q=>exact mixed_sub p q
  | smul a _ p=>exact scalar _ _ a p

theorem join_bound (t:Base T) (b:List K) (r:Below (Gen S l) (Span T b)) :
    Budget T (Gen T l) b.length := by
  have h:=Gen.base S l
  have m:=joint_mixed t h b r
  have j:Below T (mixedSpan T (Gen S l)) := by
    intro v p
    exact ⟨[1],by simpa using h.one,by simpa only [Semiring.mul_one] using
      (Span.smul p (.use (by simp):Span T [1] 1))⟩
  have k:=Gen.into m j (fun z (a:z∈l)=>mixed_entry T (Gen.has S a))
  refine ⟨b,Nat.le_refl _,?_⟩
  intro y hy
  obtain ⟨a,f,d⟩:=k hy
  exact Drift.transfer d (fun z e=>r (f _ e))

theorem Budget.rise (h:Budget S (Gen S l) n) (t:Base T) (e:Below S T) :
    Budget T (Gen T l) n := by
  obtain ⟨b,i,r⟩:=h
  exact (join_bound (S:=S) t b (fun _ a=>e.jump (r a))).more i

theorem Budget.drop (h:Budget S (Gen S l) n) (s:Base S) (t:Base T) (e:Below S T)
    (a:Gen S l x) (same:T x) (out:¬S x) :
    ∃m,m<n ∧ Budget T (Gen T l) m := by
  obtain ⟨b,i,r⟩:=h
  have k:Span S (b++[]) 1 := by simpa using r (Gen.base S l).one
  obtain ⟨c,u,f⟩:=exchange s k (fun d=>by have:=span_empty d;grind)
  have g:Below (Gen S l) (Span S (c++[1])) :=
    fun _ o=>Drift.transfer (by simpa using r o) f
  obtain ⟨d,v,p⟩:=exchange s (g a) (fun h=>out (flat s (by simpa using s.one) h (fun _ a=>a)))
  have del : ∀z∈d++[x,1],Span T (d++[1]) z := by
    intro z hz
    rcases List.mem_append.mp hz with m|h'
    · exact .use (List.mem_append_left _ m)
    rcases List.mem_cons.mp h' with rfl|m
    · simpa only [Semiring.mul_one] using Span.smul same
        (.use (List.mem_append_right d (by simp)):Span T (d++[1]) 1)
    exact .use (List.mem_append_right _ m)
  have b':Below (Gen S l) (Span T (d++[1])) := by
    intro w hw
    exact Drift.transfer (e.jump (Drift.transfer (g hw) p)) del
  exact ⟨_,by rw [List.length_append,List.length_cons,List.length_nil];omega,
    join_bound t (d++[1]) b'⟩

theorem least_budget (S:K→Prop) (l:List K) (q:Nat) :
    ∃d,d≤q+1 ∧ (d≤q → Budget S (Gen S l) d) ∧ ∀n,Budget S (Gen S l) n → d≤n := by
  induction q with
  | zero=>
    by_cases h:Budget S (Gen S l) 0
    · exact ⟨0,by omega,fun _=>h,fun _ _=>Nat.zero_le _⟩
    refine ⟨1,by omega,by omega,?_⟩
    intro n v
    have m:n≠0:=by rintro rfl;exact h v
    omega
  | succ q ih=>
    obtain ⟨d,b,h,p⟩:=ih
    by_cases g:Budget S (Gen S l) (q+1)
    · exact ⟨d,by omega,fun _=>by
        by_cases z:d≤q
        · exact h z
        · rwa [show d=q+1 by omega],p⟩
    refine ⟨q+2,by omega,by omega,?_⟩
    intro n v
    have m:¬n≤q+1:=fun a=>g (v.more a)
    omega

def tariff (S:K→Prop) (l:List K) (q:Nat):Nat := choose (least_budget S l q)

theorem tariff_cap (S:K→Prop) (l:List K) (q:Nat) :
    tariff S l q ≤ q+1 := (choose_spec (least_budget S l q)).1

theorem tariff_buy (h:tariff S l k ≤ k) :
    Budget S (Gen S l) (tariff S l k) := (choose_spec (least_budget S l k)).2.1 h

theorem tariff_le (k:Nat) (h:Budget S (Gen S l) n) : tariff S l k ≤ n :=
  (choose_spec (least_budget S l k)).2.2 _ h

theorem tariff_dec (t:Base T) (e:Below S T) (l:List K) (k:Nat) :
    tariff T l k ≤ tariff S l k := by
  by_cases h:tariff S l k ≤ k
  · exact tariff_le k ((tariff_buy h).rise t e)
  have:=tariff_cap T l k
  omega

theorem tariff_cut (s:Base S) (t:Base T) (e:Below S T)
    (h:Budget S (Gen S l) k) (a:Gen S l x) (same:T x) (out:¬S x) :
    tariff T l k < tariff S l k := by
  obtain ⟨m,r,v⟩:=(tariff_buy (tariff_le k h)).drop s t e a same out
  exact Nat.lt_of_le_of_lt (tariff_le k v) r

end
end Aperture101.Motion
