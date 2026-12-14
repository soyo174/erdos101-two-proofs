import ApertureAll101
/- Compressed coordinate fields from actual iterated line constructions. -/
namespace Aperture101.Trace.Cascade
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]
open CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
variable {s k v F : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {S : K → Prop} {l : List K} {e f : Quad V} {i : V} {d : Nat}
open Cofactor
theorem narrow (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sub : F ⊆ s) (pi : Pins s (pencil t) (normal x Z) F)
    (B : Base S) (a : ∀ i∈s, Made S (controls k x y) x y d i) (fix : ∀ i∈F, S (x i) ∧ S (y i)) :
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (x j) ∧ U (y j)) ∧
    ∃ b : List K, b.length=(2*s.length*((s.length+1)*d)+1)^(2*k.length) ∧ ∀ z, U z → Span S b z := by
  have dg : Resolves (columns s) (fun j i => (Bi.diagonal S).m (coeff S t F x Z j i)) := by
    rw [selected]
    exact matrix g.nv sub pi
  have htin : ∀ z∈1::s.map x, Tin S (controls k x y) d z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨1,by grind,.use (crate_one _ _),by rw [Semiring.one_mul];exact .use (crate_one _ _)⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (a i hi).1
  obtain ⟨U,u,v,w,b,h,k⟩ := Mix.squeezed _ B htin (column_nd g.nv) (arg x y) dg
    (fun j _ => written g j) (kr g sh fix)
  refine ⟨U,u,v,fun i m => ⟨w (i,false) ((column_mem _).mpr m),w (i,true) ((column_mem _).mpr m)⟩,
    b,?_,k⟩
  simpa only [column_len,List.length_cons,List.length_map,control_size] using h


def ChildField (s : List V) (t : List (Quad V)) (x y : V → K) (Z : Quad V → K×K)
    (F k : List V) (d : Nat) :=
  ∀ S : K → Prop, Base S → (∀ i∈F, S (x i) ∧ S (y i)) →
    ∃ U : K→Prop, Base U ∧ (∀ z, S z → U z) ∧ (∀ j∈s, U (x j) ∧ U (y j)) ∧
      (∀ e∈t, U (Z e).1 ∧ U (Z e).2) ∧
      ∃ b : List K, b.length=(2*s.length*((s.length+1)*d)+1)^(2*k.length) ∧ ∀ z, U z → Span S b z

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem compressed (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sub : F ⊆ s) (pi : Pins s (pencil t) (normal x Z) F) (sep : Gap Net.dots t x)
    (a : ∀ S : K→Prop, ∀ i∈s, Made S (controls k x y) x y d i) :
    ChildField s t x y Z F k d := by
  intro S B fix
  obtain ⟨U,u,b,p,k⟩ := narrow g sh sub pi B (a S) fix
  refine ⟨U,u,b,p,?_,k⟩
  intro e he
  have a : attends e e.a := by simp [attends]
  have c : attends e e.b := by simp [attends]
  obtain ⟨x₁,y₁⟩ := p _ (incident_mem g he a)
  obtain ⟨x₂,y₂⟩ := p _ (incident_mem g he c)
  have m := (order sep he).1
  have nz : x e.b - x e.a ≠ 0 := by grind
  have k₁ := sh e he e.a a
  have k₂ := sh e he e.b c
  have slope : U (Z e).1 := by
    have sym := u.mul (u.sub y₂ y₁) (u.inv (u.sub x₂ x₁) nz)
    rwa [show (y e.b-y e.a)*(x e.b-x e.a)⁻¹=(Z e).1 by grind] at sym
  have res := u.sub y₁ (u.mul slope x₁)
  rw [show y e.a-(Z e).1*x e.a=(Z e).2 by grind] at res
  exact ⟨slope,res⟩




theorem join (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x)
    (prior : ∀ j ∈ k, Made S l x y d j) (full : Radar.Ready t k i) :
    Made S l x y (30*d) i := by
  obtain ⟨e,he,f,hf,ne,act⟩ := full
  have step q (hq : q∈pencil t i) (rq : q=e ∨ q=f) :
      q∈t ∧ attends q i ∧ Tin S l (4*d) (Z q).1 ∧ Tin S l (6*d) (Z q).2 := by
    obtain ⟨m,hi⟩ := Net.mem.mp hq
    obtain ⟨a,u,b,v,ab,h1,h2⟩ := act q rq
    have rank := order sep m
    have nz : x a ≠ x b := by
      unfold attends at h1 h2;grind
    obtain ⟨p,p'⟩ := prior _ u
    obtain ⟨c,c'⟩ := prior _ v
    exact ⟨m,hi,coords p c p' c' _ _ nz (sh q m a h1) (sh q m b h2)⟩
  obtain ⟨m,hi,s1,b1⟩ := step e he (.inl rfl)
  obtain ⟨w,h',s2,b2⟩ := step f hf (.inr rfl)
  have neq : (Z e).1-(Z f).1 ≠ 0 :=
    fun h => ne (equal_gradient g sh m w hi h' (by grind))
  have p := sh e m i hi
  have q := sh f w i h'
  have xx := (b2.sub b1).mul ((s1.sub s2).inv neq)
  rw [show ((Z f).2-(Z e).2)*((Z e).1-(Z f).1)⁻¹=x i by grind,
      show 6*d+6*d+(4*d+4*d)=20*d by omega] at xx
  have yy := (s1.mul xx).add b1
  rw [←p,show 4*d+20*d+6*d=30*d by omega] at yy
  exact ⟨xx.bump (by omega),yy⟩


theorem control (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) (S : K→Prop) {m : Nat} (b : Radar.Built t k m i) :
    Made S (controls k x y) x y (30^m) i := by
  induction b with
  | @seed m i hi =>
    have n : 1≤30^m := Nat.pow_pos (by decide)
    exact ⟨(Tin.var (List.mem_append.mpr (.inl (List.mem_map_of_mem hi)))).bump n,
      (Tin.var (List.mem_append.mpr (.inr (List.mem_map_of_mem hi)))).bump n⟩
  | @step m i W h _ ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    exact join g sh sep ih h


/-- The number p is logarithmic in n, the third exponent linear in p. The
    auxiliary labels k need not belong to the ground field. -/
def chart (B n p : Nat) (s k F : List V) (t : List (Quad V)) (x y : V→K)
    (Z : Quad V→K×K) :=
  2^p ≤ 2*n ∧ k⊆s ∧ k.length≤Radar.units (8*B)+Radar.purse (Radar.units (8*B)) p ∧
  (∀i∈s, Radar.Built t k (p+1) i) ∧ ChildField s t x y Z F k (30^(p+1))

theorem qpoly {E : Type} (cp : Supremum K) (h : Net.Inputs V E K) :
    ∃ B A : Nat, 0<B ∧ 0<A ∧ ∀ m:Nat, ∃ n:Nat, ∃ r : List V, ∃ u : List (Quad V),
    ∃ F:List V, ∃ x y:V→K, ∃ Z : Quad V→K×K,
      m ≤ n ∧ r.length ≤ n ∧ n^2 ≤ 2*B*u.length ∧
      FrameGraph r u (point x y) ∧ ThinLines r (point x y) ∧
      Net.Shines u x y Z ∧ Gap Net.dots u x ∧ (∀ i∈r, Box (A:K) (x i)) ∧
      (∀ i ∈ r, 2*(n/(4*B)) ≤ (pencil u i).length) ∧
      F ⊆ r ∧ F.length ≤ 4096*B ∧ Pins r (pencil u) (normal x Z) F ∧ ∃ p:Nat,∃ k:List V, chart B n p r k F u x y Z := by
  obtain ⟨B,A,b,a,step⟩ := from_inputs cp h
  refine ⟨B,A,b,a,?_⟩
  intro m
  obtain ⟨n,r,u,T,x₀,y₀,Z₀,ms,nr,big,g,thin,sh,sep,box,dep,sub,lim,pin,_⟩ :=
    step (m+16*B)

  have np : 0<n := by omega
  obtain ⟨dp,dn,_⟩ := Variation.ratio (B:=B) (q:=u.length*2) (g:=u.length*2)
    b (by omega : 4*B ≤ n) (by rw [Nat.mul_comm u.length,←Nat.mul_assoc,Nat.mul_comm B 2];exact big)
    (by omega)
  have rich : 2≤n/(4*B) := by
    have w := Nat.mod_add_div n (4*B)
    have r := Nat.mod_lt n (show 0<4*B by omega)
    by_cases sm : n/(4*B)=1
    · rw [sm,Nat.mul_one] at w;omega
    · omega
  obtain ⟨p,h,k,ks,mny,build⟩ := Radar.rulers g thin sh sep nr np
    (show 0<8*B by omega) rich dn dep
  have press := compressed (k:=k) g sh sub pin sep
    (fun S i hi=>control g sh sep S (build i hi))
  exact ⟨n,r,u,T,x₀,y₀,Z₀,by omega,nr,big,g,thin,sh,sep,box,dep,sub,lim,pin,
    p,k,h,ks,mny,build,press⟩

end
end Aperture101.Trace.Cascade
