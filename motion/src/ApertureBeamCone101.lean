import ApertureBeaconGather101
/- A proper nonunital cone and its polynomial enlargement. No valuation extension theorem is imported. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
namespace Extension
variable {O I J W:K→Prop}


structure Cone (O I:K→Prop) : Prop where
  zero:I 0
  forbids:¬I 1
  add:∀{x y},I x→I y→I (x+y)
  mul:∀{x y},I x→I y→I (x*y)
  act:∀{x y},O x→I y→I (x*y)

def Layer (I:K→Prop) (z:K):Nat→K→Prop
  | 0=>I
  | n+1=>fun y=>∃a b:K,I a ∧ Layer I z n b ∧ y=a+z*b

def Expand (I:K→Prop) (z:K) (x:K) := ∃n:Nat,Layer I z n x

theorem Layer.hold (b:Cone O I) (h:I x) (z:K) (n:Nat) : Layer I z n x:=by
  induction n generalizing x with
  | zero=>exact h
  | succ n ih=>exact ⟨_,_,h,ih b.zero,by grind only⟩

theorem Layer.more (b:Cone O I) (h:Layer I z n x) : Layer I z (n+1) x:=by
  induction n generalizing x with
  | zero=>exact hold b h _ _
  | succ n ih=>
    obtain ⟨x,y,m,r,v⟩:=h
    exact ⟨_,_,m,ih r,v⟩

theorem Layer.widen (b:Cone O I) (h:Layer I z n x) (v:n≤m) : Layer I z m x:=by
  induction v with
  | refl=>exact h
  | step _ ih=>exact more b ih

theorem Layer.plus (b:Cone O I) (h:Layer I z n x) (g:Layer I z n y) :
    Layer I z n (x+y):=by
  induction n generalizing x y with
  | zero=>exact b.add h g
  | succ n ih=>
    obtain ⟨p,q,m,r,w⟩:=h
    obtain ⟨u,v,i,j,k⟩:=g
    exact ⟨_,_,b.add m i,ih r j,by grind only⟩

theorem Layer.scale (h:Layer I z n x) {a:K} (v:∀y,I y→I (a*y)) : Layer I z n (a*x):=by
  induction n generalizing x with
  | zero=>exact v x h
  | succ n ih=>
    obtain ⟨p,q,m,r,w⟩:=h
    exact ⟨_,_,v _ m,ih r,by grind only⟩

theorem Expand.plus (b:Cone O I) (h:Expand I z x) (g:Expand I z y) : Expand I z (x+y):=by
  obtain ⟨k,p⟩:=h
  obtain ⟨m,q⟩:=g
  exact ⟨k+m,Layer.plus b (Layer.widen b p (by omega)) (Layer.widen b q (by omega))⟩

theorem Expand.scale (h:Expand I z x) {a:K} (v:∀y,I y→I (a*y)) : Expand I z (a*x):=by
  obtain ⟨k,p⟩:=h
  exact ⟨_,Layer.scale p v⟩

theorem Expand.up (b:Cone O I) (h:Expand I z x) : Expand I z (z*x):=by
  obtain ⟨k,p⟩:=h
  exact ⟨k+1,_,_,b.zero,p,by grind only⟩

theorem Expand.times (b:Cone O I) (h:Expand I z x) (g:Expand I z y) : Expand I z (x*y):=by
  obtain ⟨k,p⟩:=h
  induction k generalizing x with
  | zero=>exact g.scale (fun _ m=>b.mul p m)
  | succ k ih=>
    obtain ⟨a,r,c,d,e⟩:=p
    rw [e,Semiring.right_distrib,Semiring.mul_assoc]
    exact plus b (g.scale (fun _ m=>b.mul c m)) (up b (ih d))

theorem Cone.enlarge (b:Cone O I) (h:¬Expand I z 1):Cone O (Expand I z):=
  ⟨⟨0,b.zero⟩,h,fun p q=>Expand.plus b p q,fun p q=>Expand.times b p q,
    fun p q=>Expand.scale q (fun _ m=>b.act p m)⟩


theorem Layer.high (b:Cone O I) (n:Nat) (h:I a) : Layer I z n (z^n*a):=by
  induction n with
  | zero=>
    rw [Semiring.pow_zero,Semiring.one_mul]
    exact h
  | succ n ih=>
    refine ⟨_,_,b.zero,ih,?_⟩
    rw [Semiring.pow_succ];grind only

theorem Layer.reverse (b:Cone O I) (nz:z≠0) (h:Layer I z⁻¹ n x) : Layer I z n (z^n*x):=by
  induction n generalizing x with
  | zero=>exact high b 0 h
  | succ n ih=>
    obtain ⟨a,r,c,d,e⟩:=h
    have k:z^(n+1)*x=z^(n+1)*a+z^n*r:=by
      rw [Semiring.pow_succ]
      have :=Field.mul_inv_cancel nz
      grind only
    rw [k]
    exact plus b (high b _ c) (more b (ih d))

theorem Layer.top (h:Layer I z (n+1) x) :
    ∃a p:K,I a ∧ Layer I z n p ∧ x=p+z^(n+1)*a:=by
  induction n generalizing x with
  | zero=>
    obtain ⟨p,a,c,d,e⟩:=h
    exact ⟨a,p,d,c,by rw [Semiring.pow_succ,Semiring.pow_zero];grind only⟩
  | succ n ih=>
    obtain ⟨p,r,c,d,e⟩:=h
    obtain ⟨a,q,k,l,w⟩:=ih d
    exact ⟨a,p+z*q,k,⟨_,_,c,l,rfl⟩,by rw [Semiring.pow_succ z (n+1)];grind only⟩

theorem Layer.drop (b:Cone O I) (neg:O (0-1)) (nz:z≠0) (p:Layer I z (n+1) 1)
    (q:Layer I z⁻¹ (n+1) 1): Layer I z n 1:=by
  obtain ⟨a,p,h,k,v⟩:=top p
  obtain ⟨c,q,i,j,w⟩:=q
  have u:=b.act neg i
  have r:=plus b (plus b (hold b i z n) k)
    (plus b (k.scale (fun _ m=>b.mul u m))
      ((reverse b nz j).scale (fun _ m=>b.mul h m)))
  rw [Semiring.pow_succ] at v
  have eq:1=c+p+((0-1)*c*p+a*(z^n*q)):=by
    have e:q=z-z*c:=by
      have :=Field.mul_inv_cancel nz
      grind only
    grind only
  exact eq.symm ▸ r

theorem Layer.deny (b:Cone O I) (neg:O (0-1)) (nz:z≠0) (p:Layer I z n 1)
    (q:Layer I z⁻¹ n 1):False:=by
  induction n with
  | zero=>exact b.forbids p
  | succ n ih=>
    have r:(z⁻¹)⁻¹=z:=by grind
    exact ih (drop b neg nz p q) (drop b neg (by grind) q (by rw [r];exact p))

theorem Cone.either (b:Cone O I) (neg:O (0-1)) (nz:z≠0):
    ¬Expand I z 1 ∨ ¬Expand I z⁻¹ 1:=by
  by_cases p:Expand I z 1
  · right
    rintro ⟨n,q⟩
    obtain ⟨m,p⟩:=p
    exact Layer.deny (n:=m+n) b neg nz (Layer.widen b p (by omega)) (Layer.widen b q (by omega))
  exact .inl p
end Extension
end Beacon
end
end Aperture101.Motion
