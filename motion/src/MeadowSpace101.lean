import MeadowTask101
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


/-- Degree at most n in a finite list of functions, on an arbitrary domain. -/
inductive Crop (xs:List (E→K)) : Nat→(E→K)→Prop
  | lit (c:K) : Crop xs 0 (fun _=>c)
  | step {n:Nat} {f g:E→K} : Crop xs n f → g∈xs → Crop xs (n+1) (fun x=>f x*g x)
  | sub {n:Nat} {f g:E→K} : Crop xs n f → Crop xs n g → Crop xs n (fun x=>f x-g x)
  | more {n m:Nat} {f:E→K} : Crop xs n f → n≤m → Crop xs m f

theorem Crop.plus (h:Crop xs n f) (p:Crop xs n g):Crop xs n (fun x=>f x+g x):=by
  have a:=h.sub (((Crop.lit 0).more (Nat.zero_le n)).sub p)
  simpa only [show (fun x=>f x-(0-g x))=(fun x=>f x+g x) by funext;grind] using a

theorem Crop.const (c:K):Crop xs n (fun _=>c):=(Crop.lit c).more (Nat.zero_le _)

theorem Crop.coord (g:f∈xs):Crop xs 1 f:=by
  have t:Crop xs 1 (fun x=>1*f x):=(Crop.lit 1).step g
  simpa only [Semiring.one_mul] using t

theorem Crop.scale (h:Crop xs n f) (c:K):Crop xs n (fun x=>f x*c):=by
  induction h with
  | lit a=>exact Crop.lit _
  | @step n f g _ p ih=>
    rw [show (fun x=>f x*g x*c)=(fun x=>f x*c*g x) by funext;grind]
    exact ih.step p
  | @sub n f g _ _ ih im=>
    rw [show (fun x=> (f x-g x)*c)=(fun x=>f x*c-g x*c) by funext;grind]
    exact ih.sub im
  | more _ p ih=>exact ih.more p

theorem Crop.prod (h:Crop xs n f) (g:Crop xs m u):Crop xs (n+m) (fun x=>f x*u x):=by
  induction g with
  | lit c=>exact h.scale c
  | step _ p ih=>
    simp only [← Nat.add_assoc,← Semiring.mul_assoc]
    exact ih.step p
  | @sub n u v _ _ ih im=>
    rw [show (fun x=>f x*(u x-v x))=(fun x=>f x*u x-f x*v x) by funext;grind]
    exact ih.sub im
  | more _ p ih=>exact ih.more (Nat.add_le_add_left p _)

theorem Crop.pow (h:Crop xs n f) (m:Nat):Crop xs (m*n) (fun x=>f x^m):=by
  induction m with
  | zero=>simp only [Semiring.pow_zero];exact Crop.const _
  | succ m ih=>simp only [Nat.succ_mul,Semiring.pow_succ];exact ih.prod h

theorem Crop.weaken (h:Crop xs n f) (u:xs⊆ys):Crop ys n f:=by
  induction h with
  | lit _=>exact .lit _
  | step _ q ih=>exact ih.step (u q)
  | sub _ _ ih im=>exact ih.sub im
  | more _ p ih=>exact ih.more p

theorem Crop.pull (h:Crop xs n f) (w:V→E):
    Crop (xs.map (fun u x=>u (w x))) n (fun x=>f (w x)):=by
  induction h with
  | lit _=>exact .lit _
  | step _ q ih=>exact ih.step (List.mem_map.mpr ⟨_,q,rfl⟩)
  | sub _ _ ih im=>exact ih.sub im
  | more _ p ih=>exact ih.more p

inductive Hull (xs:List (E→K)) : (E→K)→Prop
  | zero : Hull xs (fun _=>0)
  | mem {f:E→K} : f∈xs→Hull xs f
  | sub {f g:E→K} : Hull xs f → Hull xs g → Hull xs (fun x=>f x-g x)
  | scale {f:E→K} : Hull xs f → (c:K) → Hull xs (fun x=>f x*c)

theorem Hull.transform (h:Hull xs f) {a:E→K} (q:∀x∈xs,Hull ys (fun i=>x i*a i)):
    Hull ys (fun i=>f i*a i):=by
  induction h with
  | zero=>simp only [Semiring.zero_mul];exact .zero
  | mem m=>exact q _ m
  | @sub f g _ _ ih im=>
    rw [show (fun x=>(f x-g x)*a x)=(fun x=>f x*a x-g x*a x) by funext;grind]
    exact ih.sub im
  | @scale f _ c ih=>
    rw [show (fun x=>f x*c*a x)=(fun x=>f x*a x*c) by funext;grind]
    exact ih.scale c

def slots (xs:List (E→K)) (i:Nat):E→K :=
  if h:i<xs.length then xs[i] else fun _=>0

theorem Hull.expand (h:Hull xs f):
    ∃g:Nat→K,∀i,Spur.dot (List.range xs.length) g (fun r=>slots xs r i)=f i:=by
  have z (l:List Nat) (g:Nat→K) (i:E) (h:∀r∈l,g r=0):
      Spur.dot l g (fun r=>slots xs r i)=0:=by
    induction l with
    | nil=>rfl
    | cons b l ih=>
      rw [Spur.dot,h b (by simp),ih (by intro r p;exact h _ (by simp [p]))]
      grind
  induction h with
  | zero=>exact ⟨fun _=>0,fun i=>z _ _ i (by simp)⟩
  | @mem f h=>
    obtain ⟨t,u,e⟩:=List.mem_iff_getElem.mp h
    let g:=fun k:Nat=>if k=t then (1:K) else 0
    refine ⟨g,fun i=>?_⟩
    obtain ⟨l,r,a⟩:=List.append_of_mem (List.mem_range.mpr u)
    have d:=List.nodup_range (n:=xs.length)
    rw [a,List.nodup_append] at d
    have f₁:t∉l:=fun p=>d.2.2 t p t (List.mem_cons_self ..) rfl
    have f₂:t∉r:=(List.nodup_cons.mp d.2.1).1
    rw [a,Spur.dot_add,Spur.dot,z l g i (by intro k m;exact if_neg (fun eq:k=t=>f₁ (eq ▸ m))),
      z r g i (by intro k m;exact if_neg (fun eq:k=t=>f₂ (eq ▸ m)))]
    simp [g,slots,u,e];grind
  | sub _ _ ih im=>
    obtain ⟨g,h⟩:=ih; obtain ⟨u,v⟩:=im
    exact ⟨fun i=>g i-1*u i,fun i=>by rw [Spur.mix,h,v];grind⟩
  | scale _ c ih=>
    obtain ⟨g,h⟩:=ih
    refine ⟨fun i=>0-(0-c)*g i,fun i=>?_⟩
    rw [Spur.mix,h,z _ (fun _=>0) i (by simp)]
    grind

end
end Array101.Meadow
#print axioms Array101.Meadow.Hull.expand