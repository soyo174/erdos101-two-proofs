import MeadowSlice101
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


def tower (l:List (E→K)) (y:E→K) (b:Nat) :=
  (List.range b).flatMap fun j=>l.map fun f i=>f i*y i^j

theorem tower_length (l:List (E→K)) (y:E→K) (b:Nat):
    (tower l y b).length=b*l.length:=by
  induction b with
  | zero=>simp [tower]
  | succ b ih=>
    unfold tower at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [Nat.succ_mul]

def Pack (xs ys:List (E→K)) (n:Nat) (u:E→K):Prop:=
  ∀f,Crop xs n f→Hull ys (fun i=>f i*u i)

theorem Part.load {y:E→K} (p:Part xs y n b f) (l:Pack xs ys n u):
    Hull (tower ys y b) (fun i=>f i*u i):=by
  induction p with
  | @term j g r h=>
    rw [show (fun i=>g i*y i^j*u i)=(fun i=>g i*u i*y i^j) by funext;grind]
    apply (l _ h).transform
    intro w a
    exact .mem <| List.mem_flatMap.mpr ⟨_,List.mem_range.mpr r,List.mem_map.mpr ⟨_,a,rfl⟩⟩
  | @sub f g _ _ p q=>
    rw [show (fun i=>(f i-g i)*u i)=(fun i=>f i*u i-g i*u i) by funext;grind]
    exact p.sub q

theorem Crop.constant (p:Crop ([]:List (E→K)) n f):∃a:K,f=fun _=>a:=by
  induction p with
  | lit _=>exact ⟨_,rfl⟩
  | step _ q _=>simp at q
  | sub _ _ a b=>obtain ⟨c,rfl⟩:=a;obtain ⟨d,rfl⟩:=b;exact ⟨_,rfl⟩
  | more _ _ t=>exact t

theorem pack_full (xs:List (E→K)) (n:Nat):
    ∃l:List (E→K),l.length=(n+1)^xs.length ∧ Pack xs l n (fun _=>1):=by
  induction xs with
  | nil=>
    refine ⟨[fun _=>1],by simp,?_⟩
    intro f e
    obtain ⟨a,rfl⟩:=e.constant
    have p:Hull ([fun _:E=>(1:K)]) (fun _=>1):=.mem (by simp)
    simpa only [Semiring.one_mul,Semiring.mul_one] using p.scale a
  | cons y xs ih=>
    obtain ⟨l,rfl',q⟩:=ih
    refine ⟨tower l y (n+1),?_,fun f h=>h.unfoldOne.load q⟩
    rw [tower_length,rfl',List.length_cons,Nat.pow_succ,Nat.mul_comm]

def Bound (xs:List (E→K)) (y:E→K) (b d:Nat):Prop:=
  ∃j:Nat,0<j ∧ j≤b ∧ ∃u:E→K,(∀i,u i≠0) ∧ Crop xs d u ∧ Part xs y d j (fun i=>u i*y i^j)

theorem Part.include {y:E→K} (l:Part xs y n b f) (e:xs⊆ys):Part ys y n b f:=by
  induction l with
  | term h a=>exact .term h (a.weaken e)
  | sub _ _ a b=>exact .sub a b

theorem pack_light (xs ys:List (E→K)) (n:Nat) (a:∀y∈ys,Bound xs y b d):
    ∃l:List (E→K), l.length≤b^ys.length*(n*(d+1)^ys.length+1)^xs.length ∧
      ∃u:E→K,(∀i,u i≠0) ∧ Pack (ys++xs) l n u:=by
  induction ys generalizing n with
  | nil=>
    obtain ⟨l,t,e⟩:=pack_full xs n
    exact ⟨l,by simp [t],_,fun _=>by grind,e⟩
  | cons y ys ih=>
    obtain ⟨j,p,v,u,w,c,z⟩:=a y (by simp)
    obtain ⟨l,g,f,h,t⟩:=ih (n*(d+1)) (by intro x m;exact a x (by simp [m]))
    refine ⟨tower l y j,?_,fun i=>u i^n*f i,?_,?_⟩
    · rw [tower_length,List.length_cons,Nat.pow_succ,Nat.pow_succ (d+1),Nat.mul_comm (b^_),
        Nat.mul_comm ((d+1)^_),← Nat.mul_assoc n,Nat.mul_assoc b]
      exact Nat.mul_le_mul v g
    · intro i
      have z:u i^n≠0:=by
        clear g t
        induction n with
        | zero=>rw [Semiring.pow_zero];grind
        | succ n ih=>rw [Semiring.pow_succ];have :=w i;grind
      have := h i
      grind
    intro g m
    have q:xs⊆ys++xs:=by simp
    simp only [← Semiring.mul_assoc]
    exact (m.foldOne p (c.weaken q) (z.include q)).load t

theorem isolated (t:List E) (k:t.Nodup)
    (s:∀i∈t,∃f:E→K,Crop (ys++xs) n f ∧ f i≠0 ∧ ∀j∈t,j≠i→f j=0)
    (a:∀y∈ys,Bound xs y b d):
    t.length≤b^ys.length*(n*(d+1)^ys.length+1)^xs.length:=by
  obtain ⟨l,c,u,z,v⟩:=pack_light xs ys n a
  let r:=List.range l.length
  let F:=fun e i=>slots l i e
  have w:Spur.chain r F t:=by
    induction t with
    | nil=>trivial
    | cons i t ih=>
      obtain ⟨n,p⟩:=List.nodup_cons.mp k
      obtain ⟨f,h,g,j⟩:=s i (by simp)
      obtain ⟨q,e⟩:=(v _ h).expand
      refine ⟨ih p ?_,q,?_,?_⟩
      · intro m b
        obtain ⟨f,x,y,w⟩:=s m (by simp [b])
        exact ⟨f,x,y,fun r e=>w r (by simp [e])⟩
      · intro m b
        exact (e m).trans (by rw [j _ (by simp [b]) (by grind)];grind)
      have k:=z i
      rw [show Spur.dot r q (F i)=_ from e i]
      grind
  exact Nat.le_trans w.size (by simpa [r] using c)

end
end Array101.Meadow
#print axioms Array101.Meadow.isolated