import MeadowShaft101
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


abbrev Tile (I J K:Type):=(I→K) × (J→K)
def xSlot (i:I) (p:Tile I J K):K:=p.1 i
def ySlot (j:J) (p:Tile I J K):K:=p.2 j
def chain (l:List I) (r:List J):List (Tile I J K→K):=r.map ySlot++l.map xSlot

structure Plate (I J K:Type) [Field K] (b d:Nat) where
  xl:List I
  yl:List J
  xn:xl.Nodup
  yn:yl.Nodup
  xe:∀i,i∈xl
  ye:∀j,j∈yl
  depth:J→Nat
  pos:∀j,0<depth j
  cap:∀j,depth j≤b
  term:J→Nat→(I→K)→K
  crop:∀j t,Crop (xs:=(xl.map (xSlot (J:=J)))) d (fun p=>term j t p.1)

variable (C:Plate I J K b d)

def Plate.all:=chain (K:=K) C.xl C.yl
def Plate.eqn (j:J) (p:Tile I J K):K:=
  stripe (C.depth j+1) (fun m=>C.term j m p.1) (p.2 j)
def Plate.lead (j:J) (p:Tile I J K):K:=C.term j (C.depth j) p.1
def Plate.den (j:J) (p:Tile I J K):K:=
  slope (C.depth j+1) (fun m=>C.term j m p.1) (p.2 j)
def Plate.Right (p:Tile I J K):Prop:=
  ∀j,C.eqn j p=0 ∧ C.lead j p≠0 ∧ C.den j p≠0

theorem Plate.xmem (i:I):xSlot i∈C.all:=List.mem_append_right _ (List.mem_map.mpr ⟨_,C.xe i,rfl⟩)
theorem Plate.ymem (j:J):ySlot j∈C.all:=List.mem_append_left _ (List.mem_map.mpr ⟨_,C.ye j,rfl⟩)
theorem Plate.each {x:Tile I J K→K} (p:x∈C.all): (∃j,x=ySlot j) ∨ (∃i,x=xSlot i):=by
  rcases List.mem_append.mp p with h|h
  · obtain ⟨j,_,e⟩:=List.mem_map.mp h;exact .inl ⟨j,e.symm⟩
  obtain ⟨i,_,e⟩:=List.mem_map.mp h;exact .inr ⟨i,e.symm⟩
theorem Plate.separate {p q:Tile I J K} (n:p≠q):∃z∈C.all,z p≠z q:=by
  apply Classical.byContradiction;intro h
  exact n (Prod.ext (funext fun i=>Classical.byContradiction fun w=>h ⟨_,C.xmem i,w⟩)
    (funext fun j=>Classical.byContradiction fun w=>h ⟨_,C.ymem j,w⟩))

theorem Plate.seed_crop (j:J) (i:Nat) : Crop C.all d (fun p=>C.term j i p.1):=
  (C.crop j i).weaken (by simp [Plate.all,chain])
theorem Plate.eqn_crop (j:J):Crop C.all (d+b+1) (C.eqn j):=
  (Crop.strand (C:=fun i (p:Tile I J K)=>C.term j i p.1) (C.depth j+1)
    (fun i _=>C.seed_crop j i) (C.ymem j)).more (by have:=C.cap j;omega)
theorem Plate.den_crop (j:J):Crop C.all (d+b+1) (C.den j):=
  (Crop.slope (C:=fun i (p:Tile I J K)=>C.term j i p.1) (C.depth j+1)
    (fun i _=>C.seed_crop j i) (C.ymem j)).more (by have:=C.cap j;omega)

theorem Plate.restricted (u:E→Tile I J K) (ok:∀z:E,C.Right (u z)):
    ∀y∈(C.yl.map ySlot).map (fun g z=>g (u z)),
      Bound ((C.xl.map xSlot).map (fun g z=>g (u z))) y b d:=by
  intro y m
  obtain ⟨f,v,rfl⟩:=List.mem_map.mp m
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp v
  exact stripe_bound (C:=fun i z=>C.term j i (u z).1) (C.pos j) (C.cap j)
    (fun i _=>(C.crop j i).pull u) (fun z=>(ok z j).1) (fun z=>(ok z j).2.1)

def glue (l:List I) (f:I→E→K) (z:E):K:=
  match l with
  | []=>1
  | i::s=>f i z*glue s f z

variable {F:I→E→K} {L:List I}

theorem stitch (p:∀i∈L,Crop xs d (F i)):Crop xs (L.length*d) (glue L F):=by
  induction L with
  | nil=>simp only [glue];exact .const _
  | cons i L ih=>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (p i (by simp)).prod (ih (fun i t=>p i (by simp [t])))

theorem thread (z:E):glue L F z≠0 ↔ ∀i∈L,F i z≠0:=by
  induction L with
  | nil=>simp only [glue];grind
  | cons i L ih=>simp only [glue,List.forall_mem_cons];grind

theorem tug (m:k=L.length*d) (p:∀i∈L,Crop xs d (F i)) (i:I) (e:i∈L):
    ∃g,Crop xs k g ∧ ∀z,glue L F z=g z*F i z:=by
  subst k
  induction L with
  | nil=>simp at e
  | cons j L ih=>
    rw [List.length_cons,Nat.succ_mul]
    have v:=fun i (t:i∈L)=>p i (show i∈j::L by simp [t])
    rcases List.mem_cons.mp e with w|h
    · subst j
      exact ⟨_,(stitch (L:=L) v).more (by omega),fun z=>by rw [glue];grind⟩
    obtain ⟨u,t,q⟩:=ih v h
    refine ⟨_,t.prod (p j (by simp)),fun z=>?_⟩
    rw [glue,q];grind

end
end Array101.Meadow
#print axioms Array101.Meadow.Plate.restricted