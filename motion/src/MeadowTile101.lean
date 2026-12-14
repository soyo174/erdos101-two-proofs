import MeadowSplit101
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


abbrev Half (d:Nat):= Bool×Fin d
abbrev Site (d:Nat) (K:Type):=Tile (Half d) (Half d) K

def half (d:Nat):List (Half d):=Abel.box [false,true] (List.finRange d)

theorem half_length (d:Nat):(half d).length=d+d:=by simp [half];omega
theorem half_clean (d:Nat):(half d).Nodup:=Abel.cleanBox (by simp) (List.nodup_finRange d)
theorem half_mem (i:Half d):i∈half d:=by rcases i with ⟨u,j⟩;cases u <;>simp [half]

def left : Bool→Role|false=>.A|true=>.B
def right: Bool→Role|false=>.C|true=>.D

def sight (l:Role→List (V→K)) (r:Bool→Role) (e:Quad V) (p:Half d):K:=
  slots (l (r p.1)) p.2.val (name (r p.1) e)
def mark (d:Nat) (l:Role→List (V→K)) (e:Quad V):Site d K:=(sight l left e,sight l right e)
def dock (i:Role) (j:Fin d) : Site d K→K:=
  match i with
  | .A=>xSlot (false,j)
  | .B=>xSlot (true,j)
  | .C=>ySlot (false,j)
  | .D=>ySlot (true,j)
def berth (d:Nat) (i:Role):List (Site d K→K):=(List.finRange d).map (dock i)

omit [Field K] in
theorem inside (i:Role):berth d i⊆chain (K:=K) (half d) (half d):=by
  intro f p
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp p
  cases i
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(false,j),half_mem _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(true,j),half_mem _,rfl⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨(false,j),half_mem _,rfl⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨(true,j),half_mem _,rfl⟩)

omit [Field K] in
theorem berth_length (d:Nat) (i:Role):(berth (K:=K) d i).length=d:=by simp [berth]

variable {l:Role→List (V→K)} {t₀:List (Quad V)}
theorem sight_eq (l:Role→List (V→K)) (e:Quad V) (i:Role) (j:Fin d):
    dock i j (mark d l e)=slots (l i) j.val (name i e):=by cases i <;>rfl

theorem read_back (h:∀i,(l i).length=d) (e:Quad V) (i:Role):
    read (berth d i) (mark d l e)=read (l i) (name i e):=by
  unfold read berth
  apply List.ext_getElem (by simp [h])
  intro j w u
  simp only [List.getElem_map,List.getElem_finRange,sight_eq,Fin.val_cast,slots,dif_pos
    (show j<(l i).length by simpa using u)]

theorem seed_back (h:∀i,(l i).length=d) (e:Quad V):
    (half d).map (mark d l e).1=seed l e:=by
  rw [seed,←read_back h e .A,←read_back h e .B]
  simp only [read,half,Abel.box,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    berth,List.map_append,List.map_map,Function.comp_def]
  rfl

theorem realize (h:∀i,(l i).length=d) (a:ruled l t₀ m):
    ∃C:Plate (Half d) (Half d) K m ((d+d)*m),
      C.xl=half d ∧ C.yl=half d ∧ ∀e∈t₀,C.Right (mark d l e):=by
  have p (i:Half d) : ∃s:Nat×(Nat→ChartCoef K),s.1<m ∧
      ∀e∈t₀,simple s.1 (fun j=>script m (s.2 j) (seed l e)) ((mark d l e).2 i):=by
    let u:=right i.1
    have c:u=.C∨u=.D:=by unfold u;cases i.1 <;> simp [right]
    have z:i.2.val<(l u).length:=by rw [h];exact i.2.isLt
    obtain ⟨k,b,f,r⟩:=a u c (slots (l u) i.2.val)
      (by rw [slots,dif_pos z];exact List.getElem_mem z)
    exact ⟨(k,f),b,r⟩
  obtain ⟨F,q⟩:=Classical.axiomOfChoice p
  let A:=fun j i (x:Half d→K)=>script m ((F j).2 i) ((half d).map x)
  have w (j:Half d) (i:Nat):
      Crop ((half d).map (xSlot (J:=Half d))) ((d+d)*m) (fun x=>A j i x.1):=by
    let l:List (Site d K→K):=(half d).map xSlot
    have t:=Crop.write l (show l⊆l from fun _ h=>h) m ((F j).2 i)
    rw [show l.length=d+d by simp [l,half_length]] at t
    have eq (x:Site d K):read l x=(half d).map x.1:=by simp [read,l,xSlot,Function.comp_def]
    simp only [eq] at t;exact t
  let C:Plate (Half d) (Half d) K m ((d+d)*m):=
    ⟨half d,half d,half_clean d,half_clean d,half_mem,half_mem,
      fun j=>(F j).1+1,fun _=>by omega,fun j=>(q j).1,A,w⟩
  refine ⟨C,rfl,rfl,?_⟩
  intro e t j
  have r:=(q j).2 e t
  rw [← seed_back h e] at r
  exact r

end
end Array101.Meadow
#print axioms Array101.Meadow.realize