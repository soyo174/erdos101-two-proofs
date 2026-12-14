import FoilMass101
import ApertureTower101
namespace Array101.Foil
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

open Aperture101.Trace
variable {o z:E→K} {S:K→Prop}

theorem project_motion {Y:K} (f:Map S) (ne:Y≠0)
    (m:motion t a b c o x y z)
    (yes:∀e∈t,S (Y*(o e-X))) :
    motion t a b c o (fun i=>f.get (x i)) (fun i=>Y⁻¹*f.get (Y*(y i-X*x i))+X*f.get (x i))
      (fun e=>Y⁻¹*f.get (Y*z e)):=by
  intro e he
  have law (i:V) (h:y i=z e+o e*x i):
      Y⁻¹*f.get (Y*(y i-X*x i))+X*f.get (x i)=Y⁻¹*f.get (Y*z e)+o e*f.get (x i):=by
    rw [show Y*(y i-X*x i)=Y*z e+Y*(o e-X)*x i by grind,f.add,f.mul (yes _ he)]
    have:=Field.inv_mul_cancel ne
    grind
  exact ⟨law _ (m _ he).1,law _ (m _ he).2.1,law _ (m _ he).2.2⟩

def shape (a b c:E→V) (x:V→K) (e:E):=
  (x (a e)-x (c e))*(x (b e)-x (c e))⁻¹

theorem fixed.yields (m:motion t a b c o x y z) (f:fixed t a b c o x e)
    (ne:x (b e)≠x (c e)) (s:Base S) (ny:Y≠0)
    (yes:∀i∈t,S (Y*(o i-X))) : S (shape a b c x e):=by
  have bn:x (b e)-x (c e)≠0:=by grind
  obtain ⟨F,r,j⟩:=project s bn
  have h:=f _ _ _ (project_motion F ny m yes)
  rw [F.sub] at j
  unfold defect at h
  have a:shape a b c x e=F.get (x (a e)-x (c e)):=by
    rw [F.sub]
    unfold shape
    have:=Field.mul_inv_cancel bn
    grind
  rw [a]
  exact r _

def time_read (t:List E) (o:E→K) (x:K) :=
  ∀S:K→Prop,Base S→∀X Y:K,Y≠0→(∀i∈t,S (Y*(o i-X)))→S x

variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem exposed (z:Ready s t a b c) (h:E→K) (m:motion t a b c o x y h)
    (pa:∀e∈t,x (a e)≠x (b e)) (pb:∀e∈t,x (a e)≠x (c e))
    (pc:∀e∈t,x (b e)≠x (c e)) (np:0<s.length)
    (quiet:∀q:K×K,need (toll d)*(block t (fun e=>(o e,h e)) q).length<s.length^2) :
    d*Hol.count t (fun e=>¬time_read t o (shape a b c x e))<s.length^2:=by
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (rare z m pa pb pc np quiet)
  refine (z.nd.sublist (show (Hol.select t (fun e=>¬time_read t o (shape a b c x e))).Sublist t
    from List.filter_sublist)).length_le_of_subset ?_
  intro e he
  obtain ⟨j,ne⟩:=select_in he
  exact selected.mpr ⟨j,fun f=>ne (fun _ B _ _ n y=>f.yields m (pc _ j) B n y)⟩

end
end Array101.Foil
#print axioms Array101.Foil.exposed