import ApertureWick101
/- Affine normalization preserves strict no-five, line labels, and both horizontal jet orders. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}
variable {f:ChartCoef K} {F:Nat→ChartCoef K} {o:List ExpKey}
    {U:Nat→Quad V→List K} {L:Quad V→List K} {p:Nat}

def shear (a b c:K) (g h:V→K) (i:V):K := (h i-(a*g i+b))*c
def turn (a b c:K) (W:Quad V→K×K) (e:Quad V):K×K:=
   (((W e).1-a)*c,((W e).2-b)*c)
def twist (a c:K) (j:Jet K):Jet K:=⟨j.dx,(j.dy-a*j.dx)*c,j.ax,(j.ay-a*j.ax)*c⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem twist_flex {a b c:K} {J₀:V→Jet K} (z:Flex k e' g (w' e').1 J₀):
    Flex k e' g (turn a b c w' e').1 (fun i=>twist a c (J₀ i)):=by
  obtain ⟨u,v,h⟩:=z
  refine ⟨u*c,v*c,?_⟩
  intro i hi
  obtain ⟨n,p,q⟩:=h i hi
  refine ⟨n,?_,?_⟩ <;> dsimp only [turn,twist] <;> grind

theorem sheared (r:Raw s t g h w' R) (a b:K) (nc:c≠0) :
    Raw s t g (shear a b c g h) (turn a b c w') R:=by
  let h' := shear a b c g h
  have same (i j v:V) : (orient3 (point g h' v) (point g h' i) (point g h' j)=0) ↔
      orient3 (point g h v) (point g h i) (point g h j)=0 := by
    rw [coord_expr,coord_expr]
    dsimp [h',shear]
    have:=Field.mul_inv_cancel nc
    grind
  have sh : Net.Shines t g h' (turn a b c w') := by
    intro e he i hi
    have q:=r.sh _ he _ hi
    dsimp [h',shear,turn]
    grind
  refine ⟨⟨⟨points_distinct ?_,r.gr.g.properE,r.gr.g.vertices⟩,?_,r.gr.nv,r.gr.nd,r.gr.uq,?_⟩,?_,
    sh,r.gp,r.bx⟩
  · intro i hi j hj x y
    unfold shear at y
    exact inject r.gr i hi j hj x (by have:=Field.mul_inv_cancel nc;grind)
  · intro e he v hv
    exact graph_line (sh e he _ (.inl rfl)) (sh e he _ (.inr (.inl rfl))) (sh e he _ hv)
      (Std.ne_of_lt (Variation.order r.gp he).1)
  · intro e he f hf ne
    obtain ⟨i,hv,q⟩:=r.gr.apart e he f hf ne
    exact ⟨i,hv,fun p=>q ((same f.a f.b i).mp p)⟩
  intro i hi j hj ne
  have q:(fun v=>orient3 (point g h' v) (point g h' i) (point g h' j)=0)=
      (fun v=>orient3 (point g h v) (point g h i) (point g h j)=0):=by
    funext v;exact propext (same i j v)
  exact (congrArg (fun P=>CapAD101.pop s P≤4) q).mpr (r.th _ hi _ hj ne)

theorem scale_nz {scale:Nat→K}
    (a:Spray free R H J 2 t g h w' X Y Z) (tp:0<t.length)
    (m:Array101.OrderCut.Normal free t Z w' e' scale) :
    free.p (fun n=>scale n≠0):=by
  apply (free.side _).resolve_right
  intro z
  have u (e)(he:e∈t):w' e=(0,0):=by
    apply Prod.ext
    · exact same_limit (m e he).1 (Follows.fixed _ 0) ((agree_iff _ _ _).mpr
        (free.more z (fun _ y=>by grind)))
    exact same_limit (m e he).2 (Follows.fixed _ 0) ((agree_iff _ _ _).mpr
        (free.more z (fun _ y=>by grind)))
  have b:=a.thin (0,0)
  have t₀ : block t w' (0,0) = t:=List.filter_eq_self.mpr (fun e h=>by exact @_root_.decide_eq_true _ (Classical.propDecidable _) (u e h))
  rw [t₀] at b
  omega

def Refined (V:Type) (R:K) (k J:Nat):Prop:=
  ∀n q N:Nat,∃s:List V,∃t:List (Quad V),∃x y w,
    Raw s t x y w R ∧ N<t.length ∧ s.length^2≤J*t.length ∧
    Movable k t x w ∧ ∀d≤n,clearRow d 5 q t (row5 k x w)

theorem refined (cp:Supremum K) (a:Shipment V R δ k J):Refined V R k J:=by
  obtain ⟨P,v⟩:=a
  intro n q N
  let M:=n+n+q
  obtain ⟨ε,p,l⟩:=v M M M
  obtain ⟨t,g,h,w,X,Y,Z,z,r,a⟩:=l 2 N
  obtain ⟨e,scale,u⟩:=r.normal
  let W:=fun i=>turn (Z i e).1 (Z i e).2 (scale i) (Z i)
  have c(d:Nat)(m:d∈List.range (n+1)):
      free.p (fun i=>clearRow d 5 q t (row5 k (X i) (W i))):=by
    have:=List.mem_range.mp m
    refine open_rows (Z':=W) cp (a.smaller (by unfold M;omega)
      (by unfold M;omega) (by unfold M;omega)) p r.sample u
  obtain ⟨i,⟨s,raw,st,ledger'⟩,ne,good⟩:=Ultra.exists_at (free.both r.native_chart
    (free.both (scale_nz r (by omega) u)
      (free.every (List.range (n+1)) (fun i d=>clearRow d 5 q t (row5 k (X i) (W i))) c)))
  obtain ⟨G,tg⟩:=legible raw.sh ledger'
  exact ⟨s,t,X i,shear (Z i e).1 (Z i e).2 (scale i) (X i) (Y i),W i,
    sheared raw _ _ ne,z,st,
    ⟨fun j=>twist (Z i e).1 (scale i) (G j),fun _ h=>twist_flex (tg _ h)⟩,
    fun d m=>good _ (List.mem_range.mpr (by omega))⟩

theorem fleet (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (b:0<B) (g:Flow V (B:K) D H) (p:inclined V k H δ) :
    ∃J:Nat,0<J ∧ Refined V (B:K) k J:=by
  obtain ⟨J,j,o⟩:=shipment law cg bar cp b g p
  exact ⟨J,j,refined cp o⟩

end
end Aperture101.Motion
