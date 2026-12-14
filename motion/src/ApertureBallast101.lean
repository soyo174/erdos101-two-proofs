import ApertureJaw101
/- Vertically separated copies of genuine raw charts; witness jets never mixed across copies. -/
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inject (r:FrameGraph s t (point g h)) : CapRecords101.Points s g h := by
  intro i hi j hj x y
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,b,p⟩:=r.g.points.distinct i hi j hj ne
  apply p
  have q: point g h i=point g h j:=by
    funext m
    simp only [point,x,y]
  rw [q]
  unfold wedge
  grind

def rise (w:Quad V→K×K) (c:K) (e:Quad V) := ((w e).1,(w e).2+c)

theorem moved (r:Raw s t g h w' R) (c:K) : Raw s t g (fun i=>h i+c) (rise w' c) R := by
  let h' := fun i=>h i+c
  have same (i j v:V) : orient3 (point g h' v) (point g h' i) (point g h' j)=
      orient3 (point g h v) (point g h i) (point g h j) := by
    rw [coord_expr,coord_expr]
    unfold h'
    grind
  have sh : Net.Shines t g h' (rise w' c) := by
    intro e he i hi
    have q:=r.sh _ he _ hi
    dsimp [h',rise]
    grind
  refine ⟨⟨⟨points_distinct ?_,r.gr.g.properE,r.gr.g.vertices⟩,?_,r.gr.nv,r.gr.nd,r.gr.uq,?_⟩,?_,
    sh,r.gp,r.bx⟩
  · intro i hi j hj x y
    exact inject r.gr i hi j hj x (by grind)
  · intro e he v hv
    exact graph_line (sh e he _ (.inl rfl)) (sh e he _ (.inr (.inl rfl))) (sh e he _ hv)
      (Std.ne_of_lt (Variation.order r.gp he).1)
  · intro e he f hf ne
    obtain ⟨i,hv,q⟩:=r.gr.apart e he f hf ne
    exact ⟨i,hv,fun p=>q ((same f.a f.b i).symm.trans p)⟩
  intro i hi j hj ne
  have q:(fun v=>orient3 (point g h' v) (point g h' i) (point g h' j)=0)=
      (fun v=>orient3 (point g h v) (point g h i) (point g h j)=0):=by
    funext v
    rw [same]
  exact (congrArg (fun P=>CapAD101.pop s P≤4) q).mpr (r.th _ hi _ hj ne)

def floorAt (d:Nat→K) : Nat→K
  | 0 => 0
  | n+1 => floorAt d n + 2*d n + 1

theorem floorAt_mono {d:Nat→K} (p:∀n,0≤d n) (lt:n≤m) : floorAt d n≤floorAt d m := by
  induction lt with
  | refl => exact Std.le_refl _
  | step h ih =>
    rename_i m
    rw [floorAt]
    have:=p m
    grind

def deck (d:Nat→K) (n:Nat) := floorAt d n + d n

theorem deck_ne {d:Nat→K} (p:∀n,0≤d n) (lt:n<m)
    (a:Box (d n) x) (b:Box (d m) y) : x+deck d n ≠ y+deck d m := by
  have h:=floorAt_mono p lt
  change floorAt d (n+1) ≤ _ at h
  rw [floorAt] at h
  unfold Box at *
  unfold deck
  grind

theorem fixed_jets (v:Nat→Snapshot V K)
    (r:∀n,Raw (v n).s (v n).t (v n).x (v n).y (v n).z R)
    (M:Nat→V→Jet K) :
    ∃c:Nat→K,∃P:K×K→Jet K,∀n,∀i∈(v n).s,P ((v n).x i,(v n).y i+c n)=M n i:=by
  obtain ⟨d,u⟩:=axiomOfChoice (fun n=>extreme (v n).y (v n).s)
  let c:=deck d
  let F:=fun n i=>((v n).x i,(v n).y i+c n)
  let p:=fun z=>∃n,∃i∈(v n).s,F n i=z
  have l (z:K×K) : ∃J:Jet K,∀n,∀i∈(v n).s,F n i=z→J=M n i := by
    by_cases a:p z
    case neg => exact ⟨⟨0,0,0,0⟩,fun n i hi o=>(a ⟨n,i,hi,o⟩).elim⟩
    obtain ⟨n,i,hi,rfl⟩:=a
    refine ⟨M n i,?_⟩
    intro m j hj h
    have x:=congrArg Prod.fst h
    have y:=congrArg Prod.snd h
    have e:n=m:=by
      have u':=fun n=>(u n).1
      have p₁:¬n<m:=fun lt=>deck_ne u' lt ((u n).2.1 _ hi) ((u m).2.1 _ hj) y.symm
      have p₂:¬m<n:=fun lt=>deck_ne u' lt ((u m).2.1 _ hj) ((u n).2.1 _ hi) y
      omega
    subst m
    dsimp [F] at x y
    have b:=inject (r n).gr j hj i hi x (by grind)
    rw [b]
  obtain ⟨P,h⟩:=axiomOfChoice l
  exact ⟨c,P,fun n i hi=>h _ n i hi rfl⟩

end
end Aperture101.Motion
