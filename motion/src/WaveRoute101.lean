import WaveProbe101
namespace Array101.Wave
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Safe.points (sf:Safe s x y z) (u:DistinctPoints s (point x y)):
    DistinctPoints s (point z y):=by
  refine ⟨fun i _=>⟨2,by simp [point];grind⟩,?_⟩
  intro i hi j hj nij
  by_cases eq:z i=z j
  · by_cases a:y i=y j
    · obtain ⟨f,g,ne⟩:=u.distinct _ hi _ hj nij
      have h:point x y i=point x y j:=by
        funext l
        simp only [point,sf.1 i hi j hj eq,a]
      exact False.elim (ne (by rw [h];unfold wedge;grind))
    exact ⟨1,2,by simp [wedge,point];grind⟩
  exact ⟨0,2,by simp [wedge,point];grind⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Safe.thin (sf:Safe s x y z) (th:ThinLines s (point x y)) (nd:s.Nodup)
    {r:List V} (sr:r.Sublist s):ThinLines r (point z y):=by
  intro i hi j hj ne
  refine Nat.le_trans ?_ (th i (sr.subset hi) j (sr.subset hj) ne)
  rw [pop_filter,pop_filter]
  apply List.Nodup.length_le_of_subset ((nd.sublist sr).filter _)
  intro p hp
  obtain ⟨u,v⟩:=List.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨sr.subset u,decide_eq_true (sf.2 _ (sr.subset u)
    _ (sr.subset hi) _ (sr.subset hj) (of_decide_eq_true v))⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Safe.frame (sf:Safe s x y z) (g:FrameGraph s t (point x y))
    (sh:Net.Shines t z y w) (ab:∀e∈t,z e.a≠z e.b):FrameGraph s t (point z y):=by
  refine ⟨⟨sf.points g.g.points,g.g.properE,g.g.vertices⟩,?_,g.nv,g.nd,g.uq,?_⟩
  · intro e he i hi
    exact graph_line (sh _ he e.a (.inl rfl)) (sh _ he e.b (.inr (.inl rfl)))
      (sh _ he i hi) (ab _ he)
  intro e he f hf ne
  obtain ⟨i,p,q⟩:=g.apart _ he _ hf ne
  have d:=g.g.vertices f hf
  exact ⟨i,p,fun m=>q (sf.2 i (incident_mem g he p) _ d.1 _ d.2.1 m)⟩

def Lift (t:List (Quad V)) (x z:V→K) (S T:Quad V→K):=
  ∀e∈t,∀i:Role,z (name i e)=S e*x (name i e)+T e

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Lift.on (l:Lift t x z S T) (he:e∈t) (u:attends e p):
    z p=S e*x p+T e:=by
  rcases u with rfl|rfl|rfl|rfl
  · exact l e he .A
  · exact l e he .B
  · exact l e he .C
  · exact l e he .D

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Lift.shine (l:Lift t x z S T) (sh:Net.Shines t x y w) (ab:∀e∈t,z e.a≠z e.b):
    ∃W:Quad V→K×K,Net.Shines t z y W:=by
  let A:=fun e=>(w e).1*(S e)⁻¹
  refine ⟨fun e=>(A e,(w e).2-A e*T e),?_⟩
  intro e he i hi
  have hz:S e≠0:=by
    intro n
    exact ab _ he (by
      rw [l.on he (show attends e e.a from .inl rfl),
        l.on he (show attends e e.b from .inr (.inl rfl)),n]
      grind)
  change y i=A e*z i+((w e).2-A e*T e)
  rw [l.on he (show attends e i from hi),sh _ he _ hi]
  unfold A
  grind

theorem Safe.crop (sf:Safe s x y z) (r:Raw s t x y w R) (l:Lift t x z S T)
    (gp:Gap dots t z) (bound:∀e∈t,∀i:Role,Box C (z (name i e))) :
    ∃u:List V,u.Sublist s ∧ ∃W:Quad V→K×K,Raw u t z y W C:=by
  let u:=Hol.select s (fun p=>Box C (z p))
  have su:u.Sublist s:=List.filter_sublist
  have ne:∀e∈t,z e.a≠z e.b:=by
    intro e he
    have:(z e.a)+1≤z e.b:=(gp _ he _ he).1
    grind
  obtain ⟨W,g⟩:=l.shine r.sh ne
  refine ⟨u,su,W,⟨(sf.frame r.gr g ne).restrict su (List.Sublist.refl _) ?_,
    sf.thin r.th r.gr.nv su,g,gp,fun _ h=>(select_in h).2⟩⟩
  intro e h
  obtain ⟨p,q,i,j⟩:=r.gr.g.vertices _ h
  exact ⟨Abel.selected.mpr ⟨p,bound _ h .A⟩,Abel.selected.mpr ⟨q,bound _ h .B⟩,
    Abel.selected.mpr ⟨i,bound _ h .C⟩,Abel.selected.mpr ⟨j,bound _ h .D⟩⟩

end
end Array101.Wave
