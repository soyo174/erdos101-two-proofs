import ApertureFieldview101
/- An obstructing global task furnishes a complete growing atlas of actual satisfying edges. -/
namespace Aperture101.Day
open Lean.Grind Classical Meridian Germ Array101.Hol Array101.Hol.Local Array101.Hol.Physical
open CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
open Net (part mem cell dots Shines)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {V I J K:Type} {q:V} {e f u v:I} {n D m k r:Nat} 
    {s s':List V} {l l':List I} {a b:I→V} {rank:I→Nat} {P:I→Prop} {H:List (I→Prop)}

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra}
    {E F G:List (Quad V)} {e₁ e₂:Quad V} {x y:V→K} {Z:Quad V→K×K}
    {L:List (Quad V→Prop)} {T:Quad V→Prop}
    {p w α β δ ε R:K}

open Array101.Abel Array101.Abel.Palette
variable {slot:Quad V→V} {M N:Quad V→K}

open Trace Drift Sundial
variable {B:Nat} {tag:Mobile K} {W:Palette.Task K}
    {S:K→Prop} {deck:Nat→List K} {u₀ v₀:K}

def Supports (r:Sheet V K B D) (W:Palette.Task K) (ε:K) :=
  ∀e∈r.t,holds W ε r.x e

theorem steady (cp:Supremum K) (h:¬EmptyCore V W) :
    ∃ B D:Nat, 0<B ∧ 0<D ∧
      ∃R:Nat→Sheet V K B D, Germ.Ready R ∧ ∀n,Supports (R n) W (tiny K n):=by
  apply Classical.byContradiction
  intro no
  apply h
  intro D B d b
  have aux:∃n:Nat, ¬∃r:Sheet V K B D,n+1≤r.s.length ∧ Supports r W (tiny K n):=by
    apply Classical.byContradiction
    intro yes
    have all (n:Nat):∃r:Sheet V K B D,n+1≤r.s.length ∧ Supports r W (tiny K n):=
      Classical.byContradiction fun a=>yes ⟨n,a⟩
    exact no ⟨B,D,b,d,fun n=>(all n).choose,fun n=>(all n).choose_spec.1,
      fun n=>(all n).choose_spec.2⟩
  obtain ⟨n,h⟩:=aux
  refine ⟨n+1+Horizon.origin D,_,tiny_pos K n,?_⟩
  intro s t x y Z sz dense g th sh gap box ht
  obtain ⟨J,U,l⟩:=Horizon.prepare g th sh gap box d b (by omega)
    (by rw [←Nat.pow_two];exact dense)
  obtain ⟨u,F,e⟩:=l.atlas cp
  exact h ⟨⟨s,t,U 0,x,y,Z,u,F,e⟩,by change n+1≤s.length;omega,ht⟩

variable {E₀:Nat→Sheet V K B D} {z:Nat→Quad V} {v:Role→K} {t:K}

theorem Person_focus (cp:Supremum K) (l:Active A E₀ z)
    (p:Person A E₀ z v t) (r:∀n,Supports (E₀ n) W (tiny K n)) :
    Focus W (v .A) (v .B) (v .C) (v .D):=by
  intro ε h
  obtain ⟨n,a,b,x,y,z',w⟩:=Ultra.exists_at (A.both l (A.both (tiny_follows cp ε h)
    (A.both (p.witnessed .A ε h) (A.both (p.witnessed .B ε h)
    (A.both (p.witnessed .C ε h) (p.witnessed .D ε h))))))
  have ok:=r n _ ((E₀ n).all.sub.subset a)
  exact ⟨_,tiny_pos K n,by unfold Box at b;grind,_,_,_,_,ok,x,y,z',w⟩

theorem host_deck (cp:Supremum K) (u v:K) (L:Nat→List K) :
    ∃ (T:K→Prop) (L':Nat→List K), Base T ∧ Listed T L' ∧
      T u ∧ T v ∧ ∀m,∀α∈L m,T α:=by
  let seed:Nat→List (Meter Unit K):=fun n=>(u::v::L n).map (fun c _ _=>c)
  let z₀:Nat→Quad Unit:=fun _=>⟨(),(),(),()⟩
  have entered (m:Nat) (c:K) (w:c∈u::v::L m) : permanent cp seed free c:=by
    intro z q
    exact known_seed (m:=m) (f:=fun _ _=>c)
      (List.mem_map_of_mem w) (Follows.fixed free c)
  exact ⟨_,_,permanent_base cp seed free,list_permanent cp seed free z₀,
    entered 0 u (by simp),entered 0 v (by simp),fun m α a=>entered m α (by simp [a])⟩

structure Bright (S:K→Prop) (v:Role→K) : Prop where
  two : ∃q l:Role,q≠l ∧ Free S [v q,v l]
  three : Dep S (crossRatio v)→Triples S v

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Bright.down {S T:K→Prop} (h:Bright T v) (s:Below S T) : Bright S v:=by
  obtain ⟨i,j,d,a⟩:=h.two
  exact ⟨⟨_,_,d,freeFrom a s⟩,fun g k l r kl kr lr=>freeFrom
    (h.three (g.lift s) k l r kl kr lr) s⟩

theorem bright_focus (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (s:Base S) (d:Listed S deck)
    (h:¬EmptyCore V W) : ∃v:Role→K, Focus W (v .A) (v .B) (v .C) (v .D) ∧ Bright S v:=by
  obtain ⟨B,D,hb,hd,R,l,t⟩:=steady cp h
  have ev:free.p (fun n=>(R n).W.length ≤ 1*(part (R n).W (fun _=>True)).length):=by
    apply free.all
    intro n;simp [part];rw [List.filter_eq_self.mpr (by simp)];exact Nat.le_refl _
  obtain ⟨z,a,v,_,o,_,_,k⟩:=zenith law cg bar cp l hd hb s d (fun _=>0)
    (by decide:0<1) (P:=fun _ _=>True) ev (fun _ _=>False) (fun _=>Fence.empty free R)
    (fun _=>[]) (fun _=>[])
  have f:=(k []).2.1
  exact ⟨v [],Person_focus cp (o.live []) f.toPerson t, Bright.down
    ⟨f.toStation.two,f.three⟩ (full_ground cp R d (fun _=>[]) free)⟩

theorem brightness (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (d:Listed S deck)
    (bad:∀u v:K,∀x:Role→K,Focus (localTask tag u v) (x .A) (x .B) (x .C) (x .D) →
      ¬Bright (Gen S [u,v]) x) : MobileAvoid V tag:=by
  apply mobile_weak cg cp
  intro u v
  apply Classical.byContradiction
  intro no
  obtain ⟨T,L,b,w,g,j,r⟩:=host_deck cp u v deck
  have inc:Below (Gen S [u,v]) T:=by
    apply Gen.into b
    · intro a h
      obtain ⟨m,p⟩:=d h
      exact r m a p
    · intro i h;simp at h;rcases h with rfl|rfl <;> assumption
  obtain ⟨x,h,e⟩:=bright_focus law cg bar cp b w no
  exact bad u v x h (e.down inc)

end
end Aperture101.Day
