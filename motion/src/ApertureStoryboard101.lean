import ApertureProjector101
/- Many small children with common moving restrictions and an entire sequence of true physical realizations. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}

def Flow (V:Type) (R:K) (D:Nat) (H:Signal K):=
  ∀N l:Nat, ∃d:Snapshot V K, Raw d.s d.t d.x d.y d.z R ∧
    (∀e∈d.t,shinesOn H l d.x d.z e) ∧ N≤d.s.length ∧ d.s.length^2≤D*d.t.length

variable {H:Signal K}

theorem growing (cp:Supremum K) (g:Flow V R D H) :
    ∃B:Nat,0<B ∧ ∃J:Nat,0<J ∧ ∀I N:Nat,0<I→
      target free dots (Live (V:=V) free R H) J I B N := by
  obtain ⟨n,hn⟩:=Sundial.arch cp R
  let B:=Burst.tax (n+1) (8*(D+1)) (2*(D+1))
  have big:Partition.Big (supply free dots (Live (V:=V) free R H)) (6*B):=by
    intro N
    let k:=B*N+1
    let q:=fun (s:List V) (t:List (Quad V))=>k≤s.length ∧ s.length^2≤B*t.length
    have windows (l:Nat) : ∃d:Snapshot V K, Raw d.s d.t d.x d.y d.z R ∧ q d.s d.t ∧
        d.s.length≤B*(k+1) ∧ ∀e∈d.t,shinesOn H l d.x d.z e:=by
      obtain ⟨d,p,a,sz,de⟩:=g (256*(2*(D+1))*(k+1)) l
      have o:∀i∈d.s,Box ((n+1:Nat):K) (d.x i):=by
        intro z e
        have:=p.bx z e
        rw [Semiring.natCast_succ]
        unfold Box at *
        grind
      rw [Nat.pow_two] at de
      have den:=Nat.le_trans de (Nat.mul_le_mul_right _ (Nat.le_succ D))
      obtain ⟨P,h,pay⟩:=Burst.restrict (L:=0) (by omega) (by omega) (by decide : 0<1)
        p.gr p.sh p.gp o den [] (by simp)
      have ar:Burst.Arena d.s d.t d.x d.y d.z (n+1) (8*(D+1)):=
        ⟨p.gr,p.sh,p.gp,o,by omega,by omega⟩
      obtain ⟨u,t,u₀,t₀,gr,th,k₀,b,b',_⟩:=Burst.localize ar p.th h.1 h.2.1 (by omega) sz pay
      have r:= (t₀.trans h.1).subset
      have m:Raw u t d.x d.y d.z R:=⟨gr,th,fun _ e=>p.sh _ (r e),
        fun _ e _ f=>p.gp _ (r e) _ (r f),fun _ e=>p.bx _ (u₀.subset e)⟩
      refine ⟨⟨u,t,_,_,_⟩,m,⟨k₀,?_⟩,b',fun _ e=>a _ (r e)⟩
      rw [Nat.pow_two];exact b
    obtain ⟨s,t,x,X,Y,Z,f,u,⟨sz,bd⟩,gr⟩:=project free cp q windows
    have pos:N<t.length:=by
      apply Nat.lt_of_not_ge
      intro low
      have:=Nat.le_trans bd (Nat.mul_le_mul_left B low)
      have h:1≤s.length:=by unfold k at sz;omega
      have le:s.length≤s.length^2:=by
        simpa only [Nat.mul_one,Nat.pow_two] using Nat.mul_le_mul_left s.length h
      unfold k at sz;omega
    refine ⟨_,_,_,_,_,⟨t,x,X,Y,Z,f,u,rfl,rfl,rfl,rfl,rfl⟩,pos,?_,?_⟩
    · have h:=capacity f.nd f.ac
      unfold ledger;omega
    rw [Nat.mul_assoc]
    exact Nat.le_trans (ambient (w:=fun _=>((0:K),(0:K))) gr) (Nat.mul_le_mul_left 6 bd)
  obtain ⟨J,h,z⟩:=harvest (A:=free) (r:=dots) (R:=Live (V:=V) free R H) cp closed_live big
  have p:0<B:=by
    unfold B Burst.tax
    first | omega | repeat' first | exact Nat.mul_pos (by omega) (by omega) |apply Nat.mul_pos |omega
  exact ⟨_,Nat.mul_pos (by decide) (Nat.mul_pos (by decide) p), _,h,z⟩

structure Spray (A:Ultra) (R:K) (H:Signal K) (D I:Nat) (t:List (Quad V))
    (x y:V→K) (w:Quad V→K×K) (X Y:Nat→V→K) (W:Nat→Quad V→K×K) :Prop where
  sample : Sample A dots t x X Y W
  rows : ∀e∈t, ∀k, Hit dots e k→ On x y (w e) k
  normal : ∃e scale,Array101.OrderCut.Normal A t W w e scale
  native_chart : A.p (fun n=>∃s:List V,Raw s t (X n) (Y n) (W n) R ∧
    s.length^2≤D*t.length ∧ ∀e∈t,shinesOn H n (X n) (W n) e)
  thin : ∀p:K×K,I*(block t w p).length ≤ t.length

omit [OrderedRing K] in
theorem focus {N:Nat} (pos:0<J)
    (r : target A dots (Live (V:=V) A R H) J (J*I) D (J*N)) :
    ∃t:List (Quad V),∃ x y w X Y W, N<t.length ∧ Spray A R H ((4*D+2)*J) I t x y w X Y W := by
  obtain ⟨t,x,y,X,Y,Z,w,b,k,sn,⟨u,live⟩,big,cap,rich⟩ := r
  let T := (board dots t w).value
  let test := fun p => J*I*parts t w p < T
  let f := Array101.Hol.select t (fun e => test (w e))
  have subf : f.Sublist t := List.filter_sublist
  have many : T < J*f.length := Nat.lt_of_lt_of_le rich
    (Nat.mul_le_mul_left _ (Nat.le_trans (total_mono _ (by
      intro i _
      split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | contradiction))
      (booked_le (sites_stable t w) t w test)))
  have ac := capacity sn.geometry.nd sn.geometry.ac
  have bd := capacity sn.geometry.nd sn.geometry.bd
  have low : t.length ≤ T := by
    simp only [T,Partition.value,board,ledger]; omega
  have enough := Nat.lt_of_mul_lt_mul_left (Nat.lt_trans (Nat.lt_of_lt_of_le big low) many)
  refine ⟨f,x,y,w,X,Y,Z,enough,sn.sample.restrict subf,
    fun _ he=>sn.geometry.live _ (subf.subset he),
    ⟨b,k,fun _ he=>sn.normal _ (subf.subset he)⟩, A.more live ?_,?_⟩
  · intro n chart
    obtain ⟨s,_,m,c⟩:=chart.1.compress
    have wt:s.length^2 ≤ (4*D+2)*T := Nat.le_trans (Nat.pow_le_pow_left c 2)
      (square_roles (by omega : 0<t.length) ac bd cap)
    refine ⟨s,m.restrict subf,?_,fun _ h=>chart.2 _ (subf.subset h)⟩
    rw [Nat.mul_assoc]
    exact Nat.le_trans wt (Nat.mul_le_mul_left _ (Nat.le_of_lt many))
  intro a
  by_cases ne : block f w a = []
  · rw [ne];simp
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨inF,atA⟩ := select_in he
  have cheap := (select_in inF).2
  rw [atA] at cheap
  have suba : (block f w a).Sublist (block t w a) := subf.filter _
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans suba.length_le (sn.geometry.slot_bound a)))
    (Nat.le_of_lt (Nat.lt_trans cheap many))

theorem spray (cp:Supremum K) (g:Flow V R D H) :
    ∃J:Nat,0<J ∧ ∀I N:Nat,0<I→∃t:List (Quad V),∃ x y w X Y W, N<t.length ∧
      Spray free R H J I t x y w X Y W := by
  obtain ⟨B,_,J,h,q⟩:=growing cp g
  refine ⟨_,Nat.mul_pos (show 0<4*B+2 by omega) h,?_⟩
  intro I N p
  exact focus h (q _ _ (Nat.mul_pos h p))

end
end Aperture101.Glint
