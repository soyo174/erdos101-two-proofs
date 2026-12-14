import ApertureOrbitals101
/- An exact rank fence for all common values at distinct slots; no tolerance or continuity required. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Net (dots Shines)
open Array101.Hol Array101.Hol.Physical
variable {s:List V} {x y:V→K} {Z:Quad V→K×K}
    {H R t a b c d u v w ε:K} {f₁ f₂ f₃:V→K}

variable {δ:K} {Q m:Nat}

variable {q l:Role} {P U G:List (Quad V)} {L:V→Quad V→Prop}

variable {K0:List K} {f' g':V→K}

def bracket (u v x:K) := (u≤x ∧ x≤v) ∨ (v≤x ∧ x≤u)
def openRun (L:List K) (u v:K) := ∀x∈L,¬bracket u v x

omit [Field K] [OrderedRing K] in

theorem fences_rank (f:V→K) (h:s.Nodup) (p:s.length<(k+1)*(m+1)) :
    ∃L:List K, L.length≤k ∧ ∀u:K,(part s (fun i=>openRun L u (f i))).length≤m := by
  induction k generalizing s with
  | zero=>
    refine ⟨[],Nat.le_refl _,fun u=>Nat.le_trans List.filter_sublist.length_le ?_⟩
    rw [Nat.one_mul] at p
    omega
  | succ k ih=>
    by_cases r:s.length≤m
    · exact ⟨[],Nat.zero_le _,fun _=>Nat.le_trans List.filter_sublist.length_le r⟩
    obtain ⟨B,nd,sub,len,cl⟩:=Net.rank f h (show m+1≤s.length by omega)
    obtain ⟨i,ib,hi⟩:=Radar.high (List.ne_nil_of_length_pos (by omega:B.length>0)) f
    let a:=f i
    let Q:=fun j=>a<f j
    have ant:B⊆part s (fun j=>¬Q j) :=
      fun _ j=>mem.mpr ⟨sub j,by unfold Q a;have:=hi _ j;grind⟩
    have bd:=nd.length_le_of_subset ant
    have tot:=Net.balance s Q
    have small:(part s Q).length<(k+1)*(m+1) := by
      rw [Nat.succ_mul (k+1)] at p
      omega
    obtain ⟨w,o,b⟩:=ih (cell h) small
    refine ⟨a::w,by simp;omega,?_⟩
    intro u
    let J:=part s fun j=>openRun (a::w) u (f j)
    by_cases e:u≤a
    · have c:i::J⊆B := by
        intro j z
        rcases List.mem_cons.mp z with rfl|y
        · exact ib
        obtain ⟨j',n⟩:=mem.mp y
        have t:=n a (List.mem_cons_self ..)
        exact cl _ ib _ j' (by unfold bracket a at *;grind)
      have m:i∉J := by
        intro d
        have t:=(mem.mp d).2 a (List.mem_cons_self ..)
        unfold bracket a at *
        grind
      have u : (i::J).Nodup:=List.nodup_cons.mpr ⟨m,cell h⟩
      have l:=u.length_le_of_subset c
      rw [List.length_cons] at l
      change J.length≤_
      omega
    refine Nat.le_trans ((cell h).length_le_of_subset ?_) (b u)
    intro j z
    obtain ⟨n,v⟩:=mem.mp z
    have t:=v a (List.mem_cons_self ..)
    exact mem.mpr ⟨mem.mpr ⟨n,by unfold Q;unfold bracket at t;grind⟩,
      fun _ m=>v _ (List.mem_cons_of_mem _ m)⟩

def census (s:List V) (f:V→K) (k:Nat) : List K :=
  if h : ∃L:List K,L.length≤k ∧
      ∀u:K,(part s (fun i=>openRun L u (f i))).length≤s.length/k then
    Classical.choose h else []

omit [Field K] [OrderedRing K] in

theorem census_spec (h:s.Nodup) (p:0<k) (f:V→K) :
    (census s f k).length≤k ∧ ∀u:K,
      k*(part s (fun i=>openRun (census s f k) u (f i))).length≤s.length := by
  have sz:=Nat.lt_mul_div_succ s.length p
  have n:s.length < (k+1)*(s.length/k+1) := by
    rw [Nat.succ_mul]
    exact Nat.lt_of_lt_of_le sz (Nat.le_add_right _ _)
  have t:=fences_rank f h n
  rw [census,dif_pos t]
  have z:=Classical.choose_spec t
  refine ⟨z.1,fun u=>Nat.le_trans (Nat.mul_le_mul_left _ (z.2 u)) ?_⟩
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

def runAt (s:List V) (k:Nat) (q l:Role) (f g:V→K) (e:Quad V) :=
  openRun (census s g k) (f (name q e)) (g (name l e))

omit [OrderedRing K] in
theorem run_bound (gr:FrameGraph s W (point x y)) (d:q≠l)
    (p:0<k) (f g:V→K) : k*(part W (runAt s k q l f g)).length≤s.length*s.length := by
  let H:=part W (runAt s k q l f g)
  have sub:H.Sublist W:=List.filter_sublist
  let M (i:V):=part H (fun e=>name q e=i)
  have b (i:V) : k*(M i).length≤s.length := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) ((census_spec gr.nv p g).2 (f i))
    apply Net.fit (f:=name l) (cell (cell gr.nd))
    · intro e n
      obtain ⟨v,h⟩:=mem.mp n
      obtain ⟨r,o⟩:=mem.mp v
      apply mem.mpr
      refine ⟨incident_mem gr r (chosen _ _),?_⟩
      rw [←h]
      exact o
    intro e a e' a' u
    obtain ⟨v,m⟩:=mem.mp a
    obtain ⟨v',m'⟩:=mem.mp a'
    exact role_unique gr d (sub.subset v) (sub.subset v') (m.trans m'.symm) u
  have top : H.length≤total s (fun i=>(M i).length) := by
    change H.length≤total s (fun i=>count H (fun e=>name q e=i))
    simp only [count_total]
    rw [total_flip]
    rw [←Nat.mul_one H.length,←total_flat H 1]
    apply total_mono
    intro e c
    rw [←count_total]
    apply List.length_pos_of_mem
    exact mem.mpr ⟨incident_mem gr (sub.subset c) (chosen _ _),rfl⟩
  refine Nat.le_trans (Nat.mul_le_mul_left _ top) ?_
  rw [←total_const,←total_flat]
  exact total_mono s (fun i _=>b i)
end
end Aperture101.Meridian
