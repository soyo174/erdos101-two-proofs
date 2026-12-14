import AffineHub101
namespace Array101.Affinity
open Classical Lean.Grind Array101.Hol Array101.Abel
noncomputable section
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {X F Y Z P : List (Map K)}
  {p q a b : Map K} {r s n d k : Nat}

def prod (X Y : List (Map K)) := tidy ((box X Y).map fun v => v.1*v.2)

theorem product : q∈prod X Y ↔ ∃a∈X, ∃b∈Y, a*b=q := by
  simp only [prod,mem_tidy,List.mem_map,mem_box]
  constructor
  · rintro ⟨p,⟨u,v⟩,e⟩
    exact ⟨_,u,_,v,e⟩
  rintro ⟨x,u,y,v,e⟩
  exact ⟨(x,y),⟨u,v⟩,e⟩

theorem together (x : p∈X) (y : q∈Y) : p*q∈prod X Y := product.mpr ⟨p,x,q,y,rfl⟩

def chain (P : List (Map K)) : Nat → List (Map K)
  | 0 => [1]
  | j+1 => prod (chain P j) P

theorem chain_nd (P : List (Map K)) (r : Nat) : (chain P r).Nodup := by
  cases r with
  | zero => simp [chain]
  | succ j => exact clean _

theorem unit_mem (e : (1 : Map K) ∈ P) (r : Nat) : (1 : Map K)∈chain P r := by
  induction r with
  | zero => simp [chain]
  | succ r ih => simpa only [Map.mul_one,chain] using together ih e

theorem first (h : p∈P) : p∈chain P 1 := by
  simpa only [chain,Map.one_mul] using together (show (1:Map K)∈chain P 0 by simp [chain]) h

theorem join_chain (x : p∈chain P r) (y : q∈chain P s) : p*q∈chain P (r+s) := by
  induction s generalizing q with
  | zero =>
    simp only [chain,List.mem_singleton] at y
    simpa only [y,Map.mul_one]
  | succ j ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := product.mp y
    rw [←Map.assoc]
    exact together (ih ha) hb

def reps (X : List (Map K)) (p : Map K) := Hol.select X (fun z => p*z∈X)

theorem extend_fee (nx : X.Nodup) (paid : ∀p∈P, n≤d*(reps X p).length) :
    (prod (prod Y P) X).length*n ≤ d*((prod Y X).length*(quot X).length) := by
  obtain ⟨b,spec⟩ := rep (prod (prod Y P) X)
    (fun z g x => g∈prod Y P ∧ x∈X ∧ g*x=z) (by
      intro z h
      obtain ⟨g,v,x,u,e⟩ := product.mp h
      exact ⟨g,x,v,u,e⟩)
  obtain ⟨a,q⟩ := rep (prod Y P)
    (fun z y p => y∈Y ∧ p∈P ∧ y*p=z) (by
      intro z h
      obtain ⟨g,v,x,u,e⟩ := product.mp h
      exact ⟨g,x,v,u,e⟩)
  let T := prod (prod Y P) X
  let L := tags T (fun t => reps X (a (b t).1).2)
  have many : T.length*n ≤ d*L.length := tagsRich fun _ h => paid _ (q _ (spec _ h).1).2.1
  have nd : L.Nodup := tagsClean (clean _) (fun _ _ => nx.filter _)
  let cost := fun t : Map K × Map K => ((b t.1).1*t.2,t.2⁻¹*(b t.1).2)
  have yes {z} (h : z∈L) :
      cost z ∈ box (prod Y X) (quot X) ∧ (cost z).1*(cost z).2=z.1 := by
    obtain ⟨zt,zk⟩ := tagged.mp h
    obtain ⟨be,bx,eq⟩ := spec _ zt
    obtain ⟨ay,_,e⟩ := q _ be
    obtain ⟨w,g⟩ := select_in zk
    refine ⟨mem_box.mpr ⟨?_,quotient_mem.mpr ⟨_,w,_,bx,rfl⟩⟩,?_⟩
    · exact product.mpr ⟨_,ay,_,g,by rw [←Map.assoc,e]⟩
    change (b z.1).1*z.2*(z.2⁻¹*(b z.1).2)=z.1
    rw [Map.assoc,Map.undo,eq]
  refine Nat.le_trans many (Nat.mul_le_mul_left _ ?_)
  rw [←box_length]
  refine charge nd (fun _ h => (yes h).1) ?_
  intro z hz t ht e
  have zt : z.1=t.1 := by rw [←(yes hz).2,e,(yes ht).2]
  have t := congrArg Prod.fst e
  simp only [cost,zt] at t
  exact Prod.ext zt (Map.cancel_left t)

theorem chain_fee (nx : X.Nodup) (xn : X.length≤n) (np : 0<n)
    (qn : (quot X).length≤k*n) (paid : ∀p∈P, n≤d*(reps X p).length) (r : Nat) :
    (prod (chain P r) X).length ≤ (d*k)^r*n := by
  induction r with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    refine Nat.le_trans ((clean _).length_le_of_subset ?_) xn
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := product.mp hz
    simp only [chain,List.mem_singleton] at ha
    rw [ha,Map.one_mul]; exact hb
  | succ r ih =>
    apply Nat.le_of_mul_le_mul_right _ np
    refine Nat.le_trans (extend_fee (Y:=chain P r) nx paid) ?_
    refine Nat.le_trans (Nat.mul_le_mul_left d (Nat.mul_le_mul ih qn)) ?_
    rw [Nat.pow_succ];grind

theorem power_fee (nx : X.Nodup) (xp : 0<X.length) (xn : X.length≤n)
    (qn : (quot X).length≤k*n) (paid : ∀p∈P, n≤d*(reps X p).length) (r : Nat) :
    (chain P r).length ≤ (d*k)^r*n := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp xp)
  refine Nat.le_trans ?_ (chain_fee nx xn (Nat.lt_of_lt_of_le xp xn) qn paid r)
  exact charge (chain_nd _ _) (fun _ h => together h ha) (fun _ _ _ _ eq => Map.cancel_right eq)

end
end Array101.Affinity
#print axioms Array101.Affinity.power_fee
