import AffineBase101
namespace Array101.Affinity
open Classical Lean.Grind Array101.Hol Array101.Abel Array101.Abel.Palette
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {U V : List K} {F : List (Map K)} {a b : Map K} {n d : Nat}

def hits (U V : List K) (f : Map K) := count U (fun x => f.atX x ∈ V)

def denseCap (d : Nat) := 2*(6*d)*(6*d)*(6*d)

def coord (n : Nat) (c : Bool) (V : List K) (y : K) :=
  if c then rank V y else n-1-rank V y

omit [OrderedRing K] [Field K] in
theorem coord_ok {u v : K} {c : Bool} (vn : V.length≤n) (h : u∈V) (g : v∈V) :
    coord n c V u < n ∧
    (coord n c V u=coord n c V v → u=v) ∧
    ((c=true ∧ u<v ∨ c=false ∧ v<u) → coord n c V u < coord n c V v) := by
  have up := rank_bound h
  have vp := rank_bound g
  have a : u<v → rank V u < rank V v := before h
  have b : v<u → rank V v < rank V u := before g
  have e : rank V u=rank V v → u=v := rank_exact h g
  cases c <;> simp only [coord] <;> grind

def seats (U V : List K) (F : List (Map K)) :=
  Hol.select (box F U) (fun z => z.1.atX z.2 ∈ V)

theorem slopes {c : Bool} (un : U.length≤n) (vn : V.length≤n)
    (sign : ∀f∈F, (c=true ∧ 0<f.m ∨ c=false ∧ f.m<0)) :
    Graphs (seats U V F) F Prod.fst (fun p => rank U p.2)
      (fun p => coord n c V (p.1.atX p.2)) n := by
  have read (i : Map K × K) (h : i∈seats U V F) :
      i.1∈F ∧ i.2∈U ∧ i.1.atX i.2∈V := by
    obtain ⟨e,q⟩ := select_in h
    exact ⟨(mem_box.mp e).1,(mem_box.mp e).2,q⟩
  have grows (f : Map K) (b : f∈F) (x y : K) (h : x<y)
      (u : f.atX x ∈ V) (v : f.atX y∈V) :
      coord n c V (f.atX x)<coord n c V (f.atX y) := by
    apply (coord_ok vn u v).2.2
    unfold Map.atX
    cases sign _ b with
    | inl a => have := OrderedRing.mul_pos a.2 (show 0<y-x by grind); grind
    | inr a => have := OrderedRing.mul_pos (show 0< -f.m by grind)
                   (show 0<y-x by grind); grind
  constructor
  · intro i hi
    obtain ⟨f,e,h⟩ := read i hi
    exact ⟨f,Nat.lt_of_lt_of_le (rank_bound e) un,(coord_ok (c:=c) vn h h).1⟩
  · rintro ⟨f,x⟩ a ⟨g,y⟩ b eq ne
    change f=g at eq
    subst g
    have xne : x≠y := fun h => ne (by rw [h])
    obtain ⟨u,v,w⟩ := read _ a
    obtain ⟨_,q,t⟩ := read _ b
    by_cases lt : x<y
    · exact .inl ⟨before v lt,grows _ u x y lt w t⟩
    have m : y<x := by grind
    exact .inr ⟨before q m,grows _ u y x m t w⟩
  intro i hi j hj p hp q hq ij pq lt ip hv jq hw
  obtain ⟨_,u,v⟩ := read i hi
  obtain ⟨_,a,b⟩ := read j hj
  obtain ⟨_,l,k⟩ := read p hp
  obtain ⟨_,m,w⟩ := read q hq
  have e := (coord_ok (c:=c) vn v k).2.1 hv
  have g := (coord_ok (c:=c) vn b w).2.1 hw
  rw [←rank_exact u l ip] at e
  rw [←rank_exact a m jq,←ij,←pq] at g
  exact Map.pair e g (fun h => Nat.ne_of_lt lt (congrArg _ h))

theorem graph_count {E T : Type} {t : List E} {s : List T} {g : E → T}
    {x y : E → Nat} (nd : t.Nodup) (h : Graphs t s g x y n) (dp : 0<d)
    (wide : 6*d≤n) (size : s.length*n ≤ d*t.length) :
    s.length ≤ 6*d*(6*d)*(6*d)*n := by
  let k := 6*d
  have kp : 0<k := by unfold k; omega
  have np : 0<n := Nat.lt_of_lt_of_le kp wide
  have w := Nat.div_mul_le_self (n+n) k
  have f := Nat.mul_le_mul_right k (far (k:=k) nd h kp)
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at f
  have a := Nat.le_trans f (Nat.mul_le_mul_left _ (show (n+n)/k*k+k≤3*n by omega))
  have b := Nat.mul_le_mul_right k (near (k:=k) nd h)
  have c := Nat.mul_le_mul_right 6 size
  rw [←cntSplit t (advance t g x y k)] at c
  apply Nat.le_of_mul_le_mul_right _ np
  unfold k at *
  grind

theorem positive_count {c : Bool} (un : U.length≤n) (vn : V.length≤n)
    (nd : U.Nodup) (nf : F.Nodup) (dp : 0<d) (wide : 6*d≤n)
    (sign : ∀f∈F, (c=true ∧ 0<f.m ∨ c=false ∧ f.m<0))
    (rich : ∀f∈F, n≤d*hits U V f) :
    F.length ≤ 6*d*(6*d)*(6*d)*n := by
  have hd : (seats U V F).Nodup := (cleanBox nf nd).filter _
  refine graph_count hd (slopes un vn sign) dp wide ?_
  have eq : (seats U V F).length = mass F U (fun f u => f.atX u∈V) :=
    (table F U (fun f u => f.atX u∈V)).symm
  rw [eq,← total_flat F n]
  unfold mass
  rw [←total_const]
  exact total_mono _ rich

theorem linear (un : U.length≤n) (vn : V.length≤n)
    (nd : U.Nodup) (nf : F.Nodup) (dp : 0<d) (wide : 6*d≤n)
    (rich : ∀f∈F, n≤d*hits U V f) :
    F.length ≤ denseCap d*n := by
  let p := fun f : Map K => 0 < f.m
  let q := fun f => ¬p f
  have cut (b : Map K → Prop) (c : Bool)
      (sg : ∀f, b f → (c=true ∧ 0<f.m ∨ c=false ∧ f.m<0)) :
      count F b ≤ 6*d*(6*d)*(6*d)*n := by
    apply positive_count (F:=Hol.select F b) (c:=c) un vn nd (nf.filter _) dp wide
    · exact fun _ h => sg _ (select_in h).2
    exact fun _ h => rich _ (select_in h).1
  have a := cut p true (fun _ h => .inl ⟨rfl,h⟩)
  have b := cut q false (fun f h => .inr ⟨rfl,by have := f.nz;unfold q p at h;grind⟩)
  rw [← cntSplit F p, show denseCap d*n=2*(6*d*(6*d)*(6*d)*n) by unfold denseCap;grind]
  exact Nat.le_trans (Nat.add_le_add a b) (by omega)

end
end Array101.Affinity
#print axioms Array101.Affinity.linear
