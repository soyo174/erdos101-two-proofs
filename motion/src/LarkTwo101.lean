import LarkFlood101
namespace Array101.Lark
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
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
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}

open Array101.Glass

variable {E:Type} {A₀:E→V→K×K} {F:E→Prop} {q₀:Role} {s₁ s₂:List V}
 {W₀ W₁:List (Quad V)} {d₀ d₁ k₀ k₁ b₀ b₁ c₀ c₁ g₀ q₁ D:Nat}

variable {𝔬:List E} {h₀:E} {X₀ Y₀:E→V→K} {W:E→Quad V→K×K} {𝔨:Nat→Nat}

theorem twice (r:Raw s t x y w R) (g:Strong s t d) (ns:2≤s.length)
    (sp:p∈s) (unk:¬P p) (lo:4*d*count s (fun v=>¬P v)<s.length):
    ∃e∈t,attends e p ∧ wide P e ∧ ∃f∈t,attends f p ∧ wide P f ∧ e≠f:=by
  let U:=Hol.select t (link (·=p))
  have a:=g (·=p)
  have j:=Abel.cntSplit s (·=p)
  rw [singlemem r.gr.nv sp,Nat.one_mul] at a
  rw [singlemem r.gr.nv sp] at j
  have b:s.length≤2*d*U.length:=by
    rw [Nat.mul_assoc];unfold U;change _≤2*(d*count _ _);omega
  have info (e:Quad V) (he:e∈U): attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in he;rw [←eq];exact chosen i e
  let H:=Hol.select s (fun v=>¬P v)
  have pair(e:Quad V):∃q:V,e∈U→q∈H ∧ attends e q ∧ (q=p→wide P e):=by
    by_cases u:e∈U
    · by_cases k:∃q,attends e q∧q≠p∧¬P q
      · obtain ⟨q,z,v,m⟩:=k
        exact ⟨q,fun _=>⟨selected.mpr ⟨incident_mem r.gr (select_in u).1 z,m⟩,z,
          fun a=>False.elim (v a)⟩⟩
      have t(i:Role)(m:name i e≠p):P (name i e):=Classical.byContradiction
        (fun h=>k ⟨_,chosen i _,m,h⟩)
      have d(i j:Role)(n:i≠j):name i e≠name j e:=role_distinct
        (r.gr.g.properE _ (select_in u).1) n
      refine ⟨p,fun _=>⟨selected.mpr ⟨sp,unk⟩,info _ u,fun _=>?_⟩⟩
      have ab:=d .A .B (by simp)
      have ac:=d .A .C (by simp)
      have bc:=d .B .C (by simp)
      by_cases h:name .A e=p
      · exact ⟨.B,.C,by simp,t _ (by grind),t _ (by grind)⟩
      by_cases j:name .B e=p
      · exact ⟨.A,.C,by simp,t _ h,t _ (by grind)⟩
      exact ⟨.A,.B,by simp,t _ h,t _ j⟩
    exact ⟨p,fun h=>False.elim (u h)⟩
  let f:=fun e=>(pair e).choose
  have y(e)(he:e∈U):f e∈H ∧ attends e (f e) ∧ (f e=p→wide P e):=(pair e).choose_spec he
  apply Classical.byContradiction
  intro no
  have k:U.length≤H.length:=by
    refine charge (f:=f) (r.gr.nd.sublist List.filter_sublist) (fun _ h=>(y _ h).1) ?_
    intro e he i hi eq
    by_cases q:f i=p
    · exact Classical.byContradiction (fun v=>no ⟨e,(select_in he).1,info _ he,
        (y _ he).2.2 (eq.trans q),i,(select_in hi).1,info _ hi,(y _ hi).2.2 q,v⟩)
    have z₁:attends e (f i):=eq ▸ (y _ he).2.1
    exact Variation.two_labels r.gr r.sh r.gp (select_in he).1 (select_in hi).1 z₁
      (y _ hi).2.1 (info _ he) (info _ hi) q
  have c:=Nat.le_trans b (Nat.mul_le_mul_left _ k)
  change s.length≤2*d*count s (fun v=>¬P v) at c
  rw [Nat.mul_assoc] at lo c
  omega

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem panels (he:wide (known 𝔬 X₀ Y₀ k) e):
    ∃L:List (K×K),L.length≤2*k ∧
      ∀h∈𝔬,wide (seen L (X₀ h) (Y₀ h)) e:=by
  obtain ⟨i,j,n,a,b⟩:=he
  refine ⟨bank 𝔬 (seenBy X₀ Y₀ (name i e))++bank 𝔬 (seenBy X₀ Y₀ (name j e)),?_,?_⟩
  · rw [List.length_append,Nat.two_mul]
    exact Nat.add_le_add a b
  exact fun g hg=>⟨i,j,n,List.mem_append.mpr (.inl (owns hg (seenBy _ _ _))),
    List.mem_append.mpr (.inr (owns hg (seenBy _ _ _)))⟩

theorem escape (g:Gallery 𝔬 s t X₀ Y₀ W R)
    (h:p∈s) (raw:Raw s t x y w R) (st:Strong s t d) (ns:2≤s.length)
    (l:4*d*count s (fun v=>¬known 𝔬 X₀ Y₀ k v)<s.length):
    known 𝔬 X₀ Y₀ (k+((2*(2*k))^2)^2) p:=by
  by_cases u:known 𝔬 X₀ Y₀ k p
  · exact Nat.le_trans u (Nat.le_add_right ..)
  obtain ⟨e,he,i,j,f,hf,a,b,n⟩:=twice raw st ns h u l
  obtain ⟨L,l,r⟩:=panels j
  obtain ⟨M,m,s⟩:=panels b
  have z:=knot_size (m:=2*k) (L:=L++M) (by simp;omega)
  apply Nat.le_trans _ (Nat.le_trans z (Nat.le_add_left ..))
  apply (OrderCut.nodup _ _).length_le_of_subset
  intro v hv
  obtain ⟨q,hq,rfl⟩:=bank_in.mp hv
  obtain ⟨i₀,j₀,c₀,d₀,u₀⟩:=r q hq
  obtain ⟨i₁,j₁,c₁,d₁,u₁⟩:=s q hq
  exact spot (L:=L++M) (g q hq) he
    ⟨i₀,j₀,c₀,List.mem_append.mpr (.inl d₀),List.mem_append.mpr (.inl u₀)⟩ i hf
    ⟨i₁,j₁,c₁,List.mem_append.mpr (.inr d₁),List.mem_append.mpr (.inr u₁)⟩ a n

theorem coordinate (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (rp:0≤R) (dp:0<d) (bp:0<B):
    ∃m:Nat,∀k:Nat,∃q:Nat, k≤q ∧
    ∀{E:Type} {T:List E} {s:List V} {t:List (Quad V)} {X Y:E→V→K} {W:E→Quad V→K×K},
      ∀z∈T,m≤s.length→Gallery T s t X Y W R→Strong s t d→
      s.length≤B*count s (known T X Y k)→∀p∈s,known T X Y q p:=by
  obtain ⟨m,v⟩:=flood law cg bar cp R d B rp dp bp
  refine ⟨m+2,?_⟩
  intro k
  obtain ⟨q,g,a⟩:=v k
  refine ⟨q+((2*(2*q))^2)^2,by omega,?_⟩
  intro E T s t X Y W z hz n g c h p hp
  exact escape g hp (g _ hz) c (by omega) (a _ hz (by omega) g c h)

end
end Array101.Lark

#print axioms Array101.Lark.coordinate