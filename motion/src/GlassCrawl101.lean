import GlassCouncil101
import GlassSingle101
namespace Array101.Glass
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


def Next (V:Type) (R C:K) (B m d:Nat) (F:List (K×K)→List (K×K)):=
  ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {L:List (K×K)},
    Kit s t x y w R C B m L → Strong s t d → (∃p∈s,¬seen L x y p) → extra x y s L (F L)

theorem proceeds (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R C:K) (B d:Nat) (hd:0<d) (bp:0<B):
    ∃N:Nat,∀m:Nat,N≤m→∃q:Nat,∃F:List (K×K)→List (K×K),
      (∀L,L.length≤2*m→(F L).length≤q) ∧ Next V R C B m d F:=by
  have h:0<4*toll d B:=by unfold toll;repeat' first|apply Nat.mul_pos|omega
  obtain ⟨N,u⟩:=many law cg bar cp R C B (4*toll d B) h rotations
  refine ⟨N+2*d*B,?_⟩
  intro m v
  obtain ⟨q,F,a,g⟩:=u m (by omega)
  refine ⟨q+((2*m)^2)^2,fun L=>F L++knot L,fun L h=>by
      rw [List.length_append];exact Nat.add_le_add (a L) (knot_size h),?_⟩
  intro s t x y W L z str unknown
  by_cases b:extra x y s L (knot L)
  · obtain ⟨p,h,n,u⟩:=b
    exact ⟨p,h,n,List.mem_append.mpr (.inr u)⟩
  obtain ⟨k,h₀,s₀⟩:=choose_spoke z bp (by omega) str unknown b
  obtain ⟨p,h,n,w⟩:=g k h₀ z s₀
  exact ⟨p,h,n,List.mem_append.mpr (.inl w)⟩

def crawl {I:Type} (F:List I→List I) (L:List I) : Nat→List I
  | 0=>L
  | n+1=>L++(F L).flatMap (fun q=>crawl F (q::L) n)

def amount (m k:Nat):Nat→Nat
  | 0=>2*m
  | n+1=>2*m+k*amount m k n

theorem flat_cost {I:Type} {f:I→List I} (L:List I) (big:∀q,(f q).length≤n):
    (L.flatMap f).length≤L.length*n:=by
  induction L with
  | nil=>simp
  | cons q l ih=>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have:=big q
    omega

theorem cost {I:Type} {F:List I→List I}
    (ub:∀L,L.length≤2*m→(F L).length≤k) {L:List I} (cap:L.length+n≤2*m):
    (crawl F L n).length≤amount m k n:=by
  induction n generalizing L with
  | zero=>rw [crawl,amount];omega
  | succ n ih=>
    rw [crawl,amount,List.length_append]
    refine Nat.add_le_add (by omega) ?_
    exact Nat.le_trans (flat_cost (F L) (fun q=>ih (L:=q::L) (by simp;omega)))
      (Nat.mul_le_mul_right _ (ub _ (by omega)))

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem raise_count (nd:s.Nodup) (a:p∈s) (h:¬seen L x y p):
    count s (seen L x y)+1≤count s (seen (sky x y p::L) x y):=by
  let U:=Hol.select s (seen L x y)
  have n:p∉U:=fun b=>h (select_in b).2
  have t:(p::U).Nodup:=List.nodup_cons.mpr ⟨n,nd.sublist List.filter_sublist⟩
  refine t.length_le_of_subset ?_
  intro i h
  rcases List.mem_cons.mp h with rfl|u
  · exact selected.mpr ⟨a,List.mem_cons_self⟩
  exact selected.mpr ⟨(select_in u).1,List.mem_cons_of_mem _ (select_in u).2⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Next.done {F:List (K×K)→List (K×K)} (u:Next V R C B m d F)
    (g:Kit s t x y w R C B m L) (a:Strong s t d)
    (room:L.length+n≤2*m) (paid:m≤count s (seen L x y)+n):
    ∀i∈s,seen (crawl F L n) x y i:=by
  induction n generalizing L with
  | zero=>
    have ub:=Abel.cntSplit s (seen L x y)
    have len:=g.len
    intro i hi
    rw [crawl]
    apply Classical.byContradiction
    intro no
    have h:0<count s (fun j=>¬seen L x y j):=List.length_pos_of_mem (selected.mpr ⟨hi,no⟩ :
      i∈Hol.select s (fun j=>¬seen L x y j))
    omega
  | succ n ih=>
    intro i hi
    rw [crawl]
    by_cases b:seen L x y i
    · exact List.mem_append.mpr (.inl b)
    obtain ⟨p,hp,h,j⟩:=u g a ⟨i,hi,b⟩
    have k:=raise_count g.raw.gr.nv hp h
    have mass:=Nat.le_trans g.mass (Nat.mul_le_mul_left _ (Nat.le_of_succ_le k))
    have g':Kit s t x y w R C B m (sky x y p::L):=
      ⟨g.raw,g.len,by simp;omega,mass,g.lift,g.pos⟩
    refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,j,?_⟩))
    exact ih g' (by simp;omega) (by omega) i hi

/-- A positive proportion of arbitrary true points, not necessarily chosen by roles,
controls every point of an expanding chart, with finite list size depending on its order. -/
theorem recover (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (B d:Nat) (r:0≤R) (bp:0<B) (hd:0<d):
    ∃N:Nat,∀m:Nat,N≤m→∃q:Nat,∃F:List (K×K)→List (K×K),
      (∀L,L.length≤m→(F L).length≤q) ∧
      ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {L:List (K×K)},
        Raw s t x y w R → Strong s t d → s.length=m → L.length≤m →
        m≤B*count s (fun p=>sky x y p∈L) → ∀p∈s, sky x y p∈F L:=by
  obtain ⟨n,_,C,j,u⟩:=force law cg bar cp R d B r hd bp
  obtain ⟨N,k⟩:=proceeds law cg bar cp R C B d hd bp
  refine ⟨n+N,?_⟩
  intro m big
  obtain ⟨q,F,l,w⟩:=k m (by omega)
  refine ⟨amount m q m,fun L=>crawl F L m,fun L b=>cost l (by omega),?_⟩
  intro s t x y z L raw g len ub h
  have j':s.length≤B*count s (seen L x y):=Nat.le_trans (Nat.le_of_eq len) h
  exact Next.done w ⟨raw,len,by omega,j',u (by omega) raw g,j⟩ g (by omega) (Nat.le_add_left ..)

end
end Array101.Glass

#print axioms Array101.Glass.recover
