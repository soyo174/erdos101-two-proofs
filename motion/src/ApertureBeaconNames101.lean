import ApertureBeaconMenu101
/- Uniform menu, independent of label type, incidences, multiplicity or vertex names. Only the order bound is fixed. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

variable {a:V→I} {b:I→V}
def rename (a:V→I) (e:Quad V):Quad I:=⟨a e.a,a e.b,a e.c,a e.d⟩

theorem renamed (a:V→I) (e:Quad V) (i:Role): name i (rename a e)=a (name i e):=by
  cases i <;> rfl

theorem back (h:Seen s t) (v:∀p∈s,b (a p)=p) (m:e∈t):
    rename b (rename a e)=e:=by
  have A:=v _ (h e m .A);have B:=v _ (h e m .B)
  have C:=v _ (h e m .C);have D:=v _ (h e m .D)
  simp only [name] at A B C D
  simp only [rename,A,B,C,D]

theorem renamed_scalar {z:I→K} (h:Seen s t) (v:∀p∈s,b (a p)=p)
    (q:Scalar t X Z) (i:∀p∈s,z (a p)=Z p):
    Scalar (t.map (rename a)) (X ∘ b) z:=by
  obtain ⟨S,T,m⟩:=q
  refine ⟨S ∘ rename b,T ∘ rename b,?_⟩
  intro f k j
  obtain ⟨e,ne,rfl⟩:=List.mem_map.mp k
  simp only [Function.comp_apply,back h v ne,renamed,i _ (h e ne j),v _ (h e ne j)]
  exact m e ne j

theorem renamed_shines (h:Seen s t) (v:∀p∈s,b (a p)=p) (k:Shines t X Y W):
    Shines (t.map (rename a)) (X ∘ b) (Y ∘ b) (W ∘ rename b):=by
  intro f m p l
  obtain ⟨e,ne,rfl⟩:=List.mem_map.mp m
  have c:∃i:Role,p=a (name i e):=by
    rcases l with l|l|l|l
    · exact ⟨.A,l⟩
    · exact ⟨.B,l⟩
    · exact ⟨.C,l⟩
    · exact ⟨.D,l⟩
  obtain ⟨i,rfl⟩:=c
  simp only [Function.comp_apply,back h v ne,v _ (h e ne i)]
  exact shine k ne i

theorem renamed_full (h:Seen s t) (v:∀p∈s,b (a p)=p) (q:Hull.Full t X Y W):
    Hull.Full (t.map (rename a)) (X ∘ b) (Y ∘ b) (W ∘ rename b):=by
  rintro r ⟨S,k⟩
  let r₀:Mode V K:=⟨r.u ∘ a,r.v ∘ a⟩
  have f:Fits t X W r₀:=by
    refine ⟨S ∘ rename a,?_⟩
    intro e m i
    have l:=k _ (List.mem_map_of_mem (f:=rename a) m) i
    simp only [Function.comp_apply,back h v m,renamed,v _ (h e m i)] at l
    exact l
  obtain ⟨Z,h₀,h₁,h₂⟩:=q r₀ f
  refine ⟨Z ∘ b,renamed_scalar h v h₀ ?_,renamed_scalar h v h₁ ?_,renamed_scalar h v h₂ ?_⟩
  all_goals intro p m;simp only [Function.comp_apply,v p m,r₀]

theorem renamed_price (h:Seen s t) (v:∀p∈s,b (a p)=p)
    (k:PricedBy l (t.map (rename a)) (X ∘ b)):PricedBy l t X:=by
  obtain ⟨Z,z,h₀⟩:=k
  refine ⟨Z ∘ a,fun _=>z _,?_⟩
  intro e m i j k
  have l:=h₀ _ (List.mem_map_of_mem (f:=rename a) m) i j k
  simp only [charge,Ratio,renamed,Function.comp_apply,v _ (h e m i),
    v _ (h e m j),v _ (h e m k)] at l
  exact l

def constellation (M:Nat):List (Quad Nat):=
  (List.range M).flatMap fun a=>(List.range M).flatMap fun b=>
  (List.range M).flatMap fun c=>(List.range M).map fun d=>⟨a,b,c,d⟩

theorem constellation_cover {M:Nat} {a:V→Nat} (h:Seen s t) (l:∀p∈s,a p<M):
    t.map (rename a)⊆constellation M:=by
  intro f m
  obtain ⟨e,k,rfl⟩:=List.mem_map.mp m
  have i:=fun j=>List.mem_range.mpr (l _ (h e k j))
  exact List.mem_flatMap.mpr ⟨_,i .A,List.mem_flatMap.mpr ⟨_,i .B,
    List.mem_flatMap.mpr ⟨_,i .C,List.mem_map.mpr ⟨_,i .D,rfl⟩⟩⟩⟩

theorem fixed [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (cp:Supremum K) (M:Nat):
    ∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{V:Type} {s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
    s.length≤M→Seen s t→Shines t X Y W→Hull.Full t X Y W→PricedBy l t X:=by
  obtain ⟨l,q,m⟩:=pool cp (constellation M)
  refine ⟨l,q,?_⟩
  intro V s t X Y W z h g f
  by_cases e:∃p,p∈s
  · obtain ⟨p,_⟩:=e
    let a:V→Nat:=fun x=>s.idxOf x
    let b:Nat→V:=fun n=>s[n]?.getD p
    have i:∀x∈s,a x<s.length:=fun _ j=>List.idxOf_lt_length_iff.mpr j
    have v:∀x∈s,b (a x)=x:=by
      intro x j
      unfold b
      rw [List.getElem?_eq_getElem (i x j)]
      exact List.getElem_idxOf (i x j)
    have u:=constellation_cover (M:=M) h (fun x j=>Nat.lt_of_lt_of_le (i x j) z)
    exact renamed_price h v (m _ u _ _ _ (renamed_shines h v g) (renamed_full h v f))
  · refine ⟨fun _=>1,fun _=>by grind,?_⟩
    intro i j
    exact False.elim (e ⟨_,h i j .A⟩)

end Beacon
end
end Aperture101.Motion
