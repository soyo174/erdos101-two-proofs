import ReedParallel101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {I₀ J₀:Nat×Nat} {a₀ b₀:V} {M₀:List (Nat×Nat)}

def both (T:List (Quad V)) (S:Quad V→K×K) (H δ:K) (i:Nat×Nat) (a b:V):=
  left (select T (code H δ S i)) a ∧ right (select T (code H δ S i)) b

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem noticed (q:Raw s T x y w R)
    (a:both T S H δ I₀ a₀ b₀):
    meet (select T (code H δ S I₀)) a₀ ∧ meet (select T (code H δ S I₀)) b₀ ∧
    a₀∈s ∧ (∃e∈T,∃f∈T, (a₀=e.a ∨ a₀=e.b) ∧ (b₀=f.c ∨ b₀=f.d)):=by
  obtain ⟨⟨e,he,h⟩,⟨f,hf,g⟩⟩:=a
  have p:∃i:Role,a₀=name i e:=by rcases h with h|h;exact ⟨.A,h⟩;exact ⟨.B,h⟩
  have r:∃i:Role,b₀=name i f:=by rcases g with g|g;exact ⟨.C,g⟩;exact ⟨.D,g⟩
  refine ⟨⟨e,he,p⟩,⟨f,hf,r⟩,?_,e,(select_in he).1,f,(select_in hf).1,h,g⟩
  obtain ⟨i,rfl⟩:=p
  exact Meadow.seen q (select_in he).1 i

theorem skew (q:Raw s T x y w R) (a:both T S H δ I₀ a₀ b₀):x a₀+1≤x b₀:=by
  obtain ⟨_,_,_,e,u,f,v,b,c⟩:=noticed q a
  have lo:x e.a+1≤x e.b:=(q.gp _ u _ u).1
  have mi:x e.b+1≤x f.c:=(q.gp _ u _ v).2.1
  have hi:x f.c+1≤x f.d:=(q.gp _ v _ v).2.2
  grind

theorem close (q:Raw s T x y w R) (p:0<δ) (r:wide R<(B:K)) (h:Align T x S δ)
    (a:both T S H δ I₀ a₀ b₀) (b:both T S H δ J₀ a₀ b₀):
    I₀.1≤J₀.1+B ∧ I₀.2≤J₀.2+B:=by
  obtain ⟨i,j,k,_⟩:=noticed q a
  obtain ⟨i',j',_⟩:=noticed q b
  have u:=touch q h j j'
  have v:=touch q h i i'
  have w:=touch q h i' i
  have z:=touch q h j' j
  have l:=angle p (q.bx _ k) (skew q a) u (by grind) v (by grind)
  exact ⟨rung_le p r l.1,rung_le p r l.2⟩

theorem bill (q:Raw s T x y w R) (p:0<δ) (r:wide R<(B:K)) (h:Align T x S δ)
    (l:M₀.Nodup) (a₀ b₀:V) :
    count M₀ (fun i=>both T S H δ i a₀ b₀)≤budget B:=by
  let u:=select M₀ (fun i=>both T S H δ i a₀ b₀)
  change u.length≤budget B
  by_cases a:u=[]
  · rw [a];simp
  obtain ⟨j,m⟩:=List.exists_mem_of_ne_nil u a
  rw [←square_length (B:=B) j]
  apply (l.sublist (show u.Sublist M₀ from List.filter_sublist)).length_le_of_subset
  intro i z
  have up:=close q p r h (select_in z).2 (select_in m).2
  have lo:=close q p r h (select_in m).2 (select_in z).2
  exact mem_box.mpr ⟨in_band up.1 lo.1,in_band up.2 lo.2⟩

end
end Array101.Reed
#print axioms Array101.Reed.bill