import PearlRoots101
namespace Array101.Pearl
open Aperture101.Motion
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
variable {V K : Type} [Field K] 
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I Q D B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
variable {J:V→Jet K}
variable {u₀ v₀ a₀ b₀ c₀ d₀ f₀ g₀ x₀ y₀ r₀ :K}

def tangent (k:Nat) (x y:V→K) (w:Quad V→K×K) (u v a b c d f g:K) (e:Quad V):Prop:=
  let i:=pick k .D e
  yfield v c d f g (x i) (y i)=(w e).1*xfield u a b f g (x i) (y i)

def bad (k:Nat) (x y:V→K) (J:V→Jet K) (c u v:K) (e:Quad V):Prop:=
  ∀i:Role,i≠.D→
  let z:=pick k i e
  (J z).dy*(c*x z+u)=(J z).dx*(c*y z+v)

theorem four {l:List V} (u:ThinLines s (point x y)) (nd:l.Nodup) (rs:l⊆s)
    (hp:a₀≠0∨b₀≠0∨c₀≠0) (p:∀i∈l,a₀*x i+b₀*y i+c₀=0): l.length≤4:=by
  cases l with
  | nil=>simp
  | cons i l=>
    cases l with
    | nil=>simp
    | cons j l=>
      have mi:i∈i::j::l:=by simp
      have mj:j∈i::j::l:=by simp
      have ne:i≠j:=by intro q;exact (List.nodup_cons.mp nd).1 (by rw [q];simp)
      have r:=u _ (rs mi) _ (rs mj) ne
      rw [pop_filter] at r
      refine Nat.le_trans (nd.length_le_of_subset ?_) r
      intro z h
      refine Abel.selected.mpr ⟨rs h,?_⟩
      rw [coord_expr]
      exact lined hp (p _ mi) (p _ mj) (p _ h)

def fixed (x y:V→K) (u v a b c d f g:K) (i:V):Prop:=
  xfield u a b f g (x i) (y i)=0 ∧ yfield v c d f g (x i) (y i)=0

theorem twelve (h:ThinLines s (point x y)) (ns:s.Nodup)
    (n:live u₀ v₀ a₀ b₀ c₀ d₀ f₀ g₀):
    (select s (fixed x y u₀ v₀ a₀ b₀ c₀ d₀ f₀ g₀)).length≤12:=by
  let L:=select s (fixed x y u₀ v₀ a₀ b₀ c₀ d₀ f₀ g₀)
  let z:=fun i=>f₀*x i+g₀*y i
  have subL:L.Sublist s:=List.filter_sublist
  obtain ⟨l,b,r⟩:=root_list (characteristic u₀ v₀ a₀ b₀ c₀ d₀ f₀ g₀)
  have i:∀p∈L,z p∈l:=by
    intro p m
    obtain ⟨_,h₁,h₂⟩:=select_in m
    exact r _ (spectrum h₁ h₂)
  have cap (q:K) (_:q∈l):(block L z q).length≤4:=by
    obtain ⟨A,B,C,a,f⟩:=slice n q
    have d:(block L z q).Sublist s:=OrderCut.sub.trans subL
    apply four h (ns.sublist d) d.subset a
    intro p m
    obtain ⟨j,e⟩:=select_in m
    obtain ⟨_,h₁,h₂⟩:=select_in j
    exact f _ _ h₁ h₂ e
  have w:=Nat.le_trans (OrderCut.complete L i) (total_le _ _ 4 cap)
  change L.length≤12
  change l.length≤3 at b
  omega

omit [Field K] in
theorem thirteen {D n p Q:Nat} (b:n^2≤D*p) (h:13*(D*Q)+1≤n):
    Q*(13*n)≤p:=by
  by_cases d:D=0
  · rw [d,Nat.zero_mul] at b
    have := Nat.pow_pos (show 0<n by omega) (n:=2)
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero d)
  rw [Nat.pow_two] at b
  have t:D*(Q*(13*n))=(13*(D*Q))*n:=by grind
  rw [t];exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) b

end
end Array101.Pearl
#print axioms Array101.Pearl.twelve
#print axioms Array101.Pearl.thirteen
