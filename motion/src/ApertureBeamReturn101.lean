import ApertureBeamTie101
/- Second-template finite prices and interpolation, all inside the original field; the key density parameter precedes the template cap. -/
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

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Chime (Echoes unlock)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R:K} {d₀:Nat}

open Array101.Palette (RankGrid)
open Array101.Palette.Scale (Orchard rate)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pair_bill (b:Base S) (m:∀x∈l,S x) (M:Nat):
    ∀x∈bill (0::1::l) M,S x:=by
  apply bill_clean b
  intro x k
  rcases List.mem_cons.mp k with rfl|k
  · exact b.zero
  rcases List.mem_cons.mp k with rfl|k
  · exact b.one
  exact m _ k

theorem prices (d:Hull.Chart s t X Y W) (n:s.length≤m) (t₀:Tagged t X Z (fun i=>i∈l))
    (a:F⊆s) (j:Key (Scalar t X) s F):
    ∃u L,u⊆F ∧ Image s t X (bill (0::1::l) m) Z u L:=by
  have price:∀e∈t,∀i,charge X Z (name i e) e.a e.b∈l ∧
      charge X Z (name i e) e.b e.a∈l:=
    fun e v i=>⟨t₀.2 _ v i .A .B,t₀.2 _ v i .B .A⟩
  have p:=fun f:V→K=>interpolate (f:=f) t₀.1 (fun _ m=>Hull.distinct d.2.1 m)
  exact fitted d.1 price n t₀.1 p a j

def Renewed (s:List V) (t:List (Quad V)) (X Z:V→K) (S:K→Prop) (l:List K) (n:Nat):Prop:=
  ∃f:V→K,(∀p,f p≠0) ∧ (∀p∈s,S (f p)) ∧
    Tagged t X (fun p=>Z p*f p) (·∈l) ∧
    Sheet s t X (fun p=>Z p*f p) (Scalar t X) l n

theorem renew (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d z:Nat) (rp:0≤R) (hd:0<d) (b:Base S) :
    ∃N:Nat,0<N ∧ ∀M:Nat,∃l:List K,(∀x∈l,S x ∧ Algebraic K x) ∧
    ∀{s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K},
      N≤s.length→s.length≤M→Raw s t X Y W R→Strong s t d→
      Hull.Full t X Y W→Cash t X Z S→Renewed s t X Z S l z:=by
  obtain ⟨N,h,C,c,p⟩:=Array101.Wave.force law cg bar cp R d (z+4) rp hd (by omega)
  refine ⟨N,h,?_⟩
  intro M
  obtain ⟨l,w,q⟩:=fixed cp M
  let l₀:=bill (0::1::l) M
  let l₁:=(band l₀ 6).filter fun x=>decide (S x)
  let l₂:=bill (0::1::l₁) M
  have a:=closed (characteristic K)
  have a₁:∀x∈l₁,Algebraic K x:=fun _ r=>
    band_clean a (pair_bill a w M) 6 _ (List.mem_filter.mp r).1
  have b₁:∀x∈l₁,S x:=fun _ r=>of_decide_eq_true (List.mem_filter.mp r).2
  refine ⟨l₂,fun x r=>⟨pair_bill b b₁ M _ r,pair_bill a a₁ M _ r⟩,?_⟩
  intro s t X Y Z W low high r j m y
  have see:Hull.Seen s t:=by
    intro e g i
    have mem₀:=r.gr.g.vertices e g
    cases i <;> simp [name,mem₀]
  have chart:Hull.Chart s t X Y W:=⟨see,r.gp,r.sh⟩
  obtain ⟨Z₀,t₀⟩:=q high see r.sh m
  obtain ⟨u,L,_,im⟩:=prices chart high t₀ (List.Subset.refl s) (fun _ _ h=>h)
  have price:Tagged t X Z₀ (fun i=>i∈l₀):=⟨t₀.1,fun e g a b c=>
    bill_cover _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (t₀.2 e g a b c)))⟩
  have h₀:Array101.Wave.Normed s t X (z+4) C:=p low r j
  have uk:∀k:Nat,k≤z+4→∀F:List V,F⊆s→F.Nodup→s.length<k*F.length→Key (Scalar t X) s F:=
    fun _ rk _ i nd sz=>unlock h₀ (by grind) i nd (Nat.le_trans (Nat.le_of_lt sz)
      (Nat.mul_le_mul_right _ rk))
  obtain ⟨f,k,g,tag⟩:=y.refresh b im (uk (2*2) (by omega)) r.gr.nv
    (List.length_pos_iff.mp (by omega)) see price
  have t₁:Tagged t X (fun p=>Z p*f p) (·∈l₁):=⟨tag.1,fun e i a b c=>
    List.mem_filter.mpr ⟨(tag.2 e i a b c).1,decide_eq_true (tag.2 e i a b c).2⟩⟩
  refine ⟨f,k,g,⟨t₁.1,fun e i a b c=>bill_cover _ _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (t₁.2 e i a b c)))⟩,t₁.1,r.gr.nv,
    fun v=>v,fun {q} v=>⟨_,v,fun _ _=>rfl⟩,uk z (by omega),?_⟩
  exact fun F i j=>prices chart high t₁ i j

end Beacon
end
end Aperture101.Motion
