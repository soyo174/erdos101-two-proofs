import ApertureCurtain101
/- Transport the projected physical polynomial to the bounded full frame, uniformly on a simultaneous limit. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}


abbrev Panel (m:Nat):=(Fin m×Bool)⊕Role

def hue (n:Nat) (F:ChartCoef K) (c:Code m→K) (i:Trio) (p:Fin m×Bool→K):K:=
  ink n [true,false] (behind F i) (rays c p)

def portrait (n:Nat) (F:ChartCoef K) (c:Code m→K) (u:Panel m→K):K:=
  ink n (fingers [true,false]) F (Sum.elim
    (rays c (fun i=>u (.inl i))) (fun i=>u (.inr i)))

variable {c₁:Code m→K}

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem hue_poly (n:Nat) (F:ChartCoef K) (c:Code m→K) (i:Trio):Polished (hue n F c i):=by
  exact (tint_ink n _ _).replace (g:=fun p=>rays c p)
    (rays_good (G:=fun _=>c) (P:=id) (fun _=>.lit _) (fun j=>.coord j))

theorem portrait_eval (n k:Nat) (F:ChartCoef K) (c:Code m→K) (e:Quad V):
    portrait n F c (face k X σ₀ τ₀ e)=stained (hue n F c) k n X σ₀ τ₀ e:=by
  simp only [portrait,ink,fingers,face,List.map_cons,List.map_nil,Sum.elim_inr,
    Sum.elim_inl,stained,hue,lacquer,prism,script,behind]

theorem portrait_poly (n:Nat) (F:ChartCoef K):
    Polished (fun v:Code m⊕Panel m→K=>portrait n F (fun i=>v (.inl i)) (fun i=>v (.inr i))):=by
  apply (tint_ink n (fingers [true,false]) F).replace
    (g:=fun v:Code m⊕Panel m→K=>Sum.elim
      (rays (fun i=>v (.inl i)) (fun i=>v (.inr (.inl i)))) (fun i=>v (.inr (.inr i))))
  rintro (i|i)
  · exact rays_good (G:=fun (v:Code m⊕Panel m→K) i=>v (.inl i)) (P:=fun (v:Code m⊕Panel m→K) i=>v (.inr (.inl i)))
      (fun _=>.coord _) (fun _=>.coord _) i
  exact .coord _

end algebra

theorem portrait_live (a:∀v:Bool→K,∃p:Fin m×Bool→K,rays c₁ p=v)
    (g:∃i∈ilist n 5,F i≠0):∃i∈cube n,∃p,hue n F c₁ i p≠0:=by
  obtain ⟨i,hi,v,t⟩:=rub_nonzero (ℓ:=[true,false]) (n:=n) (f₄:=F) (by simp) g
  obtain ⟨p,h⟩:=a v
  exact ⟨i,hi,p,by unfold hue;rw [h];exact t⟩

theorem portrait_coupled (n:Nat) (F:ChartCoef K):Coupled (portrait (m:=m) n F):=by
  intro P Q c z u v
  apply (portrait_poly (m:=m) n F).limit (P₂:=fun j=>Sum.elim (P j) (Q j)) (a₂:=Sum.elim c z)
  rintro (i|i)
  · exact u _
  exact v _

theorem portrait_row (r:Raw s t X Y W R) (fr:Frame s t X Y₀ J R)
    (l:ArrayLift t X (List.finRange (m+1)) Y₀ σ₀ τ₀ L)
    (a:∀i∈s,Y i=survey c₁ (Y₀ i)) (v:e₁∈t) (F:ChartCoef K) (k n:Nat):
    portrait n F c₁ (face k X σ₀ τ₀ e₁)=script n F (row5 k X W e₁):=by
  obtain ⟨u,w⟩:=image_at r fr l a v
  simp only [portrait,ink,fingers,face,List.map_cons,List.map_nil,Sum.elim_inr,
    Sum.elim_inl,row5,u,w]

end Ridge
end
end Aperture101.Motion
