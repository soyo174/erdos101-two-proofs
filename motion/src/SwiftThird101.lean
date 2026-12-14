import SwiftGrid101
namespace Array101.Swift
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v i j : K}
  {l l' : List K}

variable {P Q H D:Pen K} {p q o:Mark K} {Y:K→K}

variable {g:Role→Mark K} {i₁ i₂ i₃:Role} {σ τ ρ η:K}

variable {X Z Y₁ Y₂:Pen K} {α β ψ φ:K}


theorem Pen.three (P:Pen K):P 3=0:=by rw [show (3:K)=2+1 by grind,P.add,P.one,P.two];grind

theorem Sec.diff {G A J E:K} (k:Sec w z G A a b c J E)
    (p:P w=α) (q:P z=β) (i:P α=0) (j:P β=0)
    (m:P G=0) (n:P A=0) (r:P a=0) (s:P b=0) (t:P c=0):
    w*P (P (P J))-2*z*P (P (P E))+3*α*P (P J)-6*β*P (P E)=0:=by
  unfold Sec at k
  have d:=congrArg (fun x=>P (P (P x))) k
  simp only [P.sub,P.add,P.mul,P.two,P.zero,p,q,i,j,m,n,r,s,t] at d
  grind

theorem Pen.stable.add (d:P.stable T) (f:Q.stable T) (e:T x) (a:Base T):
    (P.plus Q x).stable T:=fun _ h=>a.add (d h) (a.mul e (f h))

theorem Sky.third (h:Sky F D g s t) (k:Grid F (g i₁) s t X Z)
    (m:X.quiet (Own F (g i₂))) (n:Z.quiet (Own F (g i₂)))
    (p:Below (Clan F (g i₁)) (Stage F (g i₁) s t))
    (p':Below (Clan F (g i₂)) (Stage F (g i₂) s t))
    (r:P.quiet (Stage F (g i₁) s t)) (st:P.stable (Stage F (g i₂) s t))
    (a:P (g i₂).x=α) (b:P ((g i₂).vel s)=β) (d:P α=0) (e:P β=0)
    (a₀:Stage F (g i₂) s t α) (b₀:Stage F (g i₂) s t β):
    P (P (P ((g i₂).acc s)))=0 ∧ P (P (P (g i₂).u))=0 ∧
      α*P (P ((g i₂).acc s))=2*β*P (P (g i₂).u):=by
  have j:=Arena.base (Gen F [s,t]) [(g i₁).x,(g i₁).vel s]
  have j':=Arena.base (Gen F [s,t]) [(g i₂).x,(g i₂).vel s]
  have ax:Stage F (g i₁) s t (g i₁).x:=Arena.has _ (by simp)
  have av:Stage F (g i₁) s t ((g i₁).vel s):=Arena.has _ (by simp)
  have ax':Stage F (g i₂) s t (g i₂).x:=Arena.has _ (by simp)
  have av':Stage F (g i₂) s t ((g i₂).vel s):=Arena.has _ (by simp)
  have au:Stage F (g i₁) s t (g i₁).u:=p (Clan.has _ (by simp [data]))
  have au':Stage F (g i₂) s t (g i₂).u:=p' (Clan.has _ (by simp [data]))
  have ag:Stage F (g i₁) s t ((g i₁).acc s):=j.sub (p (Clan.has _ (by simp [data])))
    (j.mul (Arena.sub _ _ (Gen.has _ (by simp))) (p (Clan.has _ (by simp [data]))))
  have ag':Stage F (g i₂) s t ((g i₂).acc s):=j'.sub (p' (Clan.has _ (by simp [data])))
    (j'.mul (Arena.sub _ _ (Gen.has _ (by simp))) (p' (Clan.has _ (by simp [data]))))
  have ax₀:=r ax
  have av₀:=r av
  have m₁:P (Z ((g i₁).acc s)-2*X (g i₁).u)=0:=by
    rw [P.sub,P.mul,P.two,r (k.first au),r (k.second ag)];grind
  have m₂:=(h.secant i₁ i₂ k).diff (P:=P)
    (show P ((g i₂).x-(g i₁).x)=α by rw [P.sub,a,ax₀];grind)
    (show P ((g i₂).vel s-(g i₁).vel s)=β by rw [P.sub,b,av₀];grind) d e
    (r ag) (r au) (r (k.first ag)) m₁ (r (k.second au))
  obtain ⟨xs,xt,zs,zt⟩:=k.tied
  have m₃:=m.stage xs xt
  have n₃:=n.stage zs zt
  have m₄:=congrArg X.fn m₂
  have n₄:=congrArg Z.fn m₂
  have g₂:=st (st ag')
  have u₂:=st (st au')
  have six:∀R:Pen K,R 6=0:=by
    intro R;rw [show (6:K)=3+3 by grind,R.add,R.three];grind
  simp only [X.sub,X.add,X.mul,X.two,X.three,six,X.zero,m₃ a₀,m₃ b₀,m₃ ax',m₃ av',
    m₃ g₂,m₃ u₂,m₃ (st g₂),m₃ (st u₂),k.xx,k.xy] at m₄
  simp only [Z.sub,Z.add,Z.mul,Z.two,Z.three,six,Z.zero,n₃ a₀,n₃ b₀,n₃ ax',n₃ av',
    n₃ g₂,n₃ u₂,n₃ (st g₂),n₃ (st u₂),k.yx,k.yy] at n₄
  have w₂:=notTwo h.ch
  have w₃:=notThree h.ch
  grind

end
end Array101.Swift

#print axioms Array101.Swift.Sky.third