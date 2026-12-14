import SwiftFiber101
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


abbrev Grid (F:K→Prop) (p:Mark K) (s t:K) (X Z:Pen K):Prop:=
  Map2 (Gen F [s,t]) p.x (p.vel s) X Z
variable {X Z Y₁ Y₂:Pen K}

theorem Sky.grid (h:Sky F D g s t) (d:i₁≠i₂) (k:Fiber F (g i₁) s z P):
    ∃X Z:Pen K,Grid F (g i₁) s t X Z ∧ X.quiet (Own F (g i₂)) ∧ Z.quiet (Own F (g i₂)):=by
  obtain ⟨A,B,w⟩:=h.map2 i₁
  have aux:∀Q:Pen K,Q.quiet F→Q (g i₁).y=s*Q (g i₁).x→
      ∃R:Pen K,R.quiet (Gen F [s,t]) ∧ R.quiet (Own F (g i₂)) ∧
      R (g i₁).x=Q (g i₁).x ∧ R ((g i₁).vel s)=Q (g i₁).v-s*Q (g i₁).u:=by
    intro Q a b
    obtain ⟨R,c,l,n⟩:=(h.sep _ _ d).relay h.ch h.base a
    obtain ⟨e,f,u,v,_⟩:=l.at_mark
    obtain ⟨x,y,_⟩:=n.at_mark
    obtain ⟨j,m⟩:=R.freeze (h.col i₁) (h.col i₂) (h.diff _ _ d) (by grind) (by grind)
    refine ⟨R,c.gen (by simp [j,m]),n,e,?_⟩
    rw [Mark.vel,R.sub,R.mul,j,u,v];grind
  obtain ⟨R,a,b,x,y⟩:=aux P k.fix (by rw [k.ay,k.ax];grind)
  obtain ⟨T,c,e,u,_⟩:=aux _ (w.fst.add w.snd s)
    (by simp only [Pen.plus,w.xx,w.xy,w.yx,w.yy];grind)
  let coef:=P (g i₁).v-s*P (g i₁).u
  have r:coef≠0:=k.run
  let Z:=R.times coef⁻¹
  have zx:Z (g i₁).x=0:=by change coef⁻¹*R (g i₁).x=0;rw [x,k.ax];grind
  have zv:Z ((g i₁).vel s)=1:=by
    change coef⁻¹*R ((g i₁).vel s)=1
    rw [y]
    exact Field.inv_mul_cancel r
  have tx:T (g i₁).x=1:=by rw [u];simp only [Pen.plus,w.xx,w.yx];grind
  refine ⟨T.minus Z (T ((g i₁).vel s)),Z,⟨c.sub (a.times _) _,a.times _,?_,?_,zx,zv⟩,
    e.sub (b.times _) _,b.times _⟩
  · simp only [Pen.minus,zx,tx];grind
  simp only [Pen.minus,zv];grind

theorem Grid.tied (a:Grid F p s t X Z):X s=0 ∧ X t=0 ∧ Z s=0 ∧ Z t=0:=
  ⟨a.fst (Gen.has _ (by simp)),a.fst (Gen.has _ (by simp)),
   a.snd (Gen.has _ (by simp)),a.snd (Gen.has _ (by simp))⟩

theorem Grid.localize (a:Grid F p s t X Z) (b:Grid F p s t Y₁ Y₂):
    X.matching Y₁ (Stage F p s t) ∧ Z.matching Y₂ (Stage F p s t):=by
  refine ⟨((a.fst.eq b.fst).gen ?_).hull,((a.snd.eq b.snd).gen ?_).hull⟩
  · intro i h;simp at h;rcases h with rfl|rfl
    · exact a.xx.trans b.xx.symm
    exact a.xy.trans b.xy.symm
  intro i h;simp at h;rcases h with rfl|rfl
  · exact a.yx.trans b.yx.symm
  exact a.yy.trans b.yy.symm

theorem Fiber.ready (k:Fiber F p s z P) (a:p.y=s*p.x+t):
    Stage F p s t p.u ∧ Stage F p s t (p.acc s):=by
  have b:=Arena.base (Gen F [s,t]) [p.x,p.vel s]
  have f:Stage F p s t s:=Arena.sub _ _ (Gen.has _ (by simp))
  exact ⟨k.stage a (Clan.has _ (by simp [data])),b.sub
    (k.stage a (Clan.has _ (by simp [data]))) (b.mul f (k.stage a (Clan.has _ (by simp [data]))))⟩

theorem Sky.chord (h:Sky F D g s t) (i j:Role):
    (g j).vel s-(g i).vel s=D s*((g j).x-(g i).x) ∧
    (g j).acc s-(g i).acc s=D (D s)*((g j).x-(g i).x)+2*D s*((g j).u-(g i).u):=by
  obtain ⟨a,b⟩:=h.jump i
  obtain ⟨c,d⟩:=h.jump j
  simp only [Mark.vel,Mark.acc]
  grind

theorem Sky.speed (h:Sky F D g s t) (i:Role) (a:Grid F (g i) s t X Z):
    D (D s)=X ((g i).acc s)+D s*(Z ((g i).acc s)-2*X (g i).u)-2*D s*D s*Z (g i).u:=by
  let R:=X.plus Z (D s)
  have n:R (g i).x=1:=by simp only [R,Pen.plus,a.xx,a.yx];grind
  have e:R ((g i).vel s)=D s:=by simp only [R,Pen.plus,a.xy,a.yy];grind
  have c:=a.fst.add a.snd (D s)
  have st:R s=0:=c (Gen.has _ (by simp))
  have tt:R t=0:=c (Gen.has _ (by simp))
  rw [Mark.vel,R.sub,R.mul,st] at e
  have f:=R.along (h.col i)
  have l:=h.test i (c.nest (Gen.sub _ _)) (by grind) (by grind)
  have v:R ((g i).acc s)=2*D s*R (g i).u + D (D s):=by
    rw [Mark.acc,R.sub,R.mul,st];grind
  simp only [R,Pen.plus] at v
  grind


def Sec (h j G U a b c H E:K):Prop:=
  h*(H-G)-2*j*(E-U)=h*h*a+h*j*b-2*j*j*c

theorem Sky.secant (h:Sky F D g s t) (i j:Role) (a:Grid F (g i) s t X Z):
    Sec ((g j).x-(g i).x) ((g j).vel s-(g i).vel s) ((g i).acc s) (g i).u
      (X ((g i).acc s)) (Z ((g i).acc s)-2*X (g i).u) (Z (g i).u)
      ((g j).acc s) (g j).u:=by
  obtain ⟨m,n⟩:=h.chord i j
  unfold Sec
  rw [m,n,h.speed i a]
  grind

end
end Array101.Swift

#print axioms Array101.Swift.Sky.secant