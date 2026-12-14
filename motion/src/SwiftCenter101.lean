import SwiftTile101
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


open Array101.Pearl (xfield yfield)
variable {A:Tile K}

def turnMotor (r:K) (M:Motor K):Motor K:=
  ⟨r*M.p,r*M.q,r*M.a,r*M.b,r*M.c,r*M.d,r*M.i,r*M.j⟩

theorem turnFits (f:Base F) (m:Motor K) (h:∀i∈m.script8,F i) (r:F x):
    ∀i∈(turnMotor x m).script8,F i:=by
  intro i a
  simp only [Motor.script8,turnMotor,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>exact f.mul r (h _ (by simp [Motor.script8]))

theorem turnVal (r:K) (m:Motor K) (x y:K):
    (turnMotor r m).X x y=r*m.X x y ∧ (turnMotor r m).Y x y=r*m.Y x y:=by
  simp only [Motor.X,Motor.Y,xfield,yfield,turnMotor]
  grind

theorem Tile.assemble (f:Base F) (ma:F a) (mb:F b) (mc:F c) (t:A.fits F) (d:a≠0∨b≠0∨c≠0)
    (e:A.pole a b c=0):
    ∃m:Motor K, ∃v:K,F v ∧ v≠0 ∧ (∀i∈m.script8,F i) ∧
      ∀x y:K,(b+c*y)*m.X x y-(a+c*x)*m.Y x y=v*A.paint x y:=by
  obtain ⟨l,h,n,u,v,w⟩:=t
  have two:F 2:=by rw [show (2:K)=1+1 by grind];exact f.add f.one f.one
  unfold Tile.pole at e
  by_cases t:c=0
  · by_cases g:a=0
    · have nb:b≠0:=by grind
      have j:A.n=0:=by grind
      refine ⟨⟨A.w,0,A.u,A.v,0,0,A.l,2*A.m⟩,b,mb,nb,?_,?_⟩
      · intro i p
        simp only [Motor.script8,List.mem_cons,List.not_mem_nil,or_false] at p
        rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>first |assumption|exact f.zero|exact f.mul two h
      intro x y
      simp only [Motor.X,Motor.Y,xfield,yfield,Tile.paint,t,g,j]
      grind
    refine ⟨⟨0,0-a*A.w,0,0,0-a*A.u,0-a*A.v,0-b*A.n-2*a*A.m,0-a*A.n⟩,
      a*a,f.mul ma ma,by grind,?_,?_⟩
    · intro i p
      simp only [Motor.script8,List.mem_cons,List.not_mem_nil,or_false] at p
      rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals repeat' first | assumption | exact f.zero | apply f.sub | apply f.mul
    intro x y
    simp only [Motor.X,Motor.Y,xfield,yfield,Tile.paint,t]
    grind
  refine ⟨⟨c*A.v-A.m*a-A.n*b,A.l*a+A.m*b-c*A.u,c*A.m,c*A.n,0-c*A.l,0-c*A.m,0,0⟩,
    c*c,f.mul mc mc,by grind,?_,?_⟩
  · intro i p
    simp only [Motor.script8,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals repeat' first | assumption | exact f.zero | apply f.sub | apply f.mul | apply f.add
  intro x y
  simp only [Motor.X,Motor.Y,xfield,yfield,Tile.paint]
  grind

theorem Tile.motor (ch:Unramified K) (f:Base F) (ma:F a) (mb:F b) (mc:F c)
    (t:A.fits F) (d:a≠0∨b≠0∨c≠0) (e:A.pole a b c=0):
    ∃m:Motor K,(∀i∈m.script8,F i) ∧
      ∀p:Mark K,A.paint p.x p.y=2*p.shade a b c→
        (b+c*p.y)*(p.u-m.X p.x p.y)=(a+c*p.x)*(p.v-m.Y p.x p.y):=by
  obtain ⟨m,r,u,n,k,o⟩:=Tile.assemble f ma mb mc t d e
  have two:F 2:=by rw [show (2:K)=1+1 by grind];exact f.add f.one f.one
  have j:=notTwo ch
  have nr:2*r≠0:=by grind
  refine ⟨turnMotor ((2*r)⁻¹) m,turnFits f m k (f.inv (f.mul two u) nr),?_⟩
  intro p h
  obtain ⟨q,l⟩:=turnVal ((2*r)⁻¹) m p.x p.y
  have v:=o p.x p.y
  rw [h,Mark.shade] at v
  rw [q,l]
  have w:=Field.mul_inv_cancel nr
  apply mul_cancel_left nr
  grind


theorem Sky.center (h:Sky F D g s t):
  ∃a b c:K,∃M:Motor K, F a ∧ F b ∧ F c ∧ (∀i∈M.script8,F i) ∧
    (a≠0∨b≠0∨c≠0) ∧
    ∀i,(b+c*(g i).y)*((g i).u-M.X (g i).x (g i).y)=
       (a+c*(g i).x)*((g i).v-M.Y (g i).x (g i).y):=by
  obtain ⟨z,P,k⟩:=h.fiber .B h.up
  obtain ⟨w,Q,k'⟩:=h.fiber .C h.up'
  have d:Role.B≠Role.C:=by simp
  obtain ⟨X,Z,m,j,n⟩:=h.grid d k
  have z₀:=h.bend k' k d.symm m j n
  obtain ⟨a,b,c,H,u⟩:=h.beam k m z₀
  obtain ⟨Y₁,Y₂,r⟩:=h.map2 .B
  have sc:=u.shadow k
  have f:=u.flash k (h.col _) m z₀
  have b₀:=h.compatibility k m z₀ u f r
  have fits:=r.portrait h.ch h.base h.tight sc (h.caps _ r m sc f.third)
  obtain ⟨M,g₀,h₀⟩:=Tile.motor h.ch h.base u.wa u.wb u.wc fits u.nonzero (portrait_pole b₀)
  refine ⟨a,b,c,M,u.wa,u.wb,u.wc,g₀,u.nonzero,?_⟩
  intro i
  obtain ⟨xf,_,xy,_⟩:=m.flow (h.col _)
  exact h₀ _ (portrait_paint (r.sight xf m.xx xy sc) (r.glide xf m.xx xy m.tied.1 sc)
    (h.col _) (h.col _) (h.reflect k m z₀ f i))

theorem center (ch:Unramified K):Target K:=by
  intro F f t T b D j k g c p q low u v r line
  obtain ⟨X,m⟩:=wind ch b D
  obtain ⟨s,d,o⟩:=line
  apply Sky.center (F:=F) (D:=X) (s:=s) (t:=d)
  refine ⟨ch,f,t,?_,?_,p,q,r,o,low,u,v⟩
  · intro i h
    rw [m (j h)]
    exact k i h
  intro i
  obtain ⟨a,b',l,n,e,w⟩:=c i
  have eu:T (g i).u:=by rw [l];exact D.val a
  have ev:T (g i).v:=by rw [n];exact D.val b'
  exact ⟨l.trans (m a).symm,n.trans (m b').symm,e.trans (m eu).symm,w.trans (m ev).symm⟩

end
end Array101.Swift

#print axioms Array101.Swift.center