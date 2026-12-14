import LatticeLaw101
namespace Array101.Lattice
open Lean.Grind Aperture101.Motion
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
open Array101.Pearl
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Ring.intCast Semiring.natCast
variable {K:Type} [Field K] {S:K→Prop} {x y z w i j t u v a b c d f g:K}
  {p q r:K×K→K} {X Y:K→K→K} {n m k:Nat}

theorem cancel {a b:K} (n:a≠0) (e:a*b=0):b=0:=by grind

theorem three (h:Unramified K):(3:K)≠0:=by
  have z:=h 3 (by omega)
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at z
  grind

theorem Line.mid (l:Line r X Y) (h:r (x,y)≠0) (k:r (i,j)≠0) (m:r (z,w)≠0)
    (u:z=2*i-x) (v:w=2*j-y):
    (i-x)*(Y z w+Y x y-2*Y i j)=(j-y)*(X z w+X x y-2*X i j):=by
  have ux:x+(i-x)=i:=by grind
  have vy:y+(j-y)=j:=by grind
  have uz:x+2*(i-x)=z:=by grind
  have vw:y+2*(j-y)=w:=by grind
  have e:=l x y (i-x) (j-y) 2 h (by rw [ux,vy];exact k) (by rw [uz,vw];exact m)
  rw [ux,vy,uz,vw] at e
  grind

theorem Line.flip (l:Line r X Y):
    Line (fun p=>r (p.2,p.1)) (fun x y=>Y y x) (fun x y=>X y x):=
  fun x y a b d h i j=>(l y x b a d h i j).symm

structure Square (r:K×K→K) (X Y:K→K→K) (x y:K):Prop where
  ll:Hit r X Y x y
  rl:Hit r X Y (x+2) y
  lh:Hit r X Y x (y+2)
  rh:Hit r X Y (x+2) (y+2)

theorem Hit.flip (p:Hit r X Y x y):
    Hit (fun p=>r (p.2,p.1)) (fun x y=>Y y x) (fun x y=>X y x) y x:=
  ⟨p.1,p.2.2,p.2.1⟩

theorem Square.flip (l:Square r X Y x y):
    Square (fun p=>r (p.2,p.1)) (fun x y=>Y y x) (fun x y=>X y x) y x:=
  ⟨l.ll.flip,l.lh.flip,l.rl.flip,l.rh.flip⟩

theorem Square.far (h:Unramified K) (l:Line r X Y) (s:Square r X Y x y)
    (m:r (x+2,y+1)≠0) (r₁:r (x+4,y)≠0) (r₂:r (x+4,y+2)≠0)
    (r₃:r (x+4,y+4)≠0):
    Y (x+4) y=0 ∧ X (x+4) (y+2)=0-X (x+4) y ∧ X (x+4) (y+4)=0-3*X (x+4) y:=by
  have dx:=l.col h s.rl s.rh m
  have p:=l.row h s.ll s.rl r₁
  have q:=l.row h s.lh s.rh r₂
  have a:=l.mid s.ll.1 m r₂ (by grind) (by grind)
  have b:=l.mid s.lh.1 m r₁ (by grind) (by grind)
  have c:=l.mid r₁ r₂ r₃ (by grind) (by grind)
  obtain ⟨_,a₁,a₂⟩:=s.ll
  obtain ⟨_,b₁,b₂⟩:=s.lh
  have:=two h
  have z:2*(X (x+4) (y+4)+X (x+4) y-2*X (x+4) (y+2))=0:=by grind
  have z':X (x+4) (y+4)+X (x+4) y-2*X (x+4) (y+2)=0:=by grind
  exact ⟨p,by grind,by grind⟩

theorem Square.complete (h:Unramified K) (l:Line r X Y) (s:Square r X Y x y)
    (m:r (x+2,y+1)≠0) (n:r (x+1,y+2)≠0)
    (r₁:r (x+4,y)≠0) (r₂:r (x+4,y+2)≠0) (w₁:r (x,y+4)≠0) (w₂:r (x+2,y+4)≠0)
    (z:r (x+4,y+4)≠0):
    Hit r X Y x (y+4) ∧ Hit r X Y (x+2) (y+4):=by
  obtain ⟨i,_,p⟩:=s.far h l m r₁ r₂ z
  have t:X x (y+4)=0 ∧ Y (x+2) (y+4)=0-Y x (y+4) ∧ Y (x+4) (y+4)=0-3*Y x (y+4):=
    s.flip.far h l.flip n w₁ w₂ z
  obtain ⟨j,o,q⟩:=t
  have c:=l.mid s.ll.1 s.rh.1 z (by grind) (by grind)
  have d:=l.mid r₁ s.rh.1 w₁ (by grind) (by grind)
  have w:=l.col h s.rl s.rh w₂
  obtain ⟨_,a,b⟩:=s.ll
  obtain ⟨_,e,f⟩:=s.rh
  have h₂:=two h
  have h₃:=three h
  have pos:2*(X (x+4) (y+4)-Y (x+4) (y+4))=0:=by grind
  have neg:2*(Y x (y+4)+X (x+4) y)=0:=by grind
  have a₁:X (x+4) (y+4)=Y (x+4) (y+4):=by grind
  have a₂:Y x (y+4)+X (x+4) y=0:=by grind
  have b₁:2*3*Y x (y+4)=0:=by grind
  have b₂:=cancel h₃ (cancel h₂ (by rw [←Semiring.mul_assoc];exact b₁:2*(3*Y x (y+4))=0))
  exact ⟨⟨w₁,j,b₂⟩,⟨w₂,w,by grind⟩⟩

end
end Array101.Lattice
#print axioms Array101.Lattice.Square.complete
