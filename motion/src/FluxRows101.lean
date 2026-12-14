import SpurKey101
namespace Array101.Flux
open Lean.Grind Aperture101.Motion Array101.Spur
noncomputable section
set_option maxHeartbeats 2000000
variable {K:Type} [Field K] {x y z w t u i j r s:K} {a b c:K→K} {P Q:Jet K}

def Test (x y:K) (P:Jet K) (f:K→K) (z w:K) (Q:Jet K):Prop:=
  dot keys (fun i=>f (dual z w Q i)) (mon x y P)=0

structure Step (z w x y t u:K) (a b:K→K):Prop where
  sub:∀r s,a (r-s)=a r-a s
  sub':∀r s,b (r-s)=b r-b s
  fx:∀r,a (z*r)=x*a r
  fy:∀r,a (w*r)=y*a r
  dx:∀r,b (z*r)=x*b r+t*a r
  dy:∀r,b (w*r)=y*b r+u*a r

structure Slab (x y:K) (a:K→K):Prop where
  sub:∀r s,a (r-s)=a r-a s
  fx:∀r,a (x*r)=x*a r
  fy:∀r,a (y*r)=y*a r

theorem add (m:∀r s,a (r-s)=a r-a s) (r s:K):a (r+s)=a r+a s:=by
  have:=m (r+s) s
  rw [show r+s-s=r by grind] at this
  grind

theorem zero (m:∀r s,a (r-s)=a r-a s):a 0=0:=by
  have:=m 0 0
  rw [show (0:K)-0=0 by grind] at this
  grind

theorem tw (m:∀r s,a (r-s)=a r-a s) (r:K):a (2*r)=2*a r:=by
  rw [show 2*r=r+r by grind,add m]
  grind

def packet (x y p q r s t:K):Power→K
  | .I=>x*(x*p+y*q+s)+y*(y*r+t)
  | .X=>0-(x*p+x*p+y*q+s)
  | .Y=>0-(y*r+y*r+x*q+t)
  | .XX=>p
  | .XY=>q
  | .YY=>r

def bank (x y:K) (J:Jet K) : Part→Power→K
  | .I=>packet x y 0 0 0 0 0
  | .U=>packet x y 0 (0-J.ay) J.ax (2*(J.dy*J.dy)) (0-2*(J.dx*J.dy))
  | .V=>packet x y J.ay (0-J.ax) 0 (0-2*(J.dx*J.dy)) (2*(J.dx*J.dx))
  | .M=>packet x y 0 J.dy (0-J.dx) 0 0
  | .N=>packet x y (0-J.dy) J.dx 0 0 0
  | .UU=>packet x y 0 0 0 0 (2*J.dy)
  | .UV=>packet x y 0 0 0 (0-2*J.dy) (0-2*J.dx)
  | .VV=>packet x y 0 0 0 (2*J.dx) 0

theorem repr (x y:K) (J:Jet K) (i:Part) (j:Power):dual x y J (i,j)=bank x y J i j:=by
  cases i <;> cases j <;> simp only [dual,bank,packet,rr,rs,ss,rX,sY] <;> grind

def value (x y:K) (b:K→K) (p:Power→K):K:=
  b (p .I)+b (p .X)*x+b (p .Y)*y+b (p .XX)*(x*x)+b (p .XY)*(x*y)+b (p .YY)*(y*y)

theorem per (x y:K) (b:K→K) (P:Jet K) (i:Part) (p:Power→K):
    dot powers (fun j=>b (p j)) (fun j=>mon x y P (i,j))=node P i*value x y b p:=by
  simp only [powers,dot,mon,block,value]
  grind

theorem unfold_test (h:Test x y P b z w Q):
    value x y b (bank z w Q .I)+P.dx*value x y b (bank z w Q .U)+
    P.dy*value x y b (bank z w Q .V)+P.ax*value x y b (bank z w Q .M)+
    P.ay*value x y b (bank z w Q .N)+P.dx*P.dx*value x y b (bank z w Q .UU)+
    P.dx*P.dy*value x y b (bank z w Q .UV)+P.dy*P.dy*value x y b (bank z w Q .VV)=0:=by
  have g (i:Part):
      dot (powers.map (fun j=>(i,j))) (fun j=>b (dual z w Q j)) (mon x y P)=
        node P i*value x y b (bank z w Q i):=by
    rw [←per]
    simp only [powers,List.map_cons,List.map_nil,dot,repr]
  simp only [Test,keys,Abel.box,atoms,List.flatMap_cons,List.flatMap_nil,dot_add,g,node] at h
  have e:dot ([]:List Key) (fun j=>b (dual z w Q j)) (mon x y P)=0:=rfl
  grind

end
end Array101.Flux
#print axioms Array101.Flux.unfold_test
