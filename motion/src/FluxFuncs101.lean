import FluxRows101
namespace Array101.Flux
open Lean.Grind Aperture101.Motion Array101.Spur
noncomputable section
set_option maxHeartbeats 2000000
variable {K:Type} [Field K] {x y z w t u i j r s:K} {a b c:K→K} {P Q:Jet K}

theorem Step.packet (h:Step z w x y t u a b) (p q r s l:K):
    value x y b (Flux.packet z w p q r s l)=t*a s+u*a l:=by
  simp only [value,Flux.packet,h.sub',add h.sub,add h.sub',zero h.sub',
    h.dx,h.dy,h.fx,h.fy]
  grind

theorem Slab.packet (h:Slab z w a) (x y p q r s l:K):
    value x y a (Flux.packet z w p q r s l)=
    (z-x)*(z-x)*a p+(z-x)*(w-y)*a q+(w-y)*(w-y)*a r+(z-x)*a s+(w-y)*a l:=by
  simp only [value,Flux.packet,h.sub,add h.sub,zero h.sub,h.fx,h.fy]
  grind

theorem Step.derivative (h:Step z w x y t u a b) (e:Test x y P b z w Q):
    2*(t*(P.dx*a (Q.dy*Q.dy)-P.dy*a (Q.dx*Q.dy)-P.dx*P.dy*a Q.dy+P.dy*P.dy*a Q.dx)
    +u*(P.dy*a (Q.dx*Q.dx)-P.dx*a (Q.dx*Q.dy)+P.dx*P.dx*a Q.dy-P.dx*P.dy*a Q.dx))=0:=by
  have r:=unfold_test e
  simp only [bank,h.packet,h.sub,zero h.sub,tw h.sub] at r
  grind

theorem square (dx:Step z w x y 1 0 a b) (dy:Step z w x y 0 1 a c)
    (t:Test x y P b z w Q) (u:Test x y P c z w Q) (n:(2:K)≠0):
    P.dx*P.dx*a (Q.dy*Q.dy)-2*P.dx*P.dy*a (Q.dx*Q.dy)+P.dy*P.dy*a (Q.dx*Q.dx)=0:=by
  have m:=dx.derivative t
  have j:=dy.derivative u
  have w:2*(P.dx*P.dx*a (Q.dy*Q.dy)-2*P.dx*P.dy*a (Q.dx*Q.dy)+P.dy*P.dy*a (Q.dx*Q.dx))=0:=by
    grind
  grind

end
end Array101.Flux
namespace Array101.Flux
open Lean.Grind Aperture101.Motion Array101.Spur
noncomputable section
set_option maxHeartbeats 2000000
variable {K:Type} [Field K] {x y z w t u i j r s:K} {a b c:K→K} {P Q:Jet K}

theorem raw (m:Slab x y a) (v:Test z w Q a x y P) (n:Q.dx≠0)
    (r:P.dy=P.dx*i) (s:Q.dy=Q.dx*j) (h:a P.dx=0)
    (l:a (P.dx*P.dx)=1) (p:∀r:K,a (i*r)=i*a r):
    ((z-x)*j-(w-y))*((z-x)*a P.ay-(w-y)*a P.ax)+2*(j-i)*((z-x)*i-(w-y))=0:=by
  have t:=unfold_test v
  have d:a P.dy=0:=by rw [r,show P.dx*i=i*P.dx by grind,p,h];grind
  have c:a (P.dx*P.dy)=i:=by
    rw [r,show P.dx*(P.dx*i)=i*(P.dx*P.dx) by grind,p,l];grind
  have g:a (P.dy*P.dy)=i*i:=by
    rw [show P.dy*P.dy=i*(P.dx*P.dy) by grind,p,c]
  simp only [bank,m.packet,m.sub,zero m.sub,tw m.sub,h,d,l,c,g,s] at t
  have q:Q.dx*(((z-x)*j-(w-y))*((z-x)*a P.ay-(w-y)*a P.ax)+2*(j-i)*((z-x)*i-(w-y)))=0:=by
    grind
  grind

end
end Array101.Flux
#print axioms Array101.Flux.raw
#print axioms Array101.Flux.square
