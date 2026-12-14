import AperturePush101
/- A nonrational magnitude forces the common radial centre already forbidden in the marked germ. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Meridian hiding keys
open Array101.Spur (mon dot row keys pair_left dual node block)
open Array101.Flux (Test Step Slab)
variable {P Q:Jet K} {φ ψ:K→K}

open Sundial (Coeff)
variable {f g:K×K→K} {θ:K→K} {H:Trace.Map S} {t:K}

theorem central (ch:Unramified K) (s:Base S) (a:Free S [x,y]) (b:Free (Gen S [x,y]) [z,w])
    (r:Transfer S z w Q x y P) (h:P.dx≠0) (l:Q.dx≠0) (p:Gen S [x,y] (slope P))
    (m:Coeff S f) (n:Coeff S g) (ng:g (z,w)≠0) (e:f (z,w)=slope Q*g (z,w))
    (bad:¬Gen S [x,y] P.dx):
    Array101.Flux.Origin S f g:=by
  obtain ⟨F,v,u,d⟩:=splitter (Gen.base S [x,y]) bad
  let G:=F.pull P.dx⁻¹
  have t:=tilted F v P.dx⁻¹
  have slab:Slab x y G.get:=⟨G.sub,G.mul (Gen.has _ (by simp)),G.mul (Gen.has _ (by simp))⟩
  have m0:G.get P.dx=0:=by simp only [G,Trace.Map.pull,Field.inv_mul_cancel h,u]
  have m1:G.get (P.dx*P.dx)=1:=by
    simp only [G,Trace.Map.pull,←Semiring.mul_assoc,Field.inv_mul_cancel h,Semiring.one_mul,d]
  have z:=Array101.Flux.raw slab (r G.get ⟨G.sub,fun _ _ h=>G.mul (Gen.sub _ _ h) _⟩)
    l (slope_ok h) (slope_ok l) m0 m1 (G.mul p)
  exact Array101.Flux.center ch s a b p (t _) (t _) m n ng e z

theorem Generic.exact_scale (h:Generic K) (i:Role) (a:i≠.D):
    Gen h.T [h.x i,h.y i] (h.P i).dx:=by
  apply Classical.byContradiction
  intro ns
  obtain ⟨j,d,m,_⟩:=Sundial.fourth i .D .D
  have b:=Ne.symm m
  have q:=h.rays i j a b
  obtain ⟨f,g,r,t,ng,e⟩:=as_fraction h.base q.back.loc
  have z:=h.independent i j a b d
  obtain ⟨c,u,v,hc,hu,hv,ne,bend⟩:=central h.char h.base z.1 z.2
    (h.across j i b a (Ne.symm d)) (h.nz i a) (h.nz j b) q.loc r t ng e ns
  apply h.direct c u v hc hu hv ne
  intro k hk
  have l:Free h.T [h.x k,h.y k]:=by
    obtain ⟨o,e,p,_⟩:=Sundial.fourth k .D .D
    exact (h.independent k o hk (Ne.symm p) e).1
  have p:=(h.rays j k b hk).specific h.base (h.independent j i b a (Ne.symm d)).1 r t e
  have y:=bend (h.x k) (h.y k)
  have n:=Motion.across h.base l t ng
  rw [p] at y
  rw [slope_ok (h.nz k hk)]
  grind

theorem Generic.exact_move (h:Generic K) (i:Role) (a:i≠.D):
    Gen h.T [h.x i,h.y i] (h.P i).dx ∧ Gen h.T [h.x i,h.y i] (h.P i).dy:=by
  have t:=h.exact_scale i a
  refine ⟨t,?_⟩
  rw [slope_ok (h.nz i a)]
  exact (Gen.base _ _).mul t (h.rays i i a a).loc

end
end Aperture101.Motion
