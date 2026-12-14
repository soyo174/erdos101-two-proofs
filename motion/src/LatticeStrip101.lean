import LatticeReach101
namespace Array101.Lattice
open Lean.Grind Aperture101.Motion
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
open Array101.Pearl
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Ring.intCast Semiring.natCast
variable {K:Type} [Field K] {S:K→Prop} {x y z w i j t u v a b c d f g:K}
  {p q r:K×K→K} {X Y:K→K→K} {n m k:Nat}

open Glint
variable {F:K→K} {l:List K}

theorem escape (h:Unramified K) (l:List K): ∃N:Nat,∀n:Nat,N≤n→(n:K)∉l:=by
  induction l with
  | nil=>exact ⟨0,fun _ _=>by simp⟩
  | cons a l ih=>
    obtain ⟨N,d⟩:=ih
    by_cases t:∃m:Nat,a=(m:K)
    · obtain ⟨m,rfl⟩:=t
      refine ⟨N+m+1,?_⟩
      intro n p f
      rcases List.mem_cons.mp f with q|q
      · exact h.ne (show m<n by omega) q.symm
      exact d _ (by omega) q
    refine ⟨N,?_⟩
    intro n p f
    rcases List.mem_cons.mp f with q|q
    · exact t ⟨_,q.symm⟩
    exact d _ p q

theorem limit (h:Unramified K) (m:Unary S F) (q:F x≠0) :
    ∃N:Nat,∀n:Nat,N≤n→F n≠0:=by
  obtain ⟨k,u⟩:=m
  obtain ⟨c,r⟩:=from_degree u ()
  have g:∃i<k,c i≠0:=by
    apply Classical.byContradiction
    intro n
    exact q ((r _).trans (stripe_zero (fun i m=>Classical.byContradiction
      (fun z=>n ⟨i,m,z⟩)) _))
  obtain ⟨v,_,e⟩:=few_roots g
  obtain ⟨N,b⟩:=escape h v
  exact ⟨N,fun n u z=>b _ u (e _ ((r _).symm.trans z))⟩

theorem strip (h:Unramified K) (s:Base S) (m:Coeff S r) (good:∃x y,r (x,y)≠0):
    ∃x y,S x ∧ S y ∧ Strip r x y:=by
  have p:∃x y,S x ∧ S y ∧ r (x,y)≠0:=by
    obtain ⟨x,y,e⟩:=good
    apply Classical.byContradiction
    intro no
    exact e (Flux.field_zero h m s
      (fun i j a b=>Classical.byContradiction (fun n=>no ⟨_,_,a,b,n⟩)) x y)
  obtain ⟨x,y,sx,_,g⟩:=p
  obtain ⟨N,b⟩:=limit h (Flux.args m s (.const sx) (.variableZ s)) g
  have bb (n:Nat) :r (x,(N:K)+n)≠0:=by
    rw [←Semiring.natCast_add];exact b _ (by omega)
  have sb:=natural s N
  have u:=Flux.twob s
  have l:S (4:K):=by rw [show (4:K)=2+2 by grind];exact s.add u u
  have p₀:=b N (Nat.le_refl _)
  have p₁:r (x,(N:K)+1)≠0:=by
    simpa only [Semiring.natCast_succ,Semiring.natCast_zero,
      show (0:K)+1=1 by grind] using bb 1
  have p₂:r (x,(N:K)+2)≠0:=by
    have t:=bb 2;simp only [Semiring.natCast_succ,Semiring.natCast_zero] at t
    rw [show (0:K)+1+1=2 by grind] at t;exact t
  have p₄:r (x,(N:K)+4)≠0:=by
    have t:=bb 4;simp only [Semiring.natCast_succ,Semiring.natCast_zero] at t
    rw [show (0:K)+1+1+1+1=4 by grind] at t;exact t
  have find (z:K) (sz:S z) (e:r (x,z)≠0) :
      ∃M:Nat,∀n:Nat,M≤n→r (n,z)≠0:=limit h (Flux.args m s (.variableZ s) (.const sz)) e
  obtain ⟨M₀,k₀⟩:=find _ sb p₀
  obtain ⟨M₁,k₁⟩:=find _ (s.add sb s.one) p₁
  obtain ⟨M₂,k₂⟩:=find _ (s.add sb u) p₂
  obtain ⟨M₄,k₄⟩:=find _ (s.add sb l) p₄
  refine ⟨_,_,natural s (M₀+M₁+M₂+M₄),sb,?_⟩
  intro n
  rw [←Semiring.natCast_add]
  exact ⟨k₀ _ (by omega),k₁ _ (by omega),k₂ _ (by omega),k₄ _ (by omega)⟩

theorem extrapolate (h:Unramified K) (s:Base S) (m:Coeff S r) (sx:S x) (sy:S y)
    (z:∀n j:Nat,r (x+2*((n:K)+j+1),y+2*j)=0):∀a b,r (a,b)=0:=by
  have hs:=Flux.twob s
  have one (a:K) (ha:S a):Unary S (fun v=>v+a):=by
    rw [show (fun v=>v+a)=(fun v=>v-(0-a)) by funext;grind]
    exact (unary s).sub (.variableZ s) (.const (s.sub s.zero ha))
  have ck:=Field.mul_inv_cancel (two h)
  have H (a:K) (j:Nat):r (a,y+2*j)=0:=by
    have p:Unary S (fun v=>x+2*(v+j+1)):=by
      rw [show (fun v=>x+2*(v+j+1))=(fun v=>x-(0-2*(v+((j:K)+1)))) by funext;grind]
      exact (unary s).sub (.const sx) ((unary s).sub (.const s.zero)
        ((unary s).mul (.const hs) (one _ (s.add (natural s j) s.one))))
    have t:=Flux.axis h (Flux.args m s p (.const (s.add sy (s.mul hs (natural s j)))))
      (fun n=>z n j) ((a-x)*2⁻¹-j-1)
    rwa [show x+2*((a-x)*2⁻¹-j-1+j+1)=a by grind] at t
  have d:Unary S (fun v=>y+2*v):=by
    rw [show (fun v=>y+2*v)=(fun v=>y-(0-2*v)) by funext;grind]
    exact (unary s).sub (.const sy) ((unary s).sub (.const s.zero)
      ((unary s).mul (.const hs) (.variableZ s)))
  apply Flux.field_zero h m s
  intro a b ha _
  have t:=Flux.axis h (Flux.args m s (.const ha) d) (H a) ((b-y)*2⁻¹)
  rwa [show y+2*((b-y)*2⁻¹)=b by grind] at t

end
end Array101.Lattice
#print axioms Array101.Lattice.extrapolate
#print axioms Array101.Lattice.strip
