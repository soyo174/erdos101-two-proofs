import ReedPrint101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

open Sail (pick)
theorem blank {f':ChartCoef K} (a:above m ε f' w S e)
    (q:evasion x w T (Meridian.spinRole k .D) m (m+m) 1 δ)
    (u:0<δ) (v:0<H) (p:H<ε):
    ∃g∈T,¬Box (δ*H) (test m (ink m f' S w e) (fun i=>x (pick k i g))):=by
  obtain ⟨i,b,r⟩:=a
  obtain ⟨l,c,j,d,rfl⟩:=in_ilist.mp b
  obtain ⟨l',c',j',d',rfl⟩:=in_ilist.mp d
  obtain ⟨l'',c'',j'',d'',rfl⟩:=in_ilist.mp d'
  rw [show j''=[] by simpa [ilist] using d''] at r
  let F:Trio→K:=fun n=>script m (fun a=>f' (n.1::n.2.1::n.2.2::a))
    [(S e).1,(S e).2,(w e).1,(w e).2]
  change ε≤rad (F (l,l',l'')) at r
  have no:¬Box H (F (l,l',l'')):=fun b=>Std.not_lt.mpr (Std.le_trans r ((rad_box _ _).mpr b)) p
  obtain ⟨g,h,w₀⟩:=escaped q (in_cube.mpr ⟨c,c',c''⟩) no v u
  refine ⟨_,h,?_⟩
  rw [printed]
  exact w₀

theorem finish (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (D k m:Nat) (rp:1≤R):Task V R D k m:=by
  intro ε ep
  obtain ⟨C,z⟩:=basin (V:=V) cp R D
  obtain ⟨N,np,δ,dp,g⟩:=spring law cg bar cp R C 1 k m
  obtain ⟨h,hp,w₀⟩:=scale_down (w:=(2:K)) (by grind) ep
  obtain ⟨ρ,p,r⟩:=Coupled.relay cp (stable m) R R (OrderedRing.mul_pos dp hp)
  obtain ⟨M,o,y₀⟩:=z N _ p
  refine ⟨_,o,?_⟩
  intro s T x y U V₀ w S raw size b a u v f c e
  apply Nat.lt_of_not_ge
  intro more
  let G:=select T (above m ε f w S)
  have z₀:G.Sublist T:=List.filter_sublist
  obtain ⟨s',_,L,l₀,q,n,t,i,j⟩:=y₀ (S:=S) (raw.restrict z₀) size more
    (fun e m=>b _ (z₀.subset m)) (fun e m=>a _ (z₀.subset m)) u
    (fun e m=>v _ (z₀.subset m))
  have v₀:0<L.length:=by
    by_cases p:L.length=0
    · have :=Nat.pow_pos (n:=2) (Nat.lt_of_lt_of_le np n)
      rw [p,Nat.mul_zero] at t;omega
    omega
  obtain ⟨b',m'⟩:=List.exists_mem_of_length_pos v₀
  obtain ⟨e',o',bad⟩:=blank (select_in (l₀.subset m')).2 (g q n t m (Nat.le_refl _)) dp hp
    (show h<ε by grind)
  have lr:=l₀.trans z₀
  apply bad
  apply r _ _ _ (feed rp b a i j lr f c p m' o')
  · exact fun z=>q.bx _ (Meadow.seen q o' (Meridian.spinRole k z))
  rw [printed]
  change Box ρ (script m f (tuple k x w S e'))
  rw [e _ (lr.subset o')]
  unfold Box;grind

end
end Array101.Reed
#print axioms Array101.Reed.finish