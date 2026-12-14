import BirdDive101
namespace Array101.Bird
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}

open Array101.Glass
open Aperture101.Motion (Jet Foot Flex)
open Aperture101.Trace Aperture101.Drift
variable {J:V→Jet K} {W:Quad V→K×K} {U U₀ V₀:K→Prop} {q₀:Role}

open Array101.Chime
open Aperture101.Motion (Diff Flux Keeps)
variable {s₁ s₂:List V} {r r' r₁ r₂:List K} {q₁ D H₀ g₀ b h₀:Nat} {T₁' : List (Quad V)}

variable {W₀:List (Quad V)} {Δ:Quad V→Quad V→Nat} {i₀ j₀:Step V}
  {𝔞 𝔟:List (Step V)} {g:Step V→Nat} {x' y':V→K} {w':Quad V→K×K}
variable {𝒞 : Canvas V K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem award (u:Honors U 𝔞 𝒞 B x y w) (v:𝔟.Sublist 𝔞):Honors U 𝔟 𝒞 B x y w:=
  ⟨fun _ i=>u.best _ (v.subset i),u.same.sublist v⟩

def Elite (x y:V→K) (w:Quad V→K×K) (R:K) (Δ:Quad V→Quad V→Nat)
    (d H N B q L h:Nat) (W:List (Quad V)) (e:Quad V) (a:List (Step V)):=
  ∀(U:K→Prop) (C:Canvas V K),Estate R x y w a C→
  ∃l:List (Step V),l.Sublist a ∧ h<l.length ∧ Cohort x y w R Δ d H N B q L W e l ∧
    ∃x' y' w',Cohort x' y' w' R Δ d H N B q L W e l ∧ Honors U l C B x' y' w'

theorem win (co:Cohort x y w R Δ d H₀ N B q₁ b W₀ e 𝔞)
    (r:Room V R d H₀ B N)
    (prep:∀{x' y':V→K} {w':Quad V→K×K},Ready x' y' w' R d B N H₀)
    (big:(8192*d+1)*((4096*d+1)*h₀)<𝔞.length):
    Elite x y w R Δ d H₀ N B q₁ b h₀ W₀ e 𝔞:=by
  intro U C ok
  obtain ⟨l,j,v,x',y',w',h⟩:=ascend co r U ok big
  have c:=crop co j
  have go(i:Step V)(hi:i∈l):Firm i.labels i.marks x' y' w' R d B N H₀:=by
    have f:=(c.cells i hi).2.2.1
    exact prep _ _ (ok.2.1 _ (j.subset hi) _ _ _ (h.best _ hi).1.1)
      f.exp f.low f.high f.thick
  let z:=fun i:Step V=>depth i.labels i.marks x'
  obtain ⟨t,mt⟩:=many_repeats l z (fun i a=>(go _ a).small) v
  have g:(OrderCut.block l z t).Sublist l:=OrderCut.sub
  have a:=crop c g
  refine ⟨_,g.trans j,mt,a,x',y',w',⟨?_,a.next.imp_of_mem ?_⟩,award h g⟩
  · intro i hi
    obtain ⟨s,k,_,n⟩:=a.cells _ hi
    exact ⟨s,k,go _ (g.subset hi),n⟩
  intro i j hi hj v
  have u:=Firm.bridge (go _ (g.subset hi)) (go _ (g.subset hj)) v.1
  have f:depth i.labels i.marks x'=depth j.labels j.marks x':=
    (select_in hi).2.trans (select_in hj).2.symm
  exact ⟨v.1,v.2.1,v.2.2.1,f,u.2 (Nat.le_of_eq f.symm)⟩

theorem survey (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (A D:Nat) (a:0<A) (b:0<D):
    ∃d q:Nat,0<d ∧ ∀h:Nat,∃H:Nat,0<H ∧ ∀L:Nat,∃B Γ M:Nat,0<Γ ∧ 0<M ∧
    ∀N≥M,∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
    Raw s t x y w (A:K)→s.length^2≤D*t.length→Γ*N≤s.length→
    ∃P:List (Quad V), P.Sublist t ∧ s.length^2≤16*D*P.length ∧
    ∀e∈P,∃l:List (Step V),h<l.length ∧
      Cohort x y w (A:K) (Radar.dist s x y w) d H N B q L t e l ∧
      Elite x y w (A:K) (Radar.dist s x y w) d H N B q L h t e l:=by
  obtain ⟨d,q,dp,p⟩:=saturate law cg bar cp A D a b
  refine ⟨d,q,dp,?_⟩
  intro h
  obtain ⟨H,hp,f⟩:=p ((8192*d+1)*((4096*d+1)*h))
  refine ⟨H,hp,?_⟩
  intro L
  obtain ⟨B,Γ,M,gp,mp,o⟩:=f L
  obtain ⟨m,v⟩:=room law cg bar cp (A:K) d H B dp
  obtain ⟨j,_,p⟩:=prepare law cg bar cp (A:K) d B H (by grind) dp hp
  refine ⟨B,Γ,M+m+j,gp,by omega,?_⟩
  intro N n s t x y w r sz t₀
  obtain ⟨P,sub,big,co⟩:=o N (by omega) r sz t₀
  refine ⟨P,sub,big,?_⟩
  intro e he
  obtain ⟨l,u,a⟩:=co _ he
  have k:h≤(8192*d+1)*((4096*d+1)*h):=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<4096*d+1 by omega))
      (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨l,Nat.lt_of_le_of_lt k u,a,win a (v N (by omega)) (fun _ _=>p N (by omega)) u⟩


end
end Array101.Bird

#print axioms Array101.Bird.survey