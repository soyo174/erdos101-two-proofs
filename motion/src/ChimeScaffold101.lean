import ChimeRing101
namespace Array101.Chime
open Array101.Harp
open Array101.Wave
open Aperture101.Variation (tot tc tn Mesh mesh_of pencil Tangent)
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
variable {F G : List V} {L U : List (V→K)} {h₁ h₂ f g :V→K}
  {a₁ a₂ : (V→K)→K} {P:(V→K)→Prop}

variable {r₀ r₁ s₀ s₁:List V} {W W₀ W₁:List (Quad V)} 
  {ρ₀ ρ₁ :K} {𝔞 𝔟 D₀ D₁ D H₀ k₀ k₁ h₀ h₁ J₀ Q g₀ g₁ b₀ : Nat}

variable {u₀' u₁' : List V} {Δ:Quad V→Quad V→Nat} {U₀ U₁:List (Quad V)}
def bundled (Δ:Quad V→Quad V→Nat) (W:List (Quad V)) (n:Nat):=
  ∀e∈W,∀f∈W,Δ e f≤n

def touch (e f:Quad V):=∃i j:Role,name i e=name j f

theorem touch.flip {e f:Quad V}:touch e f→touch f e:=by
  rintro ⟨i,j,k⟩;exact ⟨j,i,k.symm⟩

def splitBy (Δ:Quad V→Quad V→Nat) (g:Nat) (F P:List (Quad V)):=
  ∀e∈F,∀f∈P,Δ e f≤g→¬touch e f

structure Gem (x y:V→K) (w:Quad V→K×K) (R:K)
    (Δ:Quad V→Quad V→Nat) (d h k m:Nat) (u:List V) (F:List (Quad V)):Prop where
  raw:Raw u F x y w R
  card:k≤2*d*u.length
  max:u.length≤d*k
  density:u.length^2≤2*d*F.length
  strong:Strong u F h
  width:bundled Δ F (m*k)

def wall (d Z:Nat):=8*d^3*Z

def partitioned {I:Type} (W F P:List I) (Z:Nat) :=
  F.Sublist W ∧ P.Sublist W ∧ (∀e∈P,e∉F) ∧ Z*W.length≤Z*(F.length+P.length)+F.length

theorem floor_bound (n f k d:Nat)
    (g:n*(n+k)≤2*d*f) (c:f≤n^2) (p:0<n):
    k≤2*d*n ∧ k^2≤4*d^2*f:=by
  have a:n*k≤2*d*f:=Nat.le_trans (Nat.mul_le_mul_left n (by omega)) g
  have b:k≤2*d*n:=by
    apply Nat.le_of_mul_le_mul_left _ p
    have:=Nat.le_trans a (Nat.mul_le_mul_left (2*d) c)
    grind
  have y:=Nat.mul_le_mul_left k b
  have j:=Nat.mul_le_mul_left (2*d) a
  exact ⟨b,by grind⟩

theorem sum_near {I:Type} (W:List I) (F:List I) (P Q R:I→Prop)
    (l:∀e∈W,e∈F ∨ P e ∨ Q e ∨ R e) (n:W.Nodup) :
    W.length≤F.length+count W P+count W Q+count W R:=by
  have v:(Hol.select W (·∈F)).length≤F.length:=
    List.Nodup.length_le_of_subset (n.filter _) (fun _ a=>(select_in a).2)
  have g:W.length≤count W (·∈F)+count W P+count W Q+count W R:=by
    rw [count_total,count_total,count_total,count_total,←total_plus,←total_plus,←total_plus]
    have a:total W (fun _=>1)=W.length:=by simp [total_flat]
    rw [←a]
    apply total_mono
    intro i hi
    have:=l _ hi
    unfold yes
    grind
  exact Nat.le_trans g (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right v _) _) _)

theorem nested_charge {I:Type} (l:List I) (P Q:I→Prop):
    count l (fun i=>P i ∧ Q i)=count (Hol.select l P) Q:=by
  unfold count Hol.select
  simp [List.filter_filter,Bool.and_comm]

theorem small_charge {l f p q r:Nat} (k d Z:Nat) (d₁:0<d)
    (a:l≤f+p+q+r) (b:k^2≤4*d^2*f)
    (v:wall d Z*d*p≤d*k^2) (w:wall d Z*q≤d*k^2):
    Z*l≤Z*(f+r)+f:=by
  have c:wall d Z*p≤k^2:=Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm _ d,Nat.mul_assoc] using v) d₁
  have x:=Nat.le_trans w (Nat.mul_le_mul_left d b)
  have e:Z*p+Z*q≤f:=by
    have dp:0<8*d^3:=Nat.mul_pos (by omega) (Nat.pow_pos d₁)
    apply Nat.le_of_mul_le_mul_left _ dp
    have c':wall d Z*p≤d*k^2:=Nat.le_trans c (Nat.le_mul_of_pos_left _ d₁)
    have g₁:=Nat.le_trans c' (Nat.mul_le_mul_left d b)
    unfold wall at *
    grind
  have:=Nat.mul_le_mul_left Z a
  grind

theorem amp_pos (A H B:Nat):0<amp A H B:=Nat.pow_pos (by unfold stretch;omega)

theorem Venue.draw (a:Venue s t x y w 𝔞 H₀ W)
    (p:0<k) (b:0<B) (j:256*B*k≤s.length) (m:s.length*s.length≤B*W.length)
    {Z:Nat} (z:0<Z) (g:wall (amp 𝔞 H₀ B) Z*g₀≤k):
    let d:=amp 𝔞 H₀ B
    ∃u:List V,u.Sublist s ∧ ∃F P:List (Quad V),
      Gem x y w (𝔞:K) (Radar.dist s x y w) d (wall d Z*d) k (diameter B) u F ∧
      partitioned W F P Z ∧ splitBy (Radar.dist s x y w) g₀ F P ∧ 0<F.length:=by
  let d:=amp 𝔞 H₀ B
  let J:=wall d Z
  have dp:0<d:=amp_pos _ _ _
  have jp:0<J:=Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos dp)) z
  obtain ⟨e,h,r,hi,len,c⟩:=a.focus p b j m jp g
  let Δ:=Radar.dist s x y w
  let U:=Net.part s (Burst.Flash s t x y w e r)
  let F₀:=near s x y w W e r
  obtain ⟨i,o,u⟩:=a.shell (k:=r) h rfl
  have sm:U.length≤stretch 𝔞 H₀ B*k:=by
    apply Nat.le_trans u
    have:=Nat.mul_le_mul_left (Burst.toll 𝔞 H₀) hi
    unfold stretch;grind
  have sq:U.length^2≤d*k^2:=by
    have z:=Nat.pow_le_pow_left sm 2
    rw [Nat.mul_pow] at z;exact z
  have hp:0<U.length:=by
    have e:=Nat.le_trans len (sides o.gr).2.2
    have a₁:=Nat.mul_pos (Nat.mul_pos (by omega : 0<5) p) p
    apply Nat.lt_of_not_ge;intro no
    have b:U.length=0:=by omega
    change 5*k*k≤U.length^2 at e
    rw [b] at e;omega
  have lim:U.length≤d*k:=by
    apply Nat.le_trans sm
    apply Nat.mul_le_mul_right
    exact Nat.le_self_pow (by decide) _
  have full:U.length*(U.length+k)≤2*d*F₀.length:=by
    have a₁:=Nat.mul_le_mul_right k lim
    have a₂:=Nat.mul_le_mul_left (2*d) len
    change 2*d*(5*k*k)≤2*d*F₀.length at a₂
    grind
  obtain ⟨u₁,su,F,gf,raw,uf,hs,ex,cap⟩:=crop o hp full (show d≤J*d from
    Nat.le_mul_of_pos_left _ jp)
  obtain ⟨min,hcost⟩:=floor_bound _ _ _ _ hs (sides raw.gr).2.2 uf
  have loc:∀f∈F,Δ e f≤r:=fun _ hf=>(select_in (gf.subset hf)).2
  let P:=fun f=>Δ e f≤r ∧ threat u₁ F f
  let Q:=collar (Δ e) r g₀
  let X:=fun f=>f∉F ∧ ¬P f ∧ ¬Q f
  have vf:F.Sublist W:=gf.trans List.filter_sublist
  refine ⟨u₁,su.trans i,F,Hol.select W X,
    ⟨raw,min,Nat.le_trans su.length_le lim,?_,ex,?_⟩,
    ⟨vf,List.filter_sublist,fun _ m=>(select_in m).2.1,?_⟩,?_,?_⟩
  · grind
  · intro v hv z hz
    have l:=loc _ hv
    change Radar.dist s x y w e v≤r at l
    rw [Radar.flip] at l
    apply Nat.le_trans (Radar.triangle s x y w v z e)
    have q:=loc _ hz
    apply Nat.le_trans (Nat.add_le_add l q)
    unfold diameter;rw [Nat.mul_assoc] at hi ⊢;omega
  · have n:=sum_near W F P Q X (fun _ _=>by unfold X;grind) (a.arena.graph.nd.sublist a.sub)
    apply small_charge k d Z dp n hcost _ c
    unfold P
    rw [nested_charge]
    exact Nat.le_trans cap sq
  · intro v hv f hf vf adj
    have t:=select_in hf
    obtain ⟨i,j,k⟩:=adj
    have l:meets u₁ f:=⟨j,k ▸ designate raw.gr i v hv⟩
    have d₀:Δ e f≤r+g₀:=Nat.le_trans (Radar.triangle s x y w e f v)
      (Nat.add_le_add (loc v hv) vf)
    by_cases q:Δ e f≤r
    · exact t.2.2.1 ⟨q,l,t.2.1⟩
    exact t.2.2.2 ⟨Nat.lt_of_not_ge q,d₀⟩
  have nonzero:=Nat.pow_pos (n:=2) p
  by_cases z₀:F.length=0
  · rw [z₀,Nat.mul_zero] at hcost;omega
  omega

end
end Array101.Chime

#print axioms Array101.Chime.Venue.draw