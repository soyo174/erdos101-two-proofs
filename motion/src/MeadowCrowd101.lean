import MeadowBins101
namespace Array101.Meadow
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


theorem rate_scale (b d m k n:Nat) (p:0<r):rate b d m k (n*r)≤rate b d m k n*r^m:=by
  unfold rate cost
  have t (a:Nat):a≤a*r:=Nat.le_mul_of_pos_right _ p
  let h:=fee b d m k
  let u:=toll b d k
  have q:h+n*r+(h+n*r)+u≤(h+n+(h+n)+u)*r:=by
    simp only [Nat.add_mul]
    have :=t h;have :=t u;omega
  have hi:=Nat.mul_le_mul_left m q
  rw [←Nat.mul_assoc] at hi
  have k':=Nat.add_le_add hi (t 1)
  rw [←Nat.add_mul] at k'
  have g:=Nat.mul_le_mul_right ((d+1)^k) k'
  rw [Nat.mul_right_comm (_+1) r] at g
  have u:=Nat.add_le_add g (t 1)
  rw [←Nat.add_mul] at u
  rw [Nat.mul_assoc,←Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)

def bill (d m:Nat):Nat:=rate m ((d+d)*m) (d+d) (d+d) (8*d*d+1)

variable {s:List V} {B:Role→List (V→K)} {t₀:List (Quad V)} {L:Role→List (Knife K)} {D:Nat}

open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {l:List (E→K)}
theorem samples (x:V→E) (v:∀i∈s,Opened l (x i)):
    ∃u:List V,u.Nodup ∧ u⊆s ∧ (∀i∈u,∀j∈u,Same l (x i) (x j)→i=j) ∧
      ∀i∈s,∃j∈u,Same l (x j) (x i):=by
  induction s with
  | nil=>exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons i s ih=>
    obtain ⟨u,p,g,h,w⟩:=ih (fun j m=>v j (by simp [m]))
    by_cases a:∃j∈u,Same l (x j) (x i)
    · exact ⟨_,p,fun _ m=>List.mem_cons_of_mem _ (g m),h,List.forall_mem_cons.mpr ⟨a,w⟩⟩
    have b:Same l (x i) (x i):=(v i List.mem_cons_self).same
    refine ⟨i::u,List.nodup_cons.mpr ⟨fun m=>a ⟨i,m,b⟩,p⟩,List.cons_subset_cons _ g,?_,?_⟩
    · intro x m y n eq
      rcases List.mem_cons.mp m with rfl|m₀
      · rcases List.mem_cons.mp n with rfl|n
        · rfl
        exact False.elim (a ⟨_,n,eq.switch⟩)
      rcases List.mem_cons.mp n with rfl|n
      · exact False.elim (a ⟨_,m₀,eq⟩)
      exact h _ m₀ _ n eq
    intro j e
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,List.mem_cons_self,b⟩
    obtain ⟨k,m,z⟩:=w j e
    exact ⟨_,List.mem_cons_of_mem _ m,z⟩

theorem crowd (cp:Supremum K) (b:∀i,(B i).length=d) (a:ruled B t₀ m)
    (p:0<t₀.length) {f:List (Site d K→K)} (h:Fence (base d K) ((8*d*d+1)*r) f)
    (opened:∀e∈t₀,Opened f (mark d B e)) (rp:0<r):
    ∃e∈t₀,t₀.length≤bill d m*r^(d+d)*count t₀ (fun i=>Same f (mark d B e) (mark d B i)):=by
  obtain ⟨C,z,w,ok⟩:=realize b a
  obtain ⟨u,v,q,l,k⟩:=samples _ opened
  have hv:C.all=base d K:=by rw [Plate.all,z,w];rfl
  rw [←hv] at h
  have rate₀:=warren cp u (mark d B) v h (fun i m=>⟨ok _ (q m),opened _ (q m)⟩) l
  rw [z,w,half_length] at rate₀
  obtain ⟨i,m,g⟩:=common (H:=fun e i=>Same f (mark d B e) (mark d B i))
    p k (Nat.le_trans rate₀ (rate_scale _ _ _ _ _ rp))
  exact ⟨_,q m,g⟩

end
end Array101.Meadow
#print axioms Array101.Meadow.crowd