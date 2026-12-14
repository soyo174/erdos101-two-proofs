import LinnetWind101
namespace Array101.Linnet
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

variable {E:Type} {A₀:E→V→K×K} {F:E→Prop} {q₀:Role} {s₁ s₂:List V}
 {W₀ W₁:List (Quad V)} {d₀ d₁ k₀ k₁ b₀ b₁ c₀ c₁ g₀ q₁ D:Nat}

variable {𝔬:List E} {h₀:E} {X₀ Y₀:E→V→K} {W:E→Quad V→K×K} {𝔨:Nat→Nat}
variable {𝔣:List E} {z₀ z₁:E} {t₀ t₁:Nat}

open Array101.Lark Array101.Bird
open Aperture101.Motion (Jet)
variable {J₀:V→Jet K} {A₁ A₂ U Q:V→Prop} {V₁:List V} {E₁:List (Quad V)}

theorem joinCare (he:e∈t) (i:attends e p) (j:wide (Care s t R P k) e)
    (hf:f∈t) (a:attends f p) (b:wide (Care s t R P k) f) (n:e≠f):
    Care s t R P (((2*(2*k))^2)^2) p:=by
  have mono {Q:V→Prop} {e:Quad V} (m:wide (Care s t R P k) e)
      (u:∀r,Care s t R P k r→Q r):wide Q e:=by
    obtain ⟨l,r,d,c,v⟩:=m
    exact ⟨l,r,d,u _ c,u _ v⟩
  constructor
  · intro x y w J g o z
    exact joint g o he (mono j fun _ h=>h.pins g o z) i hf (mono b fun _ h=>h.pins g o z) a n
  intro E T X Y W z₀ h₀ g fixed
  have c:∀r,Care s t R P k r→known T X Y k r:=fun _ h=>h.menus z₀ h₀ g fixed
  obtain ⟨L,l,r⟩:=panels (mono j c)
  obtain ⟨M,m,s⟩:=panels (mono b c)
  have z:=knot_size (m:=2*k) (L:=L++M) (by simp;omega)
  apply Nat.le_trans _ z
  apply (OrderCut.nodup _ _).length_le_of_subset
  intro v hv
  obtain ⟨q,hq,rfl⟩:=bank_in.mp hv
  obtain ⟨i₀,j₀,c₀,d₀,u₀⟩:=r q hq
  obtain ⟨i₁,j₁,c₁,d₁,u₁⟩:=s q hq
  exact spot (L:=L++M) (g q hq) he
    ⟨i₀,j₀,c₀,List.mem_append.mpr (.inl d₀),List.mem_append.mpr (.inl u₀)⟩ i hf
    ⟨i₁,j₁,c₁,List.mem_append.mpr (.inr d₁),List.mem_append.mpr (.inr u₁)⟩ a n

theorem jump (h:p∈s) (raw:Raw s t x y w R) (st:Strong s t d) (ns:2≤s.length)
    (l:4*d*count s (fun v=>¬Ticket s t R P k v)<s.length):
    Ticket s t R P (k+((2*(2*k))^2)^2 + (k+1)*9) p:=by
  by_cases a:Ticket s t R P k p
  · exact a.weaken (by omega)
  obtain ⟨e,he,i,j,f,hf,a,b,n⟩:=Lark.twice raw st ns h a l
  let I:List V:=[p,e.a,e.b,e.c,e.d,f.a,f.b,f.c,f.d]
  have eq:∀z,z∈I↔z=p∨attends e z∨attends f z:=by
    intro z;unfold I attends;simp;grind
  have isub:I⊆s:=by
    intro z hz
    rcases (eq z).mp hz with rfl|v|v
    · exact h
    · exact incident_mem raw.gr he v
    exact incident_mem raw.gr hf v
  obtain ⟨u,us,iu,sz,c⟩:=collect (Q:=Ticket s t R P k) P t R k isub (fun _ _ v=>v)
  change u.length≤(k+1)*9 at sz
  refine ⟨u,us,iu List.mem_cons_self,by omega,?_⟩
  intro U vu
  have w (g:Quad V) (ge:g∈t) (v:g=e∨g=f) (b:wide (Ticket s t R P k) g):
      g∈Hol.select t (full U) ∧ wide (Care (Hol.select s U) (Hol.select t (full U)) R P k) g:=by
    have l₀(i:Role):name i g∈I:=by
      apply (eq _).mpr
      have ok:=Meridian.chosen i g
      grind
    obtain ⟨i,j,w,m,n⟩:=b
    exact ⟨selected.mpr ⟨ge,fun i=>vu _ (iu (l₀ i))⟩,
      i,j,w,c U vu _ (l₀ i) m,c U vu _ (l₀ j) n⟩
  obtain ⟨e',j'⟩:=w _ he (.inl rfl) j
  obtain ⟨f',b'⟩:=w _ hf (.inr rfl) b
  exact (joinCare e' i j' f' a b' n).weaken (by omega)

theorem certificates (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (rp:0≤R) (dp:0<d) (bp:0<B):
    ∃m q:Nat,0<q ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},m≤s.length→Raw s t x y w R→
      Strong s t d→∀P:V→Prop,s.length≤B*count s P→∀p∈s,Ticket s t R P q p:=by
  obtain ⟨m,k,e,c⟩:=steady law cg bar cp R d B rp dp bp
  refine ⟨m+2,k+((2*(2*k))^2)^2+(k+1)*9,by omega,?_⟩
  intro s t x y w big g a P lo p h
  exact jump h g a (by omega) (c (by omega) g a P lo)

end
end Array101.Linnet
#print axioms Array101.Linnet.certificates