import SailAlign101
namespace Array101.Foil
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

abbrev Panel (V K:Type) := List ((V→K)×(V→K))
def cost (i j:V) : Panel V K → K
  | [] => 0
  | g::T => g.1 i*g.2 j+cost i j T

variable {T:Panel V K} {i j z:V}

theorem nonzero (h:cost i j T≠0) : ∃g∈T,g.1 i≠0 := by
  induction T with
  | nil => exact False.elim (h rfl)
  | cons p T ih =>
    by_cases e:p.1 i=0
    · have f:cost i j T≠0:=by rw [cost,e] at h;grind
      obtain ⟨g,m,r⟩:=ih f
      exact ⟨g,List.mem_cons_of_mem _ m,r⟩
    exact ⟨p,by simp,e⟩

theorem pivot {g:(V→K)×(V→K)} (h:g∈T) :
    ∃P:Panel V K, T.length=P.length+1 ∧ ∀i j,cost i j T=g.1 i*g.2 j+cost i j P := by
  induction T with
  | nil => cases h
  | cons a T ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨T,rfl,fun _ _=>rfl⟩
    obtain ⟨P,p,q⟩:=ih m
    refine ⟨a::P,by simp [p],?_⟩
    intro i j
    simp only [cost,q]
    grind

def trim (T:Panel V K) (z:V) (g:V→K) : Panel V K:=
  T.map (fun p=>(fun i=>g z*p.1 i - g i*p.1 z,p.2))

theorem eliminate (T:Panel V K) (z:V) (g:V→K) (i j:V) :
    cost i j (trim T z g)=g z*cost i j T-g i*cost z j T := by
  induction T with
  | nil => simp [cost,trim];grind
  | cons a T ih =>
    change (g z*a.1 i-g i*a.1 z)*a.2 j+cost i j (trim T z g)=_
    rw [ih];simp only [cost]
    grind

theorem step (h:cost z j T≠0) : ∃P:Panel V K,T.length=P.length+1 ∧
    ∀i u:V,cost z u T=0→(cost i u T=0 ↔ cost i u P=0) := by
  obtain ⟨g,q,f⟩ := nonzero h
  obtain ⟨P,c,m⟩ := pivot q
  refine ⟨trim P z g.1,by simp [trim,c],?_⟩
  intro i u k
  have b:cost i u (trim P z g.1)=g.1 z*cost i u T:=by
    rw [eliminate,m i u]
    rw [m z u] at k
    grind
  rw [b]
  grind

end
end Array101.Foil
#print axioms Array101.Foil.step