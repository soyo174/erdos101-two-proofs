import ApertureDiameter101
/- Open majority tests give antipodal colors; a sufficiently fine edge cannot bear opposite majorities. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


namespace Borsuk
open Array101.Hol (count)
open Array101.Harp (dot)
variable {N:Nat}

variable {f g:List V→Bool} {a:V} {L:List V} {R:V→V} {μ:List V→V}
  {j n:Nat} {h:V→Prop} {color:V→Nat} {sgn:V→Bool} {b₀:Bool}
open Array101.Harp (unit Linear dot_linear)
variable {a₀ b₁:Vec K N} {q:Vec K N→K} {L₁ L₂:List (Vec K N)} {p:Fin (N+1)}
  {d₀ r₀ δ ε:K}
variable {a b:K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Hol (count_mono)
variable {s:List (List V)} {u:V→Vec K N} {t:List V}

def Vote (ε:K) (u:V→Vec K N) (c:Vec K N) (t:List V):Prop:=
  t.length<2*count t (fun v=>ε<dot c (u v))

def Candidate (ε:K) (u:V→Vec K N) (s:List (List V)) (c:Vec K N) (j:Nat):Prop:=
  j<s.length ∧ (Vote ε u c (s[j]?.getD []) ∨ Vote ε u (anti c) (s[j]?.getD []))

def number (P:Nat→Prop):Nat:=if e:∃j,P j then e.choose else 0

def idx (ε:K) (u:V→Vec K N) (s:List (List V)) (c:Vec K N):Nat:=
  number (Candidate ε u s c)

def voice (ε:K) (u:V→Vec K N) (s:List (List V)) (c:Vec K N):Bool:=
  decide (Vote ε u c (s[idx ε u s c]?.getD []))

theorem majority {P Q:V→Prop} (a:t.length<2*count t P) (b:t.length<2*count t Q):
    ∃x∈t,P x ∧ Q x:=by
  apply Classical.byContradiction
  intro no
  have h:count t P+count t Q≤t.length:=by
    clear a b
    induction t with
    | nil=>exact Nat.le_refl _
    | cons x l ih=>
      have p:¬(P x ∧ Q x):=fun z=>no ⟨x,.head _,z⟩
      have g:=ih (by rintro ⟨y,t,v⟩;exact no ⟨y,.tail x t,v⟩)
      simp only [count,List.filter_cons] at *
      split <;> split <;>grind
  omega

theorem Vote.oppose (p:Vote ε u a₀ t) (q:Vote ε u (anti b₁) t):
    ∃v∈t,2*ε<dot (u v) a₀-dot (u v) b₁:=by
  obtain ⟨v,h,a,b⟩:=majority p q
  rw [commute_dot] at a
  rw [commute_dot,lin_anti (dot_linear _)] at b
  exact ⟨v,h,by grind⟩

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Candidate.picked (e:∃j,Candidate ε u s a₀ j):
    Candidate ε u s a₀ (idx ε u s a₀):=by
  unfold idx number;rw [dif_pos e];exact e.choose_spec

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem idx_anti (ε:K) (u:V→Vec K N) (s:List (List V)) (c:Vec K N):
    idx ε u s (anti c)=idx ε u s c:=by
  have v:Candidate ε u s (anti c)=Candidate ε u s c:=by
    funext j;unfold Candidate;rw [anti_twice];grind
  unfold idx;rw [v]

theorem signs (p:0<ε) (e:∃j,Candidate ε u s a₀ j):
    Signed anti (idx ε u s) (voice ε u s) a₀:=by
  refine ⟨idx_anti _ _ _ _,?_⟩
  unfold voice
  rw [idx_anti]
  let l:=s[idx ε u s a₀]?.getD []
  have w:¬(Vote ε u a₀ l ∧ Vote ε u (anti a₀) l):=by
    rintro ⟨a,b⟩
    obtain ⟨_,_,v⟩:=a.oppose b
    grind
  have v:Vote ε u a₀ l ∨ Vote ε u (anti a₀) l:=(Candidate.picked e).2
  change decide (Vote ε u (anti a₀) l)=(!decide (Vote ε u a₀ l))
  by_cases h:Vote ε u a₀ l
  · simp [h,show ¬Vote ε u (anti a₀) l by grind]
  simp [h,show Vote ε u (anti a₀) l by grind]


theorem close_voice (p:0<ε) (h:∀v∈s.flatten,Fine (dot (u v)) ε L₁)
    (a:∃j,Candidate ε u s a₀ j) (b:∃j,Candidate ε u s b₁ j)
    (av:a₀∈L₁) (bv:b₁∈L₁) (r:idx ε u s a₀=idx ε u s b₁):
    voice ε u s a₀=voice ε u s b₁:=by
  unfold voice;rw [r]
  have aa:=Candidate.picked a
  rw [r] at aa
  have bb:=Candidate.picked b
  let t:=s[idx ε u s b₁]?.getD []
  have e:t∈s:=by
    unfold t
    rw [List.getElem?_eq_getElem bb.1]
    exact List.getElem_mem _
  have l (x y:Vec K N) (vx:x∈L₁) (vy:y∈L₁) (hx:Vote ε u x t) (hy:Vote ε u (anti y) t):False:=by
    obtain ⟨j,hj,g⟩:=hx.oppose hy
    have z:=h j (List.mem_flatten.mpr ⟨t,e,hj⟩) x vx y vy
    grind only
  change decide (Vote ε u a₀ t)=decide (Vote ε u b₁ t)
  by_cases x:Vote ε u a₀ t
  · have y:Vote ε u b₁ t:=bb.2.resolve_right (l a₀ b₁ av bv x)
    simp [x,y]
  have y:¬Vote ε u b₁ t:=fun v=>l b₁ a₀ bv av v (aa.2.resolve_left x)
  simp [x,y]

theorem soft (cp:Supremum K) (s:List (List V)) (hs:s.length≤N) (u:V→Vec K N)
    (p:0<ε):
    ∃c:Vec K N,Surface c ∧ ∀t∈s,¬Vote ε u c t ∧ ¬Vote ε u (anti c) t:=by
  apply Classical.byContradiction;intro no
  have any (c:Vec K N) (h:Surface c):∃j,Candidate ε u s c j:=by
    apply Classical.byContradiction;intro z
    refine no ⟨c,h,?_⟩
    intro t v
    obtain ⟨i,l,rfl⟩:=List.mem_iff_getElem.mp v
    have w:¬(Vote ε u c s[i] ∨ Vote ε u (anti c) s[i]):=by
      intro b;apply z;refine ⟨i,l,?_⟩
      rw [List.getElem?_eq_getElem l];exact b
    grind
  obtain ⟨d,_,q,_⟩:=extreme id (s.flatten.flatMap (fun x=>(List.finRange (N+1)).map (u x)))
  obtain ⟨k,m⟩:=mesh cp N d p
  obtain ⟨L,l,W,w,v,h,z,g,r,e⟩:=tucker (R:=anti (K:=K) (N:=N)) (u:=poleAt K N)
    (n:=N) (k:=k) (color:=idx ε u s) (sgn:=voice ε u s)
    anti_twice odd_blend (fun _=>rfl)
    (fun _ t _ a _ b v x=>signs p (any v (inside_surface a t b v x)))
    (fun _ a _ b v x=>Nat.lt_of_lt_of_le
      (Candidate.picked (any v (inside_surface a (Nat.le_refl _) b v x))).1 hs)
  apply e
  refine close_voice p ?_ (any _ (inside_surface l (Nat.le_refl _) w v h))
    (any _ (inside_surface l (Nat.le_refl _) w z g)) h g r
  intro j v
  apply m _ (dot_linear _) _ _ l _ w
  intro i;rw [commute_dot,read_unit]
  exact q _ (List.mem_flatMap.mpr ⟨j,v,List.mem_map_of_mem (List.mem_finRange i)⟩)

end Borsuk

end
end Aperture101.Motion
