import FoilLit101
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

variable {p q:V→Pair K} {o:E→K} {S:E→Pair K} {i j:V}
theorem Course.light (z:Ready s t a b c) (g:Course t a b c p q o S)
    (np:0<s.length) (size:s.length^2≤d*t.length)
    (lit:∀f∈t,o e=o f ∨ ray o S e (p (a e)).1 f ∨ ray o S e (p (b e)).1 f ∨
      ray o S e (p (c e)).1 f) :
    clump t o S s.length (need d):=by
  obtain ⟨L,h,big,l⟩:=hit size lit
  rcases l with l|l
  · have mono {r:E→V} (step:∀f∈t,moves p q o S f (r f))
        (j:E) (hj:j∈L) (k:E) (hk:k∈L) (eq:r j=r k):dots o S j=dots o S k:=by
      have v:=(l _ hj).symm.trans (l _ hk)
      have u:=(step _ (h.subset hj)).1
      have w:=(step _ (h.subset hk)).1
      rw [v,eq] at u
      exact Prod.ext v (by grind [dots])
    refine (along (z.cut h) big np (mono g.first) (mono g.next)).extend h ?_
    unfold need triple
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨M,u,x,k⟩:=hit big l
  have f:=u.trans h
  rcases k with k|k
  · refine (Course.rays (z.cut f) (g.cut f) np x k).extend f ?_
    unfold need triple
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨N,m,y,j⟩:=hit x k
  have r:=m.trans f
  rcases j with j|j
  · exact (Course.rays (z.cut r) (g.cut r) np y j).extend r (Nat.le_refl _)
  exact (Course.rays (z.cut r) (g.cut r) np y j).extend r (Nat.le_refl _)

theorem Course.flux (z:Ready s t a b c) (g:Course t a b c p q o S)
    (np:0<s.length) (size:s.length^2≤d*t.length)
    (lit:∀e∈t,area (p (a e)) (p (b e)) (p (c e))≠0) :
    clump t o S s.length (need (toll d)):=by
  obtain ⟨l,h,f,u,v,r⟩:=triangle z size np
    (fun e he=>(g.first e he).dash (g.next e he))
    (fun e he=>(g.first e he).dash (g.last e he))
    (fun e he=>(g.next e he).dash (g.last e he))
  have pos:0<l.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos np) f)
  obtain ⟨e,he⟩:=List.exists_mem_of_length_pos pos
  have glow (r₀:E) := (g.cut h).tracks (f:=r₀) u v r he (lit e (h.subset he))
  exact (Course.light (z.cut h) (g.cut h) np f glow).extend h (Nat.le_refl _)

end
end Array101.Foil
#print axioms Array101.Foil.Course.flux