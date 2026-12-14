import FoilTrace101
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

variable {p q:V→Pair K} {o:E→K} {S:E→Pair K} {i j:V} {P R:E→Prop}

def triple (d:Nat):=2*d*(2*d)
def need (d:Nat):=triple (2*(2*(2*(2*(2*d)))))
def dots (o:E→K) (S:E→Pair K) (e:E):=(o e,(S e).1)
def clump (t:List E) (o:E→K) (S:E→Pair K) (n d:Nat) :=
  ∃v:K×K,n^2≤d*(block t (dots o S) v).length

omit [Field K] in
theorem clump.extend (h:clump l o S n d) (z:l.Sublist t) (le:d≤k):
    clump t o S n k:=by
  obtain ⟨v,i⟩:=h
  exact ⟨v,Nat.le_trans i (Nat.mul_le_mul le (z.filter _).length_le)⟩

omit [Field K] in
theorem along (z:Ready s t a b c)
    (size:s.length^2≤d*t.length) (np:0<s.length)
    (ca:∀e∈t,∀f∈t,a e=a f→dots o S e=dots o S f)
    (cb:∀e∈t,∀f∈t,b e=b f→dots o S e=dots o S f) :
    clump t o S s.length (triple d):=by
  rw [Nat.pow_two] at size
  obtain ⟨l,h,big,e,he,pay⟩:=seat z size np
  refine ⟨dots o S e,Nat.le_trans (by rw [Nat.pow_two];exact big) (Nat.mul_le_mul_left _ ?_)⟩
  refine (z.nd.sublist h).length_le_of_subset ?_
  intro f hf
  obtain ⟨g,hg,u,v⟩:=pay f hf
  exact picked.mpr ⟨h.subset hf,(cb _ hg _ (h.subset hf) v).symm.trans (ca _ hg _ he u)⟩

theorem hit (size:s.length^2≤d*t.length) (cover:∀e∈t,P e ∨ R e):
    ∃l:List E,l.Sublist t ∧ s.length^2≤2*d*l.length ∧ ((∀e∈l,P e) ∨ (∀e∈l,R e)):=by
  have k:=congrArg (d*·) (cntSplit t P)
  rw [Nat.mul_add] at k
  by_cases b: d*count t P < d*count t (fun e=>¬P e)
  · refine ⟨Hol.select t (fun e=>¬P e),List.filter_sublist,?_,Or.inr ?_⟩
    · change s.length^2≤2*d*count t (fun e=>¬P e)
      rw [Nat.mul_assoc];omega
    intro e he
    exact (cover _ (select_in he).1).resolve_left (select_in he).2
  refine ⟨Hol.select t P,List.filter_sublist,?_,Or.inl fun _ h=>(select_in h).2⟩
  change s.length^2≤2*d*count t P
  rw [Nat.mul_assoc];omega

theorem ray.same (h:ray o S e X f) {r:E} (i:ray o S e X r)
    (u:moves p q o S f j) (v:moves p q o S r j) (neq:(p j).1≠X):
    dots o S f=dots o S r:=by
  unfold ray at h i
  have w:(o f-o r)*((p j).1-X)=0:=by have:=u.1;have:=v.1;grind
  exact Prod.ext (by grind [dots]) (by grind [dots])

theorem Course.rays (z:Ready s t a b c) (g:Course t a b c p q o S)
    (np:0<s.length) (size:s.length^2≤d*t.length)
    (lit:∀f∈t,ray o S e X f) :
    clump t o S s.length (triple (2*(2*d))):=by
  have either (f:E) (_hf:f∈t):(p (a f)).1=X ∨
      (p (b f)).1=X ∨ ((p (a f)).1≠X ∧ (p (b f)).1≠X):=by grind
  obtain ⟨l,sl,big,m⟩:=hit size either
  have mono {r:E→V} (step:∀f∈t,moves p q o S f (r f))
      {L:List E} (hl:L.Sublist t) (h:∀f∈L,(p (r f)).1≠X)
      (f:E) (hf:f∈L) (j:E) (hj:j∈L) (eq:r f=r j):dots o S f=dots o S j:=by
    have u:=step _ (hl.subset hf)
    rw [eq] at u
    exact (lit _ (hl.subset hf)).same (lit _ (hl.subset hj)) u (step _ (hl.subset hj)) (h _ hj)
  rcases m with m|m
  · have v:Ready s t b c a:=⟨z.nd,z.kb,z.kc,z.ka,z.bc,
      fun e he f hf h g=>z.ab _ he _ hf g h,fun e he f hf h g=>z.ac _ he _ hf g h⟩
    refine (along (v.cut sl) big np
      (mono g.next sl (fun f hf=>by have:=g.ab f (sl.subset hf);have:=m f hf;grind))
      (mono g.last sl (fun f hf=>by have:=g.ac f (sl.subset hf);have:=m f hf;grind))).extend sl ?_
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨L,h,u,j⟩:=hit big m
  have f:=h.trans sl
  rcases j with j|j
  · have v:Ready s t a c b:=⟨z.nd,z.ka,z.kc,z.kb,z.ac,z.ab,
      fun e he f hf h g=>z.bc _ he _ hf g h⟩
    exact (along (v.cut f) u np
      (mono g.first f (fun e he=>by have:=g.ab e (f.subset he);have:=j e he;grind))
      (mono g.last f (fun e he=>by have:=g.bc e (f.subset he);have:=j e he;grind))).extend f (Nat.le_refl _)
  exact (along (z.cut f) u np (mono g.first f (fun _ h=>(j _ h).1))
    (mono g.next f (fun _ h=>(j _ h).2))).extend f (Nat.le_refl _)

end
end Array101.Foil
#print axioms Array101.Foil.Course.rays