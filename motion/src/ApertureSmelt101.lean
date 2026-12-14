import ApertureOre101
/- A finite increasing sequence of closed predicates exhausting algebraic dependence. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

def spanPart (S:K→Prop) (J:Nat→List K) (s l:List K) : Nat → K→Prop
  | 0 => fun x=> x=0 ∨ x∈l
  | n+1 => fun x=>
    let P:=spanPart S J s l n
    P x ∨ binary (· - ·) P P x ∨ binary (· * ·) (ore S J s n) P x

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expand (h:m≤n) : Below (spanPart S J s l m) (spanPart S J s l n):=by
  intro x a
  induction h with
  | refl=>exact a
  | step _ ih=>exact .inl ih

theorem settled_part (cp:Supremum K) (p:Pilots A L s) (q:Pilots A L' l)
    (J:Nat→List K) (S:K→Prop) (k:Nat) :
    Settles A (fun n=>spanPart S J (L n) (L' n) k) (spanPart S J s l k):=by
  induction k with
  | zero=>exact (single (Follows.fixed A 0)).union q
  | succ n ih=>
    exact ih.union ((ih.operation ih (op:=fun x y=>x-y) (fun {_ _ _ _} a b=>a.sub b)).union
      ((settled_ore cp p J S n).operation ih (op:=fun x y=>x*y) (fun {_ _ _ _} a b=>a.prod b)))

theorem spanPart_correct (h:spanPart S J s l n x) : Span (Gen S s) l x:=by
  induction n generalizing x with
  | zero=>
    rcases h with rfl|a
    · exact .zero
    exact .use a
  | succ n ih=>
    rcases h with a|⟨x,y,a,b,rfl⟩|⟨x,y,a,b,rfl⟩
    · exact ih a
    · exact .sub (ih a) (ih b)
    · exact .smul (ore_correct a) (ih b)

theorem exists_part (cp:Supremum K) (p:Listed S J) (h:Span (Gen S s) l x) :
    ∃n,spanPart S J s l n x:=by
  induction h with
  | zero=>exact ⟨0,.inl rfl⟩
  | use a=>exact ⟨0,.inr a⟩
  | @sub x y _ _ m n=>
    obtain ⟨i,a⟩:=m
    obtain ⟨j,b⟩:=n
    exact ⟨i+j+1,.inr (.inl ⟨x,y,expand (by omega:i≤i+j) a,
      expand (by omega:j≤i+j) b,rfl⟩)⟩
  | @smul x c m _ n=>
    obtain ⟨i,a⟩:=has_ore cp p m
    obtain ⟨j,b⟩:=n
    exact ⟨i+j+1,.inr (.inr ⟨c,x,stage (by omega:i≤i+j) a,
      expand (by omega:j≤i+j) b,rfl⟩)⟩

def Rooted (S:K→Prop) (J:Nat→List K) (k:Nat) (s:List K) (x:K) :=
  ∃m:Nat, m≤k ∧ spanPart S J s (powers x m) k (x^m)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Rooted.grow (h:Rooted S J k s x) (e:k≤m) : Rooted S J m s x:=by
  obtain ⟨i,t,a⟩:=h
  exact ⟨i,Nat.le_trans t e,expand e a⟩

theorem Rooted.dep (h:Rooted S J k s x) : Dep (Gen S s) x:=by
  obtain ⟨m,_,d⟩:=h
  exact ⟨m,spanPart_correct d⟩

theorem exists_rooted (cp:Supremum K) (p:Listed S J) (h:Dep (Gen S s) x) :
    ∃k,Rooted S J k s x:=by
  obtain ⟨m,t⟩:=h
  obtain ⟨k,r⟩:=exists_part cp p t
  exact ⟨m+k,m,by omega,expand (by omega:k≤m+k) r⟩

theorem remains_rooted (cp:Supremum K) (p:Pilots A L s) (t:Follows A u x)
    (h:A.p (fun n=>Rooted S J k (L n) (u n))) : Rooted S J k s x:=by
  obtain ⟨m,b,w⟩:=A.some (List.range (k+1))
    (fun n i=>spanPart S J (L n) (powers (u n) i) k (u n^i))
    (A.more h fun _ q=>by
      obtain ⟨i,z,v⟩:=q
      exact ⟨i,List.mem_range.mpr (by omega),v⟩)
  obtain ⟨y,g,e⟩:=settled_part cp p (pilots_powers t m) J S k _ w
  have a:y=x^m:=same_limit e (lift_pow t m) rfl
  rw [a] at g
  exact ⟨m,by have:=List.mem_range.mp b;omega,g⟩

end
end Aperture101.Dial
