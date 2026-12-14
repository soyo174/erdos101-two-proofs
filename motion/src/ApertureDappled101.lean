import ApertureFlowline101
/- The affine chart change and projective velocity gauge preserve nonzero polynomials, uniformly in scale. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

open Array101.Reed (combine combine_apply upper sealedLinear steadied gain drop renew)
open Array101.Abel (box mem_box)

namespace Weft
abbrev Index (q:Nat):=Fin 7 ⊕ (Fin q × Bool)
variable {A₀:Plan K} {w₁:Index q₀→K}

def axes (q:Nat):List (Index q):=
  span7.map Sum.inl++(thread (List.finRange q)).map Sum.inr

theorem axes_len (q:Nat):(axes q).length=7+2*q:=by
  simp only [axes,List.length_append,List.length_map,thread_len,List.length_finRange];rfl

theorem axes_nd (q:Nat):(axes q).Nodup:=by
  rw [axes,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {_ _} h=>fun e=>h (Sum.inl.inj e)) seven_nd
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {_ _} h=>fun e=>h (Sum.inr.inj e)) (thread_nd _ (List.nodup_finRange _))
  intro i u j v
  obtain ⟨_,_,rfl⟩:=List.mem_map.mp u
  obtain ⟨_,_,rfl⟩:=List.mem_map.mp v
  intro a;cases a

theorem axes_all (q:Nat) (i:Index q):i∈axes q:=by
  rcases i with i|⟨j,b⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,seven_mem i,rfl⟩)
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨(j,b),?_,rfl⟩
  rw [thread,List.mem_reverse]
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,by cases b <;> simp⟩

def banks (x:Index q₀→K):List (K×K):=
  (List.finRange q₀).map fun i=>(x (.inr (i,true)),x (.inr (i,false)))

def book (x:Index q₀→K):List K:=(axes q₀).map x

def send (A:Plan K) (a b c α:K) (x:Index q₀→K):Index q₀→K:=
  let z:=(x (.inl 5)-a)*c
  let w:=(x (.inl 6)-b)*c
  let e:=cache A.1 A.2 (z,w) (banks x) (x (.inl 3)*c,x (.inl 4)*c)
  Sum.elim (point7 (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (α*e.1) (α*e.2) z w)
    (fun i=>x (.inr i))

def unwind (A:Plan K) (a b c α:K) (x:Index q₀→K):List K:=
  let z:=x (.inl 5)
  let w:=x (.inl 6)
  [x (.inl 0),x (.inl 1),x (.inl 2),
    c⁻¹*(α⁻¹*x (.inl 3)+(A.1.m₀ z w+strip A.2 (banks x) z w false)),
    c⁻¹*(α⁻¹*x (.inl 4)+(A.1.b₀ z w+strip A.2 (banks x) z w true)),
    a+c⁻¹*z,b+c⁻¹*w]++(Atrium.keys (banks x)).reverse

def grade (q n:Nat):Nat:=(7+2*q)*(n*2)+1

section field
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [Field K] in
theorem book_eq (x:Index q₀→K):book x=
    [x (.inl 0),x (.inl 1),x (.inl 2),x (.inl 3),x (.inl 4),x (.inl 5),x (.inl 6)]++
      (Atrium.keys (banks x)).reverse:=by
  simp [book,axes,span7,thread,Atrium.keys,banks,List.map_flatMap,List.flatMap_map]

theorem invert (A:Plan K) (a b:K) (cp:c≠0) (ap:α≠0) (x:Index q₀→K):
    unwind A a b c α (send A a b c α x)=book x:=by
  have l (u m:K):c⁻¹*(α⁻¹*(α*(u*c-m))+m)=u:=by
    have p:=Field.inv_mul_cancel cp
    rw [←Semiring.mul_assoc α⁻¹,Field.inv_mul_cancel ap]
    grind
  have q (u x:K):u+c⁻¹*((x-u)*c)=x:=by have:=Field.inv_mul_cancel cp;grind
  rw [book_eq]
  let z:=(x (.inl 5)-a)*c
  let w:=(x (.inl 6)-b)*c
  change [x (.inl 0),x (.inl 1),x (.inl 2),
    c⁻¹*(α⁻¹*(α*(x (.inl 3)*c-(A.1.m₀ z w+strip A.2 (banks x) z w false)))+
      (A.1.m₀ z w+strip A.2 (banks x) z w false)),
    c⁻¹*(α⁻¹*(α*(x (.inl 4)*c-(A.1.b₀ z w+strip A.2 (banks x) z w true)))+
      (A.1.b₀ z w+strip A.2 (banks x) z w true)),a+c⁻¹*z,b+c⁻¹*w]++(Atrium.keys (banks x)).reverse=_
  rw [l,l,q a (x (.inl 5)),q b (x (.inl 6))]

theorem color_motor (M:Motor K):
    Tint 2 (fun x:Index q₀→K=>M.m₀ (x (.inl 5)) (x (.inl 6))) ∧
    Tint 2 (fun x:Index q₀→K=>M.b₀ (x (.inl 5)) (x (.inl 6))):=by
  have p:=Tint.coord (K:=K) (Sum.inl 5:Index q₀)
  have q:=Tint.coord (K:=K) (Sum.inl 6:Index q₀)
  have v:Tint 1 (fun x:Index q₀→K=>M.d-x (.inl 5)*M.b):=
    (Tint.lit _).sub (p.mul (Tint.lit (n:=0) M.b))
  unfold Motor.m₀ Motor.b₀
  exact ⟨((Tint.lit _).sub (p.mul (Tint.lit (n:=1) M.a))).sum (v.mul p) |>.sum
      (q.mul ((Tint.lit _).sum (p.mul (Tint.lit (n:=0) M.j)))),
    ((Tint.lit _).sub (p.mul (Tint.lit (n:=1) M.p))).sum (v.mul q) |>.sum
      ((q.mul (Tint.lit (n:=0) M.j)).mul q)⟩

theorem color_rail (o:Bool) (A:List (Rail K)):
    Tint 2 (fun x:Index q₀→K=>strip A (banks x) (x (.inl 5)) (x (.inl 6)) o):=by
  unfold banks
  generalize List.finRange q₀=L
  induction A generalizing L with
  | nil=>exact Tint.lit _
  | cons p A ih=>
    cases L with
    | nil=>exact Tint.lit _
    | cons i l=>
      have a:Tint 1 (fun x:Index q₀→K=>fee p (x (.inl 5)) (x (.inl 6))):=
        ((Tint.lit _).sub ((Tint.coord _).mul (Tint.lit (n:=0) p.1))).sum
          ((Tint.coord _).scale p.2.2)
      cases o <;> exact (a.mul (Tint.coord _)).sum (ih l)


theorem tinted (A:Plan K) (a b c α:K) (n:Nat) (F:ChartCoef K):
    Tint ((7+2*q₀)*(n*2)) (fun x:Index q₀→K=>script n F (unwind A a b c α x)):=by
  let o:=Sum.inl (β:=Fin q₀×Bool) (α:=Fin 7)
  let w:=(thread (List.finRange q₀)).map fun i=>fun x:Index q₀→K=>x (.inr i)
  let l:List ((Index q₀→K)→K):=
    [fun x=>x (o 0),fun x=>x (o 1),fun x=>x (o 2),
      fun x=>c⁻¹*(α⁻¹*x (o 3)+(A.1.m₀ (x (o 5)) (x (o 6))+
        strip A.2 (banks x) (x (o 5)) (x (o 6)) false)),
      fun x=>c⁻¹*(α⁻¹*x (o 4)+(A.1.b₀ (x (o 5)) (x (o 6))+
        strip A.2 (banks x) (x (o 5)) (x (o 6)) true)),
      fun x=>a+c⁻¹*x (o 5),fun x=>b+c⁻¹*x (o 6)]++w
  have d:l.length=7+2*q₀:=by
    simp only [l,w,List.length_append,List.length_map,thread_len,List.length_finRange];rfl
  have r:(fun x:Index q₀→K=>unwind A a b c α x)=(fun x=>l.map (fun g=>g x)):=by
    funext x
    simp [unwind,l,w,o,thread,Atrium.keys,banks,List.map_flatMap,List.flatMap_map]
  simp only [show ∀x,unwind A a b c α x=l.map (fun g=>g x) from congrFun r,←d]
  apply Mast.tint_list
  intro g h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (Tint.coord _).raise (by decide)
    · exact (Tint.coord _).raise (by decide)
    · exact (Tint.coord _).raise (by decide)
    · exact ((((Tint.coord _).raise (by decide : 1≤2)).scale α⁻¹).sum
        ((color_motor A.1).1.sum (color_rail false A.2))).scale c⁻¹
    · exact ((((Tint.coord _).raise (by decide : 1≤2)).scale α⁻¹).sum
        ((color_motor A.1).2.sum (color_rail true A.2))).scale c⁻¹
    all_goals exact (Tint.lit _).sum (((Tint.coord _).raise (by decide : 1≤2)).scale c⁻¹)
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
  exact (Tint.coord _).raise (by decide)

end field

theorem changed (A:Plan K) (a b:K) (cp:c≠0) (ap:α≠0)
    (active:∃i∈ilist n (7+2*q₀),F i≠0):
    ∃G:ChartCoef K,(∃i∈ilist (grade q₀ n) (7+2*q₀),G i≠0) ∧
      ∀x:Index q₀→K,script (grade q₀ n) G (book (send A a b c α x))=
        script n F (book x):=by
  obtain ⟨G,h⟩:=(tinted A a b c α n F).inked (axes_all q₀)
  have w (x:Index q₀→K):script (grade q₀ n) G (book (send A a b c α x))=script n F (book x):=by
    change ink (grade q₀ n) (axes q₀) G (send A a b c α x)=_
    rw [grade,h,invert A a b cp ap]
  refine ⟨G,?_,w⟩
  obtain ⟨x,p⟩:=ink_nonzero (n:=n) (f₄:=F) (axes_nd q₀) (by rwa [axes_len])
  apply Classical.byContradiction
  intro no
  apply p
  change script n F (book x)=0
  rw [← w]
  apply script_zero
  rw [book,List.length_map,axes_len]
  exact fun i m=>Classical.byContradiction (fun e=>no ⟨i,m,e⟩)

def pack (k:Nat) (X:V→K) (W W₀:Quad V→K×K)
    (σ τ:Quad V→Fin (q₀+1+1)→K) (e:Quad V):Index q₀→K:=
  Sum.elim (point7 (X (pick k .C e)) (X (pick k .B e)) (X (pick k .A e))
    (W₀ e).1 (W₀ e).2 (W e).1 (W e).2)
    (fun i=>if i.2 then σ e i.1.succ.succ else τ e i.1.succ.succ)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pack_banks (k:Nat) (X:V→K) (W W₀:Quad V→K×K)
    (σ τ:Quad V→Fin (q₀+1+1)→K) (e:Quad V):
    banks (pack k X W W₀ σ τ e)=outlines (σ e) (τ e):=by
  simp [pack,banks,outlines,extra,Function.comp_def]

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pack_book (k:Nat) (X:V→K) (W W₀:Quad V→K×K)
    (σ τ:Quad V→Fin (q₀+1+1)→K) (e:Quad V):
    book (pack k X W W₀ σ τ e)=long7 k X W W₀ σ τ e:=by
  rw [book_eq,pack_banks];rfl

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem send_book (A:Plan K) (a b c α:K) (k:Nat) (X:V→K) (W W₀:Quad V→K×K)
    (σ τ:Quad V→Fin (q₀+1+1)→K) (e:Quad V):
    book (send A a b c α (pack k X W W₀ σ τ e))=
      long7 k X (recenter W a b c)
        (widenW (recenter W a b c) (magnify W₀ c)
          (fun e=>outlines (σ e) (τ e)) A α) σ τ e:=by
  rw [book_eq]
  have eq:banks (send A a b c α (pack k X W W₀ σ τ e))=outlines (σ e) (τ e):=pack_banks k X W W₀ σ τ e
  rw [eq]
  unfold send
  rw [pack_banks];rfl
end Weft
end Ridge
end
end Aperture101.Motion
