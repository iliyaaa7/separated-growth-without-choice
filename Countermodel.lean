import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.ZFC.Basic

/-!
# A symmetric countermodel for the final edit of MathOverflow 424726
Source: Charles Wang, https://mathoverflow.net/questions/424726
Credit: @iliyaaa7, with AI assistance from OpenAI Codex (GPT-6).

The ambient mathematics is classical. The constructed membership structure
satisfies precisely the required ZF axioms and has no separated ranking.
No transitive ground model or consistency axiom is assumed. Countable hulls
and descending sequences are chosen together, with a countable list of
requirements for each finite tuple. This lets the symmetry argument run
before choosing the final hull.
-/

/-!
# Choicelessly assigning ordinals to fast growing functions
Source: Charles Wang, https://mathoverflow.net/questions/424726
Credit: @iliyaaa7

We follow the final edit (partial domain, strict separation of fibres).
"Choicelessly" asks whether ZF entails existence. We use the semantic
formulation over set-sized first-order models, including nonstandard ones.
By completeness and downward Lowenheim-Skolem, carriers in Type suffice.
All ordinals, natural numbers, functions and comparisons are internal.
-/

namespace OMA.S_mo_424726

variable {M : Type}

/-- Truth predicates of finite first-order formulas in the language of
membership. An environment supplies parameters via the other free slots. -/
inductive FormulaPred (E : M → M → Prop) : ((ℕ → M) → Prop) → Prop where
  | eqv (i j : ℕ) : FormulaPred E (fun s => s i = s j)
  | mem (i j : ℕ) : FormulaPred E (fun s => E (s i) (s j))
  | neg {p} : FormulaPred E p → FormulaPred E (fun s => ¬ p s)
  | conj {p q} : FormulaPred E p → FormulaPred E q → FormulaPred E (fun s => p s ∧ q s)
  | ex (i : ℕ) {p} : FormulaPred E p →
      FormulaPred E (fun s => ∃ x, p (Function.update s i x))

variable (E : M → M → Prop)

def Sub (a b : M) : Prop := ∀ x, E x a → E x b

def Succ (a b : M) : Prop := ∀ x, E x b ↔ E x a ∨ x = a

/-- First-order ZF with the separation and replacement schemes.
Foundation is internal and does not impose external well-foundedness. -/
structure ModelsZF : Prop where
  emptySet : ∃ a, ∀ x, ¬ E x a
  ext : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  pair : ∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b
  unionSet : ∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y
  power : ∀ a, ∃ b, ∀ x, E x b ↔ Sub E x a
  infinity : ∃ a z, (∀ x, ¬ E x z) ∧ E z a ∧ ∀ x, E x a → ∃ y, Succ E x y ∧ E y a
  foundation : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  sep : ∀ p, FormulaPred E p → ∀ (s : ℕ → M) a, ∃ b, ∀ x,
    E x b ↔ E x a ∧ p (Function.update s 0 x)
  repl : ∀ p, FormulaPred E p → ∀ (s : ℕ → M) a,
    (∀ x, E x a → ∃! y, p (Function.update (Function.update s 0 x) 1 y)) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ p (Function.update (Function.update s 0 x) 1 y)

def Ord (a : M) : Prop :=
  (∀ x, E x a → Sub E x a) ∧
  ∀ x y, E x a → E y a → x = y ∨ E x y ∨ E y x

def LimitOrd (a : M) : Prop :=
  Ord E a ∧ (∃ x, E x a) ∧ ∀ x, E x a → ∃ y, E y a ∧ E x y

def PairCode (p x y : M) : Prop :=
  ∀ z, E z p ↔ (∀ t, E t z ↔ t = x) ∨ (∀ t, E t z ↔ t = x ∨ t = y)

def AtVal (f x y : M) : Prop := ∃ p, E p f ∧ PairCode E p x y

def Func (f a b : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ PairCode E p x y) ∧
  ∀ x, E x a → ∃! y, AtVal E f x y

def Counted (w a : M) : Prop :=
  ∃ f, Func E f a w ∧ ∀ x y z, AtVal E f x z → AtVal E f y z → x = y

def Earlier (w x y : M) : Prop :=
  ∃ k, E k w ∧ ∀ n, E n w → E k n →
    ∀ u v, AtVal E x n u → AtVal E y n v → E u v

def HasRanking : Prop :=
  ∃ w a D f, LimitOrd E w ∧ (∀ i, E i w → ¬ LimitOrd E i) ∧
    Ord E a ∧ ¬ Counted E w a ∧ (∀ i, E i a → Counted E w i) ∧
    (∀ x, E x D → Func E x w w) ∧ Func E f D a ∧
    (∀ i, E i a → ∃ x, E x D ∧ AtVal E f x i) ∧
    ∀ x y i j, AtVal E f x i → AtVal E f y j → E i j → Earlier E w x y

end OMA.S_mo_424726

namespace MO424726.Product
abbrev Slot := ℕ × ℤ × ℕ

def col (c : Slot) := c.2.1

variable {A : Type} {ok : ℕ → A → Prop}
structure Cond (ok : ℕ → A → Prop) where
  val : Slot → Option A
  valid : ∀ c v, val c = some v → ok c.1 v
  fin : {c | val c ≠ none}.Finite

instance : Preorder (Cond ok) where
  le p q := ∀ c v, q.val c = some v → p.val c = some v
  le_refl _ _ _ h := h
  le_trans _ _ _ h g c v l := h c v (g c v l)

def used (p : Cond ok) := col '' {c | p.val c ≠ none}
theorem finUsed (p : Cond ok) : (used p).Finite := p.fin.image col
theorem has {p : Cond ok} {c v} (h : p.val c = some v) : col c ∈ used p :=
  ⟨c,by change p.val c ≠ none; rw [h]; simp,rfl⟩


def merge (p q : Cond ok) : Cond ok where
  val c := (p.val c).or (q.val c)
  valid c v h := by
    cases e : p.val c with
    | none => rw [e] at h; exact q.valid c v h
    | some a =>
      rw [e] at h
      have t : a = v := Option.some.inj h
      exact p.valid c v (t ▸ e)
  fin := by
    apply (p.fin.union q.fin).subset
    intro c h
    change (p.val c).or (q.val c) ≠ none at h
    by_cases hp : p.val c = none
    · rw [hp] at h; exact Or.inr h
    · exact Or.inl hp

theorem left (p q : Cond ok) : merge p q ≤ p := by
  intro c v h
  change (p.val c).or (q.val c) = some v
  rw [h];rfl


open scoped Classical in
noncomputable def splice (s : Set ℤ) (p q : Cond ok) : Cond ok where
  val c := if col c ∈ s then p.val c else q.val c
  valid c v h := by
    split at h
    · exact p.valid _ _ h
    · exact q.valid _ _ h
  fin := by
    apply (p.fin.union q.fin).subset
    intro c h
    change (if col c ∈ s then p.val c else q.val c) ≠ none at h
    split at h
    · exact Or.inl h
    · exact Or.inr h

theorem spliceLe {p q r : Cond ok} (s : Set ℤ) (h : q ≤ p) (k : r ≤ p) :
    splice s q r ≤ p := by
  intro c v e
  simp [splice,h c v e,k c v e]

theorem fresh (s t : Set ℤ) (hs : s.Finite) (ht : t.Finite) :
    ∃ k : ℤ, ∀ i ∈ s, k-i ∉ t := by
  obtain ⟨k,hk⟩ := ((hs.prod ht).image (fun z => z.1 + z.2)).exists_notMem
  exact ⟨k,fun i hi h => hk ⟨(i,k-i),⟨hi,h⟩,add_sub_cancel i k⟩⟩

abbrev Index := (Cardinal.beth Ordinal.omega0.{0}).ord.ToType

/- A reflection fixing a prescribed set of columns pointwise. -/
open scoped Classical in
noncomputable def perm (s : Set ℤ) (k i : ℤ) :=
  if i ∈ s ∨ k-i ∈ s then i else k-i

theorem permInv (s : Set ℤ) (k : ℤ) : Function.Involutive (perm s k) := by
  intro i
  by_cases h : i ∈ s ∨ k-i ∈ s
  · simp [perm,h]
  · push Not at h
    simp [perm,h.1,h.2]


/-- A concrete collapse product. In row n the allowed values are
ordinals below the initial ordinal of beth n. -/
def allowed (n : ℕ) (a : Index) :=
  Ordinal.typein ((· < ·) : Index → Index → Prop) a < (Cardinal.beth n).ord
end MO424726.Product

namespace MO424726.Product
open Cardinal
noncomputable abbrev K := Cardinal.beth Ordinal.omega0.{0}

theorem kLarge : aleph0 < K := by
  have t := Cardinal.beth_strictMono (lt_trans (show (0 : Ordinal.{0}) < 1 by simp)
    Ordinal.one_lt_omega0)
  rwa [Cardinal.beth_zero] at t

theorem smallPower {A : Type} (h : mk A < K) : mk (Set A) < K := by
  rw [mk_set]
  exact (Cardinal.isStrongLimit_beth.mpr
    Ordinal.isSuccLimit_omega0.isSuccPrelimit).isStrongPrelimit h

theorem smallProd {A B : Type} (h : mk A < K) (k : mk B < K) : mk (A × B) < K := by
  rw [mk_prod,lift_id,lift_id]
  exact mul_lt_of_lt kLarge.le h k

theorem indexSize : mk Index = K := by
  unfold Index
  rw [mk_toType,card_ord]

abbrev Values (n : ℕ) := {a : Index // allowed n a}
theorem smallValues (n : ℕ) : mk (Values n) < K := by
  let f : Values n → (Cardinal.beth n).ord.ToType := fun a =>
    Ordinal.ToType.mk ⟨Ordinal.typein ((· < ·) : Index → Index → Prop) a.val,a.property⟩
  have i : Function.Injective f := by
    intro a b e
    have t := congrArg Subtype.val (Ordinal.ToType.mk.injective e)
    exact Subtype.ext (Ordinal.typein_injective _ t)
  apply lt_of_le_of_lt (mk_le_of_injective i)
  rw [mk_toType,card_ord]
  exact Cardinal.beth_strictMono (Ordinal.natCast_lt_omega0 n)

abbrev Rows (n : ℕ) := {p : Cond allowed // ∀ c a, p.val c = some a → c.1 ≤ n}

theorem rowBound (n : ℕ) : mk (Rows n) < K := by
  let f : Rows n → Set (Slot × Values n) := fun p => {z | p.val.val z.1 = some z.2.val}
  have val (p : Rows n) (c : Slot) (a : Index) (h : p.val.val c = some a) :
      allowed n a := by
    have ha := p.val.valid c a h
    exact lt_of_lt_of_le ha (Cardinal.ord_strictMono.monotone
      (Cardinal.beth_strictMono.monotone (Nat.cast_le.mpr (p.property c a h))))
  have incl (p q : Rows n) (e : f p = f q) (c : Slot) (a : Index)
      (h : p.val.val c = some a) : q.val.val c = some a := by
    have t : (c,⟨a,val p c a h⟩) ∈ f p := h
    rw [e] at t
    exact t
  have inj : Function.Injective f := by
    intro p q e
    have h : p.val.val = q.val.val := by
      funext c
      cases t : p.val.val c with
      | some a => exact (incl p q e c a t).symm
      | none =>
        cases u : q.val.val c with
        | none => rfl
        | some a => exact t.symm.trans (incl q p e.symm c a u)
    apply Subtype.ext
    generalize p.val = u at h ⊢
    generalize q.val = v at h ⊢
    cases u; cases v
    simp only at h
    congr
  exact lt_of_le_of_lt (mk_le_of_injective inj)
    (smallPower (smallProd (lt_of_le_of_lt mk_le_aleph0 kLarge) (smallValues n)))

/-- A name made of triples (condition, argument, digit) codes a real. -/
theorem niceNameBound (n : ℕ) : mk (Set (Rows n × ℕ × ℕ)) < K :=
  smallPower (smallProd (rowBound n) (lt_of_le_of_lt mk_le_aleph0 kLarge))

/-- A relation of decisions for a fixed function name cannot witness
a surjection from a smaller ordinal onto the ground index. -/
theorem noCollapse {J : Type} (h : mk J < K) (n : ℕ)
    (D : Rows n → J → Index → Prop)
    (unique : ∀ p j x y, D p j x → D p j y → x = y) :
    ¬ ∀ x, ∃ p j, D p j x := by
  intro onto
  choose p j d using onto
  let f := fun x => (p x,j x)
  have inj : Function.Injective f := by
    intro x y e
    have a : p x = p y := congrArg Prod.fst e
    have b : j x = j y := congrArg Prod.snd e
    apply unique (p x) (j x) _ _ (d x)
    rw [a,b]
    exact d y
  have t := lt_of_le_of_lt (mk_le_of_injective inj) (smallProd (rowBound n) h)
  rw [indexSize] at t
  exact lt_irrefl _ t

/-- Every prescribed digit-value occurs densely somewhere in a given copy. -/
theorem genericSurjection (p : Cond allowed) (i : ℕ) (j : ℤ) (v : Values i) :
    ∃ q, q ≤ p ∧ ∃ n, q.val (i,j,n) = some v.val := by
  obtain ⟨n,hn⟩ := (p.fin.image (fun c => c.2.2)).exists_notMem
  let c : Slot := (i,j,n)
  have blank : p.val c = none := by
    by_contra h
    exact hn ⟨c,h,rfl⟩
  let q : Cond allowed := {
    val := fun d => if d = c then some v.val else none
    valid := by
      intro d a e
      split at e
      · subst d
        rw [← Option.some.inj e]
        exact v.property
      · cases e
    fin := by
      apply (Set.finite_singleton c).subset
      intro d h
      by_contra ne
      exact h (if_neg ne)
  }
  refine ⟨merge p q,left _ _,n,?_⟩
  change (p.val c).or (q.val c) = some v.val
  rw [blank]
  simp [q]

end MO424726.Product

/-!
Countable tests for a class-sized forcing universe. A world records a
countable hull and a descending sequence of conditions in the hull.
We can ask for countably many closure and dense requirements at every
finite tuple in the hull. Such requirements are simultaneously realizable
below any condition. All uses of choice here are in the metatheory.
-/
namespace MO424726.Generic
open Set
universe u
variable {X : Type u} {P : Type} [Preorder P]

def tuples (s : Set X) : Set (List X) := {l | ∀ x ∈ l, x ∈ s}
theorem tuples_count {s : Set X} (hs : s.Countable) : (tuples s).Countable := by
  have := hs.to_subtype
  apply (Set.countable_range (fun l : List s => l.map Subtype.val)).mono
  intro l h
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨w,e⟩ := ih (fun a ha => h a (.tail _ ha))
    exact ⟨⟨x,h x (.head _)⟩::w,congrArg (List.cons x) e⟩

theorem closureHull (b : X) (f : List X → Set X) (hf : ∀ l, (f l).Countable) :
    ∃ s : Set X, s.Countable ∧ b ∈ s ∧ ∀ l ∈ tuples s, f l ⊆ s := by
  let S : ℕ → Set X := Nat.rec {b} (fun _ s => s ∪ ⋃ l ∈ tuples s, f l)
  have inc : Monotone S := monotone_nat_of_le_succ fun _ _ h => .inl h
  have cnt (n) : (S n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact ih.union ((tuples_count ih).biUnion fun l _ => hf l)
  refine ⟨⋃ n, S n,countable_iUnion cnt,mem_iUnion_of_mem 0 (show b ∈ S 0 from rfl),?_⟩
  intro l hl
  have bound : ∃ n, l ∈ tuples (S n) := by
    induction l with
    | nil => exact ⟨0,fun _ h => by cases h⟩
    | cons a l ih =>
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hl a (.head _))
      obtain ⟨j,hj⟩ := ih (fun x hx => hl x (.tail _ hx))
      refine ⟨max i j,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact inc (le_max_left _ _) hi
      · exact inc (le_max_right _ _) (hj x h)
  obtain ⟨n,hn⟩ := bound
  intro x hx
  apply mem_iUnion_of_mem (n+1)
  exact Or.inr (mem_iUnion₂.mpr ⟨_,hn,hx⟩)

abbrev Key (X : Type u) (P : Type) := X ⊕ P

structure World (X : Type u) (P : Type) [Preorder P] where
  hull : Set (Key X P)
  small : hull.Countable
  seq : ℕ → P
  desc : Antitone seq
  inside : ∀ n, Sum.inr (seq n) ∈ hull

def Hit (w : World X P) (p : P) := ∃ n, w.seq n ≤ p
def InDom (w : World X P) (x : X) := Sum.inl x ∈ w.hull

structure Task (X : Type u) (P : Type) [Preorder P] where
  add : Set (Key X P)
  small : add.Countable
  step : P → P
  down : ∀ p, step p ≤ p

def Done (w : World X P) (t : Task X P) :=
  t.add ⊆ w.hull ∧ ∃ p, Hit w (t.step p)

abbrev Schedule (X : Type u) (P : Type) [Preorder P] :=
  List (Key X P) → Set (Task X P)
def Often (F : World X P → Prop) :=
  ∃ s : Schedule X P, (∀ l, (s l).Countable) ∧
    ∀ w, (∀ l ∈ tuples w.hull, ∀ t ∈ s l, Done w t) → F w

def idle (X : Type u) (P : Type) [Preorder P] : Task X P :=
  ⟨∅,countable_empty,id,fun _ => le_rfl⟩

theorem realize {F : World X P → Prop} (h : Often F) (p : P) :
    ∃ w, Hit w p ∧ F w := by
  obtain ⟨s,hc,prove⟩ := h
  let extra := fun (l : List (Key X P)) (t : Task X P) =>
    t.add ∪ (match l with
      | Sum.inr q :: _ => {Sum.inr (t.step q)}
      | _ => ∅)
  let acts := fun (l : List (Key X P)) => s l ∪ s l.tail
  have c (l) : (acts l).Countable := (hc l).union (hc _)
  have ce (l t) : (extra l t).Countable := by
    apply t.small.union
    split
    · exact countable_singleton _
    · exact countable_empty
  obtain ⟨D,cd,hp,cl⟩ := closureHull (Sum.inr p : Key X P)
    (fun l => ⋃ t ∈ acts l, extra l t) (fun l => (c l).biUnion fun t _ => ce l t)
  let jobs := insert (idle X P) (⋃ l ∈ tuples D, s l)
  have cj : jobs.Countable := countable_insert.mpr ((tuples_count cd).biUnion fun l _ => hc l)
  obtain ⟨run,eq⟩ := cj.exists_eq_range ⟨_,Or.inl rfl⟩
  let seq : ℕ → P := Nat.rec p (fun n q => (run n).step q)
  have inc : Antitone seq := antitone_nat_of_succ_le fun n => (run n).down _
  have mem (n) : Sum.inr (seq n) ∈ D := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      have j : run n ∈ jobs := eq.symm ▸ (show run n ∈ Set.range run from ⟨n,rfl⟩)
      rcases j with e|h
      · change run n = idle X P at e
        change Sum.inr ((run n).step (seq n)) ∈ D
        rw [e]; exact ih
      obtain ⟨l,hl,t⟩ := mem_iUnion₂.mp h
      have hl' : Sum.inr (seq n) :: l ∈ tuples D := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|u
        · exact ih
        · exact hl x u
      exact cl _ hl' (mem_iUnion₂.mpr ⟨run n,Or.inr t,Or.inr rfl⟩)
  refine ⟨⟨D,cd,seq,inc,mem⟩,⟨0,le_rfl⟩,prove _ ?_⟩
  intro l hl t ht
  have hj : t ∈ jobs := Or.inr (mem_iUnion₂.mpr ⟨l,hl,ht⟩)
  rw [eq] at hj
  obtain ⟨n,rfl⟩ := hj
  exact ⟨fun _ e => cl l hl (mem_iUnion₂.mpr ⟨_,Or.inl ht,Or.inl e⟩),seq n,n+1,le_rfl⟩

variable {F G : World X P → Prop}
theorem always (h : ∀ w, F w) : Often F :=
  ⟨fun _ => ∅,fun _ => countable_empty,fun w _ => h w⟩

theorem Often.mono (h : Often F) (k : ∀ w, F w → G w) : Often G := by
  obtain ⟨s,c,t⟩ := h
  exact ⟨s,c,fun w u => k w (t w u)⟩

theorem Often.and (h : Often F) (k : Often G) : Often (fun w => F w ∧ G w) := by
  obtain ⟨s,c,t⟩ := h
  obtain ⟨u,d,r⟩ := k
  exact ⟨fun l => s l ∪ u l,fun l => (c l).union (d l),
    fun w a => ⟨t w (fun l e i j => a l e i (Or.inl j)),
      r w (fun l e i j => a l e i (Or.inr j))⟩⟩

theorem Often.all {ι : Type*} [Countable ι] {f : ι → World X P → Prop}
    (h : ∀ i, Often (f i)) : Often (fun w => ∀ i, f i w) := by
  choose s c t using h
  refine ⟨fun l => ⋃ i, s i l,fun l => countable_iUnion fun i => c i l,?_⟩
  exact fun w a i => t i w fun l e j k => a l e j (mem_iUnion_of_mem i k)

theorem Often.diag {f : Key X P → World X P → Prop}
    (h : ∀ i, Often (f i)) : Often (fun w => ∀ i ∈ w.hull, f i w) := by
  choose s c t using h
  let u : Schedule X P := fun l => match l with
    | [] => ∅
    | i::m => s i m
  refine ⟨u,?_,?_⟩
  · rintro (_|⟨i,l⟩)
    · exact countable_empty
    · exact c i l
  intro w a i hi
  apply t i w
  intro l e j k
  apply a (i::l) _ j k
  intro z hz
  rcases List.mem_cons.mp hz with rfl|v
  · exact hi
  · exact e z v

theorem Often.names {f : X → World X P → Prop}
    (h : ∀ x, Often (f x)) : Often (fun w => ∀ x, InDom w x → f x w) := by
  let u : Key X P → World X P → Prop := Sum.elim f (fun _ _ => True)
  have t : ∀ i, Often (u i) := by
    rintro (x|p)
    · exact h x
    · exact always fun _ => trivial
  exact (Often.diag t).mono fun _ a x e => a (.inl x) e

theorem Often.conditions {f : P → World X P → Prop}
    (h : ∀ x, Often (f x)) : Often (fun w => ∀ n, f (w.seq n) w) := by
  let u : Key X P → World X P → Prop := Sum.elim (fun _ _ => True) f
  have t : ∀ i, Often (u i) := by
    rintro (x|p)
    · exact always fun _ => trivial
    · exact h p
  exact (Often.diag t).mono fun w a n => a _ (w.inside n)

theorem task (t : Task X P) : Often (fun w => Done w t) :=
  ⟨fun _ => {t}, fun _ => countable_singleton _,fun _ a => a [] (fun _ h => by cases h) t rfl⟩

theorem contains (x : X) : Often (fun w : World X P => InDom w x) :=
  (task ({idle X P with add := {Sum.inl x},small := countable_singleton _})).mono
    fun _ h => h.1 rfl

theorem dense (D : P → Prop) (h : ∀ p, ∃ q, q ≤ p ∧ D q) :
    Often (fun w : World X P => ∃ p, Hit w p ∧ D p) := by
  choose f l d using h
  exact (task (⟨∅,countable_empty,f,l⟩ : Task X P)).mono fun _ t => by
    obtain ⟨p,e⟩ := t.2
    exact ⟨f p,e,d p⟩

theorem Hit.up {w : World X P} {p q : P} (h : Hit w p) (l : p ≤ q) : Hit w q := by
  obtain ⟨n,e⟩ := h
  exact ⟨n,e.trans l⟩

theorem Hit.common {w : World X P} {p q : P} (h : Hit w p) (g : Hit w q) :
    ∃ n, w.seq n ≤ p ∧ w.seq n ≤ q := by
  obtain ⟨n,e⟩ := h
  obtain ⟨m,t⟩ := g
  exact ⟨max n m,(w.desc (le_max_left _ _)).trans e,(w.desc (le_max_right _ _)).trans t⟩

def Force (p : P) (F : World X P → Prop) := Often fun w => Hit w p → F w
def OpenTruth (F : World X P → Prop) := Often fun w => F w → ∃ p, Hit w p ∧ Force p F

theorem Force.down {p q : P} (h : Force p F) (l : q ≤ p) : Force q F :=
  h.mono fun _ a b => a (b.up l)

theorem truth : Often (fun w => (∃ p, Hit w p ∧ Force p F) → F w) := by
  have f (p : P) : Often (fun w => Hit w p → Force p F → F w) := by
    by_cases h : Force p F
    · exact h.mono fun _ k e _ => k e
    · exact always fun _ _ t => (h t).elim
  apply (Often.conditions f).mono
  rintro w a ⟨p,⟨n,e⟩,t⟩
  exact a n ⟨n,le_rfl⟩ (t.down e)

theorem decide (F : World X P → Prop) : Often (fun w : World X P => ∃ p, Hit w p ∧
    (Force p F ∨ ∀ q, q ≤ p → ¬Force q F)) := by
  apply dense (fun p => Force p F ∨ ∀ q, q ≤ p → ¬Force q F)
  intro p
  by_cases h : ∃ q, q ≤ p ∧ Force q F
  · obtain ⟨q,e,f⟩ := h
    exact ⟨q,e,.inl f⟩
  exact ⟨p,le_rfl,.inr (fun q e f => h ⟨q,e,f⟩)⟩

theorem OpenTruth.neg (h : OpenTruth F) : OpenTruth (fun w => ¬ F w) := by
  apply ((decide F).and (truth (F := F))).mono
  rintro w ⟨⟨p,hp,d⟩,t⟩ n
  rcases d with e|e
  · exact (n (t ⟨p,hp,e⟩)).elim
  refine ⟨p,hp,?_⟩
  apply h.mono
  intro v a b c
  obtain ⟨q,k,u⟩ := a c
  obtain ⟨i,l,r⟩ := b.common k
  exact e _ l (u.down r)

theorem OpenTruth.conj (a : OpenTruth F) (b : OpenTruth G) : OpenTruth (fun w => F w ∧ G w) := by
  apply (a.and b).mono
  rintro w ⟨k,l⟩ ⟨u,v⟩
  obtain ⟨p,t,r⟩ := k u
  obtain ⟨q,s,h⟩ := l v
  obtain ⟨i,m,n⟩ := t.common s
  exact ⟨_,⟨i,le_rfl⟩,(r.and h).mono fun _ e d => ⟨e.1 (d.up m),e.2 (d.up n)⟩⟩

theorem OpenTruth.existsName {f : X → World X P → Prop} (h : ∀ x, OpenTruth (f x)) :
    OpenTruth (fun w => ∃ x, InDom w x ∧ f x w) := by
  apply (Often.names h).mono
  rintro w a ⟨x,d,u⟩
  obtain ⟨p,t,r⟩ := a x d u
  exact ⟨p,t,(r.and (contains x)).mono fun _ e k => ⟨x,e.2,e.1 k⟩⟩

theorem OpenTruth.transfer (h : OpenTruth F) (e : Often (fun w => F w ↔ G w)) :
    OpenTruth G := by
  apply (h.and e).mono
  rintro w ⟨a,b⟩ k
  obtain ⟨p,t,r⟩ := a (b.mpr k)
  exact ⟨p,t,(r.and e).mono fun _ m n => m.2.mp (m.1 n)⟩

theorem OpenTruth.allNames {f : X → World X P → Prop} (h : ∀ x, OpenTruth (f x)) :
    OpenTruth (fun w => ∀ x, InDom w x → f x w) := by
  apply (OpenTruth.existsName (fun x => (h x).neg)).neg.transfer
  exact always fun _ => by simp

theorem extract {p : P} {f : X → World X P → Prop} (h : ∀ x, OpenTruth (f x))
    (e : Force p (fun w => ∃ x, InDom w x ∧ f x w)) :
    ∃ q, q ≤ p ∧ ∃ x, Force q (f x) := by
  obtain ⟨w,t,a,b⟩ := realize (e.and (Often.names h)) p
  obtain ⟨x,d,k⟩ := a t
  obtain ⟨r,u,z⟩ := b x d k
  obtain ⟨i,l,m⟩ := t.common u
  exact ⟨_,l,x,z.down m⟩
end MO424726.Generic

namespace MO424726.Generic
open Set
universe u
variable {X : Type u} {P : Type} [Preorder P]
variable {F G : World X P → Prop}

theorem OpenTruth.impl (h : OpenTruth F) (k : OpenTruth G) :
    OpenTruth (fun w => F w → G w) :=
  (h.conj k.neg).neg.transfer (always fun _ => by simp)

theorem openConst (b : Prop) : OpenTruth (fun _ : World X P => b) :=
  always fun _ h => ⟨_,⟨0,le_rfl⟩,always fun _ _ => h⟩

-- A name space with conditional edges. The relation below bounds
-- immediate subnames, independently of which edges are activated.
structure Frame (X : Type u) (P : Type) [Preorder P] where
  below : X → X → Prop
  wf : WellFounded below
  edge : X → X → P → Prop
  lower : ∀ {a x p}, edge a x p → below x a
  persistent : ∀ {a x p q}, q ≤ p → edge a x p → edge a x q

namespace Frame
variable (L : Frame X P)
def active (w : World X P) (a x : X) := ∃ p, Hit w p ∧ L.edge a x p
theorem openActive (a x : X) : OpenTruth (fun w => L.active w a x) := by
  apply always
  rintro w ⟨p,h,e⟩
  exact ⟨p,h,always fun _ hp => ⟨p,hp,e⟩⟩

theorem lowerOf {w : World X P} {a x} (h : L.active w a x) : L.below x a := by
  obtain ⟨_,_,e⟩ := h
  exact L.lower e

def kids (w : World X P) (a : X) := {x | InDom w x ∧ L.active w a x}
theorem smallKids (w : World X P) (a : X) : Countable (L.kids w a) := by
  apply Set.countable_coe_iff.mpr
  apply Set.Countable.mono _ (w.small.preimage (f := Sum.inl) Sum.inl_injective)
  exact fun _ h => h.1

noncomputable def step (w : World X P) (a : X)
    (f : ∀ x, L.below x a → ZFSet.{0}) : ZFSet.{0} :=
  have := L.smallKids w a
  ZFSet.range fun x : L.kids w a => f x.val (L.lowerOf x.property.2)

noncomputable def val (w : World X P) : X → ZFSet.{0} := L.wf.fix (L.step w)
theorem mem {w : World X P} {a : X} {z : ZFSet.{0}} :
    z ∈ L.val w a ↔ ∃ x, InDom w x ∧ L.active w a x ∧ L.val w x = z := by
  have eq : L.val w a = L.step w a (fun x _ => L.val w x) :=
    WellFounded.fix_eq L.wf (L.step w) a
  rw [eq]
  unfold step
  have := L.smallKids w a
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property.1,x.property.2,e⟩,
    fun ⟨x,h,g,e⟩ => ⟨⟨x,h,g⟩,e⟩⟩

def domain (w : World X P) : Set ZFSet.{0} := L.val w '' {x | InDom w x}
theorem transitive {w : World X P} {a b} (_ha : a ∈ L.domain w) (hb : b ∈ a) :
    b ∈ L.domain w := by
  obtain ⟨x,_,rfl⟩ := _ha
  obtain ⟨y,d,_,rfl⟩ := L.mem.mp hb
  exact ⟨y,d,rfl⟩
theorem smallDom (w : World X P) : (L.domain w).Countable :=
  (w.small.preimage (f := Sum.inl) Sum.inl_injective).image _

def covers (w : World X P) (a b : X) :=
  ∀ x, InDom w x → L.active w a x →
    ∃ y, InDom w y ∧ L.active w b y ∧ L.val w x = L.val w y

theorem matchIff (w : World X P) (a b : X) :
    L.covers w a b ↔ ∀ z ∈ L.val w a, z ∈ L.val w b := by
  constructor
  · intro h z hz
    obtain ⟨x,d,u,rfl⟩ := L.mem.mp hz
    obtain ⟨y,e,v,t⟩ := h _ d u
    exact L.mem.mpr ⟨y,e,v,t.symm⟩
  · intro h x d u
    obtain ⟨y,e,v,t⟩ := L.mem.mp (h _ (L.mem.mpr ⟨x,d,u,rfl⟩))
    exact ⟨y,e,v,t.symm⟩

theorem openMatch (a b : X) (ih : ∀ x, L.below x a → ∀ y, L.below y b →
    OpenTruth (fun w => L.val w x = L.val w y)) :
    OpenTruth (fun w => L.covers w a b) := by
  apply OpenTruth.allNames
  intro x
  by_cases h : L.below x a
  · apply (L.openActive a x).impl
    apply OpenTruth.existsName
    intro y
    by_cases k : L.below y b
    · exact (L.openActive b y).conj (ih x h y k)
    · exact (openConst False).transfer (always fun _ =>
        ⟨False.elim,fun t => k (L.lowerOf t.1)⟩)
  · exact (openConst True).transfer (always fun _ =>
      ⟨fun _ u => (h (L.lowerOf u)).elim,fun _ => trivial⟩)

theorem openEq (a b : X) : OpenTruth (fun w => L.val w a = L.val w b) := by
  induction a using L.wf.induction generalizing b with
  | h a ih =>
    have u := L.openMatch a b (fun x k y _ => ih x k y)
    have v := L.openMatch b a (fun x _ y k => (ih y k x).transfer (always fun _ => eq_comm))
    apply (u.conj v).transfer
    apply always
    intro w
    rw [L.matchIff,L.matchIff]
    exact ⟨fun t => ZFSet.ext fun z => ⟨t.1 z,t.2 z⟩,
      fun e => ⟨fun _ h => e ▸ h,fun _ h => e.symm ▸ h⟩⟩

theorem openMem (a b : X) : OpenTruth (fun w => L.val w a ∈ L.val w b) :=
  (OpenTruth.existsName (fun z => (L.openActive b z).conj (L.openEq z a))).transfer
    (always fun _ => L.mem.symm)
end Frame
end MO424726.Generic

namespace MO424726.Generic
open Set
universe u
variable {X : Type u} {P : Type} [Preorder P]
structure Change (X : Type u) (P : Type) [Preorder P] where
  names : X ≃ X
  cond : P ≃o P
namespace Change
variable (e : Change X P)
def key : Key X P ≃ Key X P := e.names.sumCongr e.cond.toEquiv
def shift (w : World X P) : World X P where
  hull := e.key '' w.hull
  small := w.small.image _
  seq n := e.cond (w.seq n)
  desc _ _ h := e.cond.monotone (w.desc h)
  inside n := ⟨_,w.inside n,rfl⟩
theorem dom (w : World X P) (x : X) : InDom (e.shift w) (e.names x) ↔ InDom w x :=
  show e.key (.inl x) ∈ e.key '' w.hull ↔ _ from e.key.injective.mem_set_image
theorem hit (w : World X P) (p : P) : Hit (e.shift w) (e.cond p) ↔ Hit w p :=
  exists_congr fun _ => e.cond.le_iff_le
def pull (t : Task X P) : Task X P where
  add := e.key.symm '' t.add
  small := t.small.image _
  step p := e.cond.symm (t.step (e.cond p))
  down p := by simpa using e.cond.symm.monotone (t.down (e.cond p))
theorem done {w : World X P} {t : Task X P} (h : Done w (e.pull t)) :
    Done (e.shift w) t := by
  obtain ⟨s,p,k⟩ := h
  refine ⟨fun x hx => ⟨_,s ⟨_,hx,rfl⟩,e.key.apply_symm_apply _⟩,e.cond p,?_⟩
  have a := (e.hit w _).mpr k
  simpa [pull] using a

theorem shiftOften {F : World X P → Prop} (h : Often F) : Often (fun w => F (e.shift w)) := by
  obtain ⟨s,c,t⟩ := h
  refine ⟨fun l => e.pull '' s (l.map e.key),fun l => (c _).image _,?_⟩
  intro w a
  apply t
  intro l hl j hj
  have u : l.map e.key.symm ∈ tuples w.hull := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz,eq⟩ := hl y hy
    rw [← eq,e.key.symm_apply_apply]
    exact hz
  apply e.done
  apply a _ u
  exact ⟨j,by simpa using hj,rfl⟩

def Preserves (L : Frame X P) := ∀ a x p,
  L.edge (e.names a) (e.names x) (e.cond p) ↔ L.edge a x p
variable {L : Frame X P}
theorem active (he : e.Preserves L) (w : World X P) (a x : X) :
    L.active (e.shift w) (e.names a) (e.names x) ↔ L.active w a x := by
  constructor
  · rintro ⟨p,h,k⟩
    obtain ⟨q,rfl⟩ := e.cond.surjective p
    exact ⟨_,(e.hit w q).mp h,(he _ _ _).mp k⟩
  · rintro ⟨q,h,k⟩
    exact ⟨_,(e.hit w q).mpr h,(he _ _ _).mpr k⟩

theorem val (he : e.Preserves L) (w : World X P) (a : X) :
    L.val (e.shift w) (e.names a) = L.val w a := by
  induction a using L.wf.induction with
  | h a ih =>
    apply ZFSet.ext
    intro z
    rw [L.mem,L.mem]
    constructor
    · rintro ⟨y,d,t,k⟩
      obtain ⟨x,rfl⟩ := e.names.surjective y
      have h := (e.active he w _ _).mp t
      exact ⟨x,(e.dom w x).mp d,h,(ih x (L.lowerOf h)).symm.trans k⟩
    · rintro ⟨x,d,t,k⟩
      exact ⟨e.names x,(e.dom w x).mpr d,(e.active he w _ _).mpr t,
        (ih x (L.lowerOf t)).trans k⟩

theorem domain (he : e.Preserves L) (w : World X P) :
    L.domain (e.shift w) = L.domain w := by
  ext1 z
  constructor
  · rintro ⟨y,d,rfl⟩
    obtain ⟨x,rfl⟩ := e.names.surjective y
    exact ⟨x,(e.dom w x).mp d,(e.val he w _).symm⟩
  · rintro ⟨x,d,rfl⟩
    exact ⟨_,(e.dom w x).mpr d,e.val he w _⟩

theorem pullForce {p : P} {F : World X P → Prop} (h : Force (e.cond p) F) :
    Force p (fun w => F (e.shift w)) :=
  (e.shiftOften h).mono fun w a k => a ((e.hit w _).mpr k)
end Change
end MO424726.Generic

/-!
Concrete symmetric names for the collapse. A node stores one small list
of generating edges and a finite set of copies supporting the node.
Each generator denotes its entire orbit over the fixed initial rows.
-/
namespace MO424726.Model
open Generic Product Set
abbrev G := ℕ → Equiv.Perm ℤ
abbrev P := Cond allowed
def slot (g : G) (c : Slot) : Slot := (c.1,g c.1 c.2.1,c.2.2)

theorem slotMul (g h : G) (c : Slot) : slot (g*h) c = slot g (slot h c) := rfl
theorem slotOne (c : Slot) : slot 1 c = c := rfl

def turn (g : G) (p : P) : P where
  val c := p.val (slot g⁻¹ c)
  valid c v h := p.valid (slot g⁻¹ c) v h
  fin := by
    have l : Function.LeftInverse (slot g) (slot g⁻¹) := by
      intro c
      rw [← slotMul,mul_inv_cancel,slotOne]
    exact Set.Finite.preimage l.injective.injOn p.fin

theorem condExt {p q : P} (h : p.val = q.val) : p = q := by
  cases p; cases q
  simp only at h
  congr

@[simp] theorem turnOne (p : P) : turn 1 p = p := by
  apply condExt
  funext c
  change p.val (slot (1 : G)⁻¹ c) = _
  rw [inv_one,slotOne]
theorem turnMul (g h : G) (p : P) : turn (g*h) p = turn g (turn h p) := by
  apply condExt
  funext c
  change p.val (slot (g*h)⁻¹ c) = p.val (slot h⁻¹ (slot g⁻¹ c))
  rw [mul_inv_rev,slotMul]

theorem turnLe (g : G) {p q : P} (h : p ≤ q) : turn g p ≤ turn g q :=
  fun c v a => h (slot g⁻¹ c) v a

def turnOrd (g : G) : P ≃o P where
  toFun := turn g
  invFun := turn g⁻¹
  left_inv p := by rw [← turnMul,inv_mul_cancel,turnOne]
  right_inv p := by rw [← turnMul,mul_inv_cancel,turnOne]
  map_rel_iff' := by
    intro p q
    refine ⟨fun h => ?_,turnLe g⟩
    have t := turnLe g⁻¹ (p := turn g p) (q := turn g q) h
    rwa [← turnMul,← turnMul,inv_mul_cancel,turnOne,turnOne] at t

abbrev Support := Finset (ℕ × ℤ)
inductive Raw : Type 1 where
  | node (m : Support) (I : Type) (p : I → P) (perm : I → G) (kids : I → Raw)
abbrev N := G × Raw
abbrev W := World N P
def change (g : G) : Change N P where
  names := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl Raw)
  cond := turnOrd g
def tr (g : G) (a : N) : N := (g*a.1,a.2)
@[simp] theorem trOne (x : N) : tr 1 x = x := by simp [tr]
theorem trMul (g h : G) (x : N) : tr (g*h) x = tr g (tr h x) := by simp [tr,mul_assoc]
def bound : Raw → Support | .node m _ _ _ _ => m
def agrees (m : Support) (g h : G) := ∀ i ∈ m, g i.1 i.2 = h i.1 i.2

def edges (a : N) (x : N) (p : P) : Prop :=
  match a with
  | (g,.node m I q f b) => ∃ i : I, ∃ h : G, agrees m h g ∧
      x = (h*f i,b i) ∧ p ≤ turn h (q i)

def L : Frame N P where
  below x a := ∃ p, edges a x p
  wf := by
    constructor
    rintro ⟨g,t⟩
    induction t generalizing g with
    | node m I q f b ih =>
      constructor
      rintro x ⟨p,i,h,_,rfl,_⟩
      exact ih i _
  edge := edges
  lower := fun e => ⟨_,e⟩
  persistent := by
    rintro ⟨g,⟨m,I,q,f,b⟩⟩ x p r le ⟨i,h,t,e,u⟩
    exact ⟨i,h,t,e,le.trans u⟩

theorem preserve (g : G) : (change g).Preserves L := by
  rintro ⟨a,⟨m,I,q,f,b⟩⟩ x p
  change edges (g*a,Raw.node m I q f b) (tr g x) (turn g p) ↔
    edges (a,Raw.node m I q f b) x p
  constructor
  · rintro ⟨i,h,t,e,u⟩
    refine ⟨i,g⁻¹*h,?_,?_,?_⟩
    · intro j hj
      change (g j.1)⁻¹ (h j.1 j.2) = a j.1 j.2
      rw [t j hj,Pi.mul_apply,Equiv.Perm.mul_apply]
      exact (g j.1).symm_apply_apply _
    · have eq := congrArg (tr g⁻¹) e
      rw [← trMul,inv_mul_cancel,trOne] at eq
      simpa [tr,mul_assoc] using eq
    · have k := turnLe g⁻¹ u
      rwa [← turnMul,inv_mul_cancel,turnOne,← turnMul] at k
  · rintro ⟨i,h,t,rfl,u⟩
    refine ⟨i,g*h,fun j hj => by simp only [Pi.mul_apply,Equiv.Perm.mul_apply,t j hj],?_,?_⟩
    · simp [tr,mul_assoc]
    · rw [turnMul];exact turnLe g u

def supp (x : N) : Support := (bound x.2).image (fun j => (j.1,x.1 j.1 j.2))
noncomputable abbrev V := L.val
theorem supported (w : W) (x : N) (g : G) (fg : agrees (supp x) g 1) :
    V w (tr g x) = V w x := by
  obtain ⟨a,⟨m,I,q,f,b⟩⟩ := x
  have eq : agrees m (g*a) a := by
    intro j hj
    have t := fg (j.1,a j.1 j.2) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    exact t
  have iff (h : G) : agrees m h (g*a) ↔ agrees m h a :=
    ⟨fun t i l => (t i l).trans (eq i l), fun t i l => (t i l).trans (eq i l).symm⟩
  have e (y : N) : L.active w (tr g (a,Raw.node m I q f b)) y ↔
      L.active w (a,Raw.node m I q f b) y := by
    unfold Frame.active
    apply exists_congr
    intro p
    apply and_congr_right
    intro _
    change edges (g*a,Raw.node m I q f b) y p ↔ edges (a,Raw.node m I q f b) y p
    simp only [edges,iff]
  apply ZFSet.ext
  intro z
  rw [L.mem,L.mem]
  simp only [e]

theorem related (g : G) (w : W) (a : N) :
    V ((change g⁻¹).shift w) a = V w (tr g a) := by
  have t := (change g⁻¹).val (preserve _) w (tr g a)
  change V _ (tr g⁻¹ (tr g a)) = _ at t
  rwa [← trMul,inv_mul_cancel,trOne] at t

abbrev Value := ZFSet.{0}
abbrev Test := W → Value → Prop
def invariant (m : Support) (F : Test) : Prop :=
  ∀ g, agrees m g 1 → ∀ w z, F ((change g⁻¹).shift w) z ↔ F w z
def predictable (F : Test) := ∀ x, OpenTruth (fun w => F w (V w x))
def admits (s : Set N) (F : Test) :=
  Often fun w => ∀ z ∈ L.domain w, F w z → ∃ x ∈ s, InDom w x ∧ V w x = z

theorem translate {m} {F : Test} (f : invariant m F) {p : P} {x : N}
    (t : Force p (fun w => F w (V w x))) {g} (e : agrees m g 1) :
    Force (turn g p) (fun w => F w (V w (tr g x))) := by
  have t' : Force ((change g⁻¹).cond (turn g p)) (fun w => F w (V w x)) := by
    change Force (turn g⁻¹ (turn g p)) _
    rwa [← turnMul,inv_mul_cancel,turnOne]
  apply ((change g⁻¹).pullForce t').mono
  intro w a h
  apply (f g e _ _).mp
  rw [← related]
  exact a h

noncomputable def packCore (m : Support) (s : Set N) [Small.{0} s] (d : s → P → Prop) : N :=
  let T := {i : s × P // d i.1 i.2}
  let u := (equivShrink.{0} T).symm
  (1, Raw.node m (Shrink.{0} T) (fun i => (u i).val.2) (fun i => (u i).val.1.val.1)
    (fun i => (u i).val.1.val.2))

noncomputable def pack (m : Support) (s : Set N) [Small.{0} s] (d : N → P → Prop) : N :=
  packCore m s (fun i => d i.val)

theorem packEdge {m : Support} {s : Set N} [Small.{0} s] {d : N → P → Prop}
    {y : N} {r : P} :
    L.edge (pack m s d) y r ↔ ∃ x ∈ s, ∃ p, d x p ∧ ∃ g, agrees m g 1 ∧
      y = tr g x ∧ r ≤ turn g p := by
  let T := {i : s × P // d i.1.val i.2}
  let u := (equivShrink.{0} T).symm
  constructor
  · rintro ⟨i,g,e,t,l⟩
    exact ⟨_,(u i).val.1.property,_,(u i).property,g,e,t,l⟩
  · rintro ⟨x,h,p,a,g,e,t,l⟩
    obtain ⟨i,k⟩ := u.surjective ⟨(⟨x,h⟩,p),a⟩
    refine ⟨i,g,e,?_,?_⟩
    · change y = tr g (u i).val.1.val
      rw [k]; exact t
    · change r ≤ turn g (u i).val.2
      rw [k];exact l

noncomputable def collect (m : Support) (s : Set N) [Small.{0} s] (F : Test) :=
  pack m s (fun x p => Force p (fun w => F w (V w x)))

theorem collection {m} {s : Set N} [Small.{0} s] {F : Test}
    (h : invariant m F) (a : predictable F) (b : admits s F) :
    Often fun w => ∀ z, z ∈ V w (collect m s F) ↔ z ∈ L.domain w ∧ F w z := by
  have sound (y : N) := truth (F := fun w => F w (V w y))
  apply (((Often.names sound).and (Often.names a)).and b).mono
  rintro w ⟨⟨u,t⟩,v⟩ z
  rw [L.mem]
  constructor
  · rintro ⟨y,k,⟨r,l,e⟩,rfl⟩
    obtain ⟨x,_,p,j,g,f,rfl,le⟩ := packEdge.mp e
    exact ⟨⟨_,k,rfl⟩,u _ k ⟨_,l.up le,translate h j f⟩⟩
  · rintro ⟨dz,fz⟩
    obtain ⟨x,hx,k,rfl⟩ := v _ dz fz
    obtain ⟨p,l,j⟩ := t x k fz
    exact ⟨x,k,⟨p,l,packEdge.mpr ⟨x,hx,p,j,1,fun _ _ => rfl,(trOne _).symm,
      le_of_eq (turnOne _).symm⟩⟩,rfl⟩

def candidates (a : N) := {x | ∃ p, L.edge a x p}
instance smallCandidates (a : N) : Small.{0} (candidates a) := by
  obtain ⟨g,⟨m,I,q,f,t⟩⟩ := a
  let F : G × I → N := fun j => (j.1,t j.2)
  have sub : candidates (g,Raw.node m I q f t) ⊆ Set.range F := by
    rintro x ⟨_,i,h,_,rfl,_⟩
    exact ⟨(h*f i,i),rfl⟩
  exact small_of_injective (Set.inclusion_injective sub)

theorem supports {a : N} {m} (le : supp a ≤ m) {g : G} (h : agrees m g 1)
    (w : W) : V ((change g⁻¹).shift w) a = V w a :=
  (related g w a).trans (supported w a g (fun i l => h i (le l)))

def carrier (s : Set N) (w : W) (z : Value) :=
  ∃ y ∈ s, InDom w y ∧ V w y = z
theorem child {a : N} {w : W} {z : Value} (h : z ∈ V w a) : carrier (candidates a) w z := by
  obtain ⟨x,l,⟨p,_,e⟩,t⟩ := L.mem.mp h
  exact ⟨x,⟨p,e⟩,l,t⟩

theorem contained {a : N} {w : W} {z : Value} (h : z ∈ V w a) : z ∈ L.domain w := by
  obtain ⟨x,_,d,k⟩ := child h
  exact ⟨x,d,k⟩

def present (F : Test) (w : W) := ∃ y ∈ L.domain w, ∀ z, z ∈ y ↔ z ∈ L.domain w ∧ F w z
theorem build {m} {s : Set N} [Small.{0} s] {F : Test}
    (h : invariant m F) (a : predictable F) (b : admits s F) : Often (present F) :=
  ((contains (collect m s F)).and (collection h a b)).mono fun _ e =>
    ⟨_,⟨_,e.1,rfl⟩,e.2⟩

theorem intersect (a y : N) :
    Often fun w => ∀ z, z ∈ V w (collect (supp a ⊔ supp y) (candidates a)
      (fun u x => x ∈ V u a ∧ x ∈ V u y)) ↔
        z ∈ L.domain w ∧ (z ∈ V w a ∧ z ∈ V w y) := by
  apply collection
  · intro g h w z
    dsimp only
    rw [supports (le_sup_left) h,supports (le_sup_right) h]
  · exact fun x => (L.openMem x a).conj (L.openMem x y)
  · exact always fun _ _ _ h => child h.1

noncomputable def pool (s : Set N) [Small.{0} s] : Set N :=
  Set.range (fun i : Support × Set (s × P) =>
    pack i.1 s (fun x p => ∃ h : x ∈ s, (⟨x,h⟩,p) ∈ i.2))

instance smallPool (s : Set N) [Small.{0} s] : Small.{0} (pool s) := small_range _
theorem collectPool (m : Support) (s : Set N) [Small.{0} s] (F : Test) :
    collect m s F ∈ pool s := by
  let d := fun x p => Force p (fun w => F w (V w x))
  let U : Set (s × P) := {i | d i.1.val i.2}
  -- A predicate is only sampled on s. Off s, its values do not matter
  -- extensionally, but syntactically the constructor retains the subtype.
  refine ⟨(m,U),?_⟩
  unfold collect
  change pack m s (fun x p => ∃ h : x ∈ s, (⟨x,h⟩,p) ∈ U) = pack m s d
  unfold pack
  congr 1
  funext x p
  exact propext ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩

theorem allSubsets (a : N) :
    admits (pool (candidates a)) (fun w y => ∀ z ∈ y, z ∈ V w a) := by
  let node := fun y : N => collect (supp a ⊔ supp y) (candidates a)
      (fun u x => x ∈ V u a ∧ x ∈ V u y)
  apply (Often.names (fun y => (intersect a y).and (contains (node y)))).mono
  rintro w t _ ⟨y,dy,rfl⟩ sub
  obtain ⟨e,d⟩ := t y dy
  refine ⟨node y,collectPool _ _ _,d,ZFSet.ext fun z => ?_⟩
  exact (e z).trans ⟨fun h => h.2.2,fun h => ⟨contained h,sub z h,h⟩⟩

theorem inDomainAll (w : W) (Q : Value → Prop) :
    (∀ z ∈ L.domain w, Q z) ↔ ∀ x, InDom w x → Q (V w x) := by
  constructor
  · exact fun h x d => h _ ⟨x,d,rfl⟩
  · rintro h _ ⟨x,d,rfl⟩
    exact h x d

theorem power (a : N) : Often (present (fun w y => ∀ z ∈ y, z ∈ V w a)) := by
  apply build (m := supp a) _ _ (allSubsets a)
  · intro g k w z
    dsimp only
    rw [supports le_rfl k]
  · intro x
    apply (OpenTruth.allNames (fun z => (L.openMem z x).impl (L.openMem z a))).transfer
    apply always
    intro w
    rw [← inDomainAll w (fun z => z ∈ V w x → z ∈ V w a)]
    exact ⟨fun h z hz => h z (contained hz) hz,fun h z _ => h z⟩
end MO424726.Model

namespace MO424726.Model
open Generic Set
variable {m : Support}

abbrev RelationTest := W → Value → Value → Prop
def inv2 (m : Support) (R : RelationTest) :=
  ∀ g, agrees m g 1 → ∀ w x y, R ((change g⁻¹).shift w) x y ↔ R w x y
def pred2 (R : RelationTest) :=
  ∀ x y, OpenTruth fun w => R w (V w x) (V w y)

theorem existsD (w : W) (Q : Value → Prop) :
    (∃ z ∈ L.domain w, Q z) ↔ ∃ x, InDom w x ∧ Q (V w x) := by
  constructor
  · rintro ⟨_,⟨x,d,rfl⟩,k⟩
    exact ⟨x,d,k⟩
  · exact fun ⟨x,d,k⟩ => ⟨_,⟨x,d,rfl⟩,k⟩

theorem separation {F : Test} (h : invariant m F) (k : predictable F) (a : N) :
    Often (present (fun w x => x ∈ V w a ∧ F w x)) := by
  apply build (m := supp a ⊔ m) (s := candidates a)
  · intro g u w z
    dsimp only
    rw [supports (le_sup_left) u,h g (fun i l => u i ((show m ≤ _ from le_sup_right) l))]
  · exact fun x => (L.openMem x a).conj (k x)
  · exact always fun _ _ _ e => child e.1

def uniquePart (R : RelationTest) (w : W) (x y : Value) :=
  R w x y ∧ ∀ z ∈ L.domain w, R w x z → z = y

def imageTest (a : N) (R : RelationTest) (w : W) (y : Value) :=
  ∃ x ∈ L.domain w, x ∈ V w a ∧ uniquePart R w x y

theorem readableImage {R : RelationTest} (k : pred2 R) (a : N) :
    predictable (imageTest a R) := by
  intro y
  have sub (x : N) : OpenTruth (fun w => uniquePart R w (V w x) (V w y)) := by
    apply (k x y).conj
    apply (OpenTruth.allNames (fun z => (k x z).impl (L.openEq z y))).transfer
    exact always fun w => (inDomainAll w (fun z => R w (V w x) z → z = V w y)).symm
  apply (OpenTruth.existsName (fun x => (L.openMem x a).conj (sub x))).transfer
  exact always fun w => (existsD w (fun z => z ∈ V w a ∧ uniquePart R w z (V w y))).symm

theorem invImage {R : RelationTest} (h : inv2 m R) (a : N) :
    invariant (supp a ⊔ m) (imageTest a R) := by
  intro g u w z
  have e := h g (fun i l => u i ((show m ≤ _ from le_sup_right) l)) w
  simp only [imageTest,uniquePart,(change g⁻¹).domain (preserve _) w,
    supports (le_sup_left (a := supp a) (b := m)) u,e]

-- At most one chosen witness for each condition and potential input.
theorem witnessPool {R : RelationTest} (k : pred2 R) (a : N) :
    ∃ s : Set N, Small.{0} s ∧ admits s (imageTest a R) := by
  classical
  let chooseOne := fun x p => ∃ y : N, Force p (fun w => R w (V w x) (V w y))
  let f : N → P → N := fun x p => if h : chooseOne x p then h.choose else x
  let s := Set.range fun j : candidates a × P => f j.1.val j.2
  refine ⟨s,small_range _,?_⟩
  have aux (x : N) (p : P) : Often (fun w => Hit w p → chooseOne x p →
      InDom w (f x p) ∧ R w (V w x) (V w (f x p))) := by
    by_cases b : chooseOne x p
    · have j : Force p (fun w => R w (V w x) (V w (f x p))) := by
        dsimp only [f]
        rw [dif_pos b]
        exact b.choose_spec
      exact (j.and (contains (f x p))).mono fun _ e t _ => ⟨e.2,e.1 t⟩
    · exact always fun _ _ hb => (b hb).elim
  have good (x : N) := (Often.conditions (aux x)).and (Often.names (k x))
  apply (Often.names good).mono
  rintro w g _ ⟨y,dy,rfl⟩ ⟨z,_,hz,h,uniq⟩
  obtain ⟨x,hx,dx,rfl⟩ := child hz
  obtain ⟨p,⟨n,l⟩,t⟩ := (g x dx).2 y dy h
  obtain ⟨d,e⟩ := (g x dx).1 n ⟨n,le_rfl⟩ ⟨y,t.down l⟩
  exact ⟨_,⟨(⟨x,hx⟩,w.seq n),rfl⟩,d,uniq _ ⟨_,d,rfl⟩ e⟩

theorem replacement {R : RelationTest} (h : inv2 m R) (k : pred2 R) (a : N) :
    Often (present (imageTest a R)) := by
  obtain ⟨s,sm,t⟩ := witnessPool k a
  exact build (invImage h a) (readableImage k a) t


theorem union (a : N) :
    Often (present (fun w z => ∃ x ∈ L.domain w, x ∈ V w a ∧ z ∈ x)) := by
  let s := Set.range fun u : Σ x : candidates a, candidates x.val => u.2.val
  have : Small.{0} s := small_range _
  apply build (m := supp a) (s := s)
  · intro g t w z
    simp only [(change g⁻¹).domain (preserve _) w,supports le_rfl t]
  · intro y
    apply (OpenTruth.existsName (fun x => (L.openMem x a).conj (L.openMem y x))).transfer
    exact always fun w => (existsD w (fun x => x ∈ V w a ∧ V w y ∈ x)).symm
  · apply always
    rintro w z _ ⟨y,_,h,k⟩
    obtain ⟨x,hx,_,rfl⟩ := child h
    obtain ⟨b,f,d,e⟩ := child k
    exact ⟨_,⟨⟨⟨x,hx⟩,⟨b,f⟩⟩,rfl⟩,d,e⟩

theorem pair (a b : N) :
    Often (present (fun w y => y = V w a ∨ y = V w b)) := by
  let s := Set.range (fun t : Bool => if t then a else b)
  have : Small.{0} s := small_range _
  apply build (m := supp a ⊔ supp b) (s := s)
  · intro g t w z
    simp only [supports (le_sup_left) t,supports (le_sup_right) t]
  · intro x
    apply (((L.openEq x a).neg.conj (L.openEq x b).neg).neg).transfer
    exact always fun _ => by tauto
  · apply ((contains a).and (contains b)).mono
    rintro w ⟨ha,hb⟩ z _ (rfl|rfl)
    · exact ⟨a,⟨true,rfl⟩,ha,rfl⟩
    · exact ⟨b,⟨false,rfl⟩,hb,rfl⟩

-- Ground sets are represented by names with all translates present.
def topP : P where
  val _ := none
  valid _ _ h := by cases h
  fin := by simp
theorem hitTop (w : W) : Hit w topP := ⟨0,fun _ _ h => by cases h⟩

noncomputable def checkStep (a : Value) (f : ∀ x : Value, x ∈ a → N) : N :=
  (1,Raw.node ∅ (Shrink.{0} a) (fun _ => topP) (fun _ => 1)
    (fun i => (f ((equivShrink.{0} a).symm i).val ((equivShrink.{0} a).symm i).property).2))

noncomputable def check : Value → N := ZFSet.mem_wf.fix checkStep
theorem checkEq (a : Value) : check a = checkStep a (fun x _ => check x) :=
  WellFounded.fix_eq ZFSet.mem_wf checkStep a

theorem turnTop (g : G) : turn g topP = topP := condExt rfl
theorem checkFst (a : Value) : (check a).1 = 1 := by rw [checkEq];rfl

theorem checkMember {w : W} {a : Value} {z : Value} :
    z ∈ V w (check a) ↔ ∃ x ∈ a, ∃ g : G, InDom w (tr g (check x)) ∧
      V w (tr g (check x)) = z ∧ agrees ∅ g 1 := by
  rw [checkEq a,L.mem]
  let u := (equivShrink.{0} a).symm
  constructor
  · rintro ⟨y,dy,⟨_,_,i,g,k,rfl,_⟩,rfl⟩
    refine ⟨_,(u i).property,g,?_,?_,k⟩
    · unfold tr
      rw [checkFst]
      exact dy
    · unfold tr
      rw [checkFst]
  · rintro ⟨x,hx,g,d,e,k⟩
    obtain ⟨i,eq⟩ := u.surjective ⟨x,hx⟩
    refine ⟨_,d,⟨topP,hitTop _,i,g,k,?_,le_of_eq (turnTop _).symm⟩,e⟩
    change tr g (check x) = (g*1,(check (u i).val).2)
    rw [eq,tr,checkFst]

theorem checkStable (w : W) (a : Value) {g : G} (h : agrees ∅ g 1) :
    V w (tr g (check a)) = V w (check a) := by
  apply supported
  rw [checkEq]
  exact h

theorem groundMem {x a : Value} (h : x ∈ a) :
    Often fun w => V w (check x) ∈ V w (check a) := by
  apply (contains (check x)).mono
  intro w d
  exact checkMember.mpr ⟨x,h,1,by rwa [trOne],by rw [trOne],fun _ _ => rfl⟩

theorem checkEmpty (w : W) : V w (check ∅) = ∅ := by
  apply ZFSet.ext
  intro z
  rw [checkMember]
  simp

theorem checkSuc (w : W) (a : Value) (d : InDom w (check a)) :
    V w (check (insert a a)) = insert (V w (check a)) (V w (check a)) := by
  apply ZFSet.ext
  intro z
  rw [checkMember,ZFSet.mem_insert_iff,checkMember]
  constructor
  · rintro ⟨x,h,g,t,e,k⟩
    rcases ZFSet.mem_insert_iff.mp h with rfl|u
    · exact Or.inl (e.symm.trans (checkStable w _ k))
    · exact Or.inr ⟨x,u,g,t,e,k⟩
  · rintro (rfl|⟨x,h,g,t,e,k⟩)
    · exact ⟨a,ZFSet.mem_insert_iff.mpr (.inl rfl),1,by rwa [trOne],by rw [trOne],fun _ _ => rfl⟩
    · exact ⟨x,ZFSet.mem_insert_iff.mpr (.inr h),g,t,e,k⟩


def natV : ℕ → Value
  | 0 => ∅
  | n+1 => insert (natV n) (natV n)
noncomputable def omegaV : Value := ZFSet.range natV
theorem numbers : Often (fun w => ∀ n, V w (check (natV n)) = natV n) := by
  apply (Often.all (fun i => contains (check (natV i)))).mono
  intro w a n
  induction n with
  | zero => exact checkEmpty w
  | succ n ih =>
    rw [natV,checkSuc w _ (a n),ih]

theorem omegaCorrect : Often (fun w => V w (check omegaV) = omegaV) := by
  apply (numbers.and (Often.all (fun i => contains (check (natV i))))).mono
  rintro w ⟨n,d⟩
  apply ZFSet.ext
  intro z
  rw [checkMember]
  constructor
  · rintro ⟨x,h,g,_,e,k⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    exact ZFSet.mem_range.mpr ⟨i, (n i).symm.trans ((checkStable w _ k).symm.trans e)⟩
  · intro h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨_,h,1,by rw [trOne]; exact d i,by rw [trOne]; exact n i,fun _ _ => rfl⟩
theorem infinity : Often (fun w => omegaV ∈ L.domain w) :=
  (omegaCorrect.and (contains (check omegaV))).mono fun _ h => ⟨_,h.2,h.1⟩
end MO424726.Model

namespace MO424726.Model
open Generic Set Function OMA.S_mo_424726
inductive Code where
  | eqv : ℕ → ℕ → Code
  | mem : ℕ → ℕ → Code
  | neg : Code → Code
  | conj : Code → Code → Code
  | ex : ℕ → Code → Code
namespace Code
instance : Countable Code := by
  let f : List Code → Set Code := fun l => match l with
    | [] => Set.range (fun t : ℕ × ℕ => eqv t.1 t.2) ∪ Set.range (fun t : ℕ × ℕ => mem t.1 t.2)
    | [a] => insert (neg a) (Set.range (fun i => ex i a))
    | a::b::_ => {conj a b}
  have cf (l) : (f l).Countable := by
    unfold f
    split
    · exact (countable_range _).union (countable_range _)
    · exact countable_insert.mpr (countable_range _)
    · exact countable_singleton _
  obtain ⟨s,c,_,h⟩ := closureHull (eqv 0 0) f cf
  apply countable_univ_iff.mp
  apply c.mono
  intro a _
  induction a with
  | eqv i j => exact h [] (fun _ e => by cases e) (Or.inl ⟨(i,j),rfl⟩)
  | mem i j => exact h [] (fun _ e => by cases e) (Or.inr ⟨(i,j),rfl⟩)
  | neg a ih => exact h [a] (by simp [tuples,ih]) (Or.inl rfl)
  | conj a b i j => exact h [a,b] (by simp [tuples,i,j]) rfl
  | ex i a ih => exact h [a] (by simp [tuples,ih]) (Or.inr ⟨i,rfl⟩)

def eval (D : Set Value) : Code → (ℕ → Value) → Prop
  | .eqv i j,s => s i = s j
  | .mem i j,s => s i ∈ s j
  | .neg a,s => ¬ eval D a s
  | .conj a b,s => eval D a s ∧ eval D b s
  | .ex i a,s => ∃ z ∈ D, eval D a (update s i z)

def width : Code → ℕ
  | .eqv i j | .mem i j => max i j + 1
  | .neg a | .ex _ a => a.width
  | .conj a b => max a.width b.width

theorem sameUpdate {A : Type*} {s t : ℕ → A} {k : ℕ} (h : ∀ j < k, s j = t j)
    (i : ℕ) (x : A) : ∀ j < k, update s i x j = update t i x j := by
  intro j l
  by_cases e : j = i
  · subst j;simp
  · simp [e,h j l]

theorem agreesOn (a : Code) (D : Set Value) (s t : ℕ → Value)
    (h : ∀ j < a.width, s j = t j) : eval D a s ↔ eval D a t := by
  induction a generalizing s t with
  | eqv i j | mem i j =>
    simp only [width] at h
    simp only [eval,h i (Nat.lt_succ_of_le (le_max_left _ _)),h j (Nat.lt_succ_of_le (le_max_right _ _))]
  | neg a ih => exact not_congr (ih _ _ h)
  | conj a b i j =>
    exact and_congr
      (i s t (fun k l => h k (lt_of_lt_of_le l (le_max_left _ _))))
      (j s t (fun k l => h k (lt_of_lt_of_le l (le_max_right _ _))))
  | ex i a ih => exact exists_congr fun z => and_congr_right fun _ => ih _ _ (sameUpdate h i z)

theorem readable (a : Code) (s : ℕ → N) :
    OpenTruth (fun w => eval (L.domain w) a (V w ∘ s)) := by
  induction a generalizing s with
  | eqv i j => exact L.openEq _ _
  | mem i j => exact L.openMem _ _
  | neg a ih => exact (ih s).neg
  | conj a b i j => exact (i s).conj (j s)
  | ex i a ih =>
    apply (OpenTruth.existsName fun x => ih (update s i x)).transfer
    apply always
    intro w
    rw [eval,existsD]
    simp only [comp_update]

theorem captured {M : Type} (D : Set Value) (f : M → Value)
    (onto : ∀ z, z ∈ D ↔ ∃ x, f x = z) (inj : Injective f)
    {p : (ℕ → M) → Prop} (h : FormulaPred (fun x y => f x ∈ f y) p) :
    ∃ a : Code, ∀ s, p s ↔ eval D a (f ∘ s) := by
  induction h with
  | eqv i j => exact ⟨eqv i j,fun _ => inj.eq_iff.symm⟩
  | mem i j => exact ⟨mem i j,fun _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨a,t⟩ := ih
    exact ⟨neg a,fun s => not_congr (t s)⟩
  | conj _ _ ih ik =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,u⟩ := ik
    exact ⟨conj a b,fun s => and_congr (t s) (u s)⟩
  | ex i _ ih =>
    obtain ⟨a,t⟩ := ih
    refine ⟨ex i a,fun s => ?_⟩
    simp only [eval,t,comp_update]
    constructor
    · exact fun ⟨x,h⟩ => ⟨_,(onto _).mpr ⟨x,rfl⟩,h⟩
    · rintro ⟨z,d,h⟩
      obtain ⟨x,rfl⟩ := (onto _).mp d
      exact ⟨x,h⟩

def unary (a : Code) (s : ℕ → N) : Test :=
  fun w z => eval (L.domain w) a (update (V w ∘ s) 0 z)
def binary (a : Code) (s : ℕ → N) : RelationTest :=
  fun w z y => eval (L.domain w) a (update (update (V w ∘ s) 0 z) 1 y)
theorem schemas (a : Code) (s : ℕ → N) (b : N) :
    Often (fun w => 
      (present (fun w z => z ∈ V w b ∧ a.unary s w z) w ∧
       present (imageTest b (a.binary s)) w)) := by
  let m := (Finset.range a.width).sup (fun i => supp (s i))
  have eq (g) (h : agrees m g 1) (w : W) :
      ∀ j < a.width, (V ((change g⁻¹).shift w) ∘ s) j = (V w ∘ s) j :=
    fun j l => supports (Finset.le_sup (f := fun i => supp (s i)) (Finset.mem_range.mpr l)) h w
  have u : invariant m (a.unary s) := by
    intro g h w z
    unfold unary
    rw [(change g⁻¹).domain (preserve _)]
    exact agreesOn a _ _ _ (sameUpdate (eq g h w) 0 z)
  have v : inv2 m (a.binary s) := by
    intro g h w z y
    unfold binary
    rw [(change g⁻¹).domain (preserve _)]
    exact agreesOn a _ _ _ (sameUpdate (sameUpdate (eq g h w) 0 z) 1 y)
  have k : predictable (a.unary s) := by
    intro x
    simpa only [unary,comp_update] using readable a (update s 0 x)
  have t : pred2 (a.binary s) := by
    intro x y
    simpa only [binary,comp_update] using readable a (update (update s 0 x) 1 y)
  exact (separation u k b).and (replacement v t b)
end Code

theorem finiteEnv (n : ℕ) (F : (ℕ → N) → W → Prop) (h : ∀ s, Often (F s)) :
    Often (fun w => ∀ t : ℕ → N, (∀ i, InDom w (t i)) →
      ∃ s, (∀ j < n, s j = t j) ∧ F s w) := by
  induction n generalizing F with
  | zero =>
    let s := fun _ : ℕ => check ∅
    exact (h s).mono fun _ a _ _ => ⟨s,fun _ l => (Nat.not_lt_zero _ l).elim,a⟩
  | succ n ih =>
    have t := ih (fun s w => ∀ x, InDom w x → F (update s n x) w)
      (fun s => Often.names fun x => h (update s n x))
    apply t.mono
    intro w a y d
    obtain ⟨s,b,k⟩ := a y d
    refine ⟨_,?_,k (y n) (d n)⟩
    intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|rfl
    · rw [update_of_ne (ne_of_lt lt),b j lt]
    · simp

structure Good (w : W) : Prop where
  inf : omegaV ∈ L.domain w
  pairs : ∀ x y : Value, x ∈ L.domain w → y ∈ L.domain w →
    ∃ z ∈ L.domain w, ∀ t, t ∈ z ↔ t ∈ L.domain w ∧ (t = x ∨ t = y)
  unions : ∀ x ∈ L.domain w, ∃ z ∈ L.domain w, ∀ t,
    t ∈ z ↔ t ∈ L.domain w ∧ ∃ y ∈ L.domain w, y ∈ x ∧ t ∈ y
  powers : ∀ x ∈ L.domain w, ∃ z ∈ L.domain w, ∀ t,
    t ∈ z ↔ t ∈ L.domain w ∧ ∀ y ∈ t, y ∈ x
  schemes : ∀ (a : Code) (b : Value) (t : ℕ → Value), b ∈ L.domain w →
    (∀ i, t i ∈ L.domain w) →
    ∃ c : N, V w c = b ∧ ∃ s, (∀ j < a.width, (V w ∘ s) j = t j) ∧
      present (fun w z => z ∈ V w c ∧ a.unary s w z) w ∧
      present (imageTest c (a.binary s)) w

theorem good : Often Good := by
  have k (a : Code) := Often.names fun b : N =>
    finiteEnv a.width _ fun s => Code.schemas a s b
  apply (infinity.and ((Often.names fun x => Often.names (pair x)).and
    ((Often.names union).and ((Often.names power).and (Often.all k))))).mono
  rintro w ⟨i,p,u,t,r⟩
  refine ⟨i,?_,?_,?_,?_⟩
  · rintro _ _ ⟨x,h,rfl⟩ ⟨y,d,rfl⟩
    exact p x h y d
  · rintro _ ⟨x,h,rfl⟩
    exact u x h
  · rintro _ ⟨x,h,rfl⟩
    exact t x h
  · rintro a _ v ⟨x,h,rfl⟩ hv
    choose y hy ey using (show ∀ j, ∃ z, InDom w z ∧ V w z = v j from hv)
    obtain ⟨s,e,f⟩ := r a x h y hy
    exact ⟨x,rfl,s,fun j l => (congrArg (V w) (e j l)).trans (ey j),f⟩
end MO424726.Model

namespace MO424726.Model
open Generic Set Function OMA.S_mo_424726

theorem Good.models {w : W} (g : Good w) {M : Type} (f : M → Value)
    (inj : Injective f) (onto : ∀ z, z ∈ L.domain w ↔ ∃ x, f x = z) :
    ModelsZF (fun x y => f x ∈ f y) := by
  have d (x : M) := (onto _).mpr ⟨x,rfl⟩
  have zmem : (∅ : Value) ∈ omegaV := ZFSet.mem_range.mpr ⟨0,rfl⟩
  have ze := L.transitive g.inf zmem
  obtain ⟨zero,e0⟩ := (onto _).mp ze
  have emp (x) : f x ∉ f zero := by rw [e0];simp
  constructor
  · exact ⟨zero,emp⟩
  · intro a b h
    apply inj
    apply ZFSet.ext
    intro z
    constructor
    · intro k
      obtain ⟨x,rfl⟩ := (onto _).mp (L.transitive (d a) k)
      exact (h x).mp k
    · intro k
      obtain ⟨x,rfl⟩ := (onto _).mp (L.transitive (d b) k)
      exact (h x).mpr k
  · intro a b
    obtain ⟨c,h,t⟩ := g.pairs _ _ (d a) (d b)
    obtain ⟨z,rfl⟩ := (onto _).mp h
    refine ⟨z,fun x => ?_⟩
    simp only [t,d x,true_and,inj.eq_iff]
  · intro a
    obtain ⟨c,h,t⟩ := g.unions _ (d a)
    obtain ⟨z,rfl⟩ := (onto _).mp h
    refine ⟨z,fun x => ?_⟩
    rw [t]
    constructor
    · rintro ⟨_,y,dy,k⟩
      obtain ⟨i,rfl⟩ := (onto _).mp dy
      exact ⟨i,k⟩
    · exact fun ⟨i,k⟩ => ⟨d _,_,d i,k⟩
  · intro a
    obtain ⟨c,h,t⟩ := g.powers _ (d a)
    obtain ⟨z,rfl⟩ := (onto _).mp h
    refine ⟨z,fun x => ?_⟩
    rw [t]
    constructor
    · exact fun e i => e.2 (f i)
    · refine fun e => ⟨d _,?_⟩
      intro y k
      obtain ⟨i,rfl⟩ := (onto _).mp (L.transitive (d x) k)
      exact e i k
  · obtain ⟨a,j⟩ := (onto _).mp g.inf
    refine ⟨a,zero,emp,by rw [j,e0]; exact zmem,?_⟩
    intro x hx
    rw [j] at hx
    obtain ⟨n,en⟩ := ZFSet.mem_range.mp hx
    have h : insert (f x) (f x) ∈ f a := by
      rw [j,← en]
      exact ZFSet.mem_range.mpr ⟨n+1,rfl⟩
    obtain ⟨y,e⟩ := (onto _).mp (L.transitive (d a) h)
    refine ⟨y,fun i => ?_,by rw [e];exact h⟩
    dsimp only
    rw [e,ZFSet.mem_insert_iff,inj.eq_iff,or_comm]
  · rintro a ⟨x,h⟩
    obtain ⟨z,k,t⟩ := ZFSet.mem_wf.has_min {z | z ∈ f a} ⟨f x,h⟩
    obtain ⟨i,rfl⟩ := (onto _).mp (L.transitive (d a) k)
    exact ⟨i,k,fun y m n => t _ n m⟩
  · intro p hp s a
    obtain ⟨code,t⟩ := Code.captured _ f onto inj hp
    obtain ⟨c,e,b,k,⟨y,dy,hy⟩,_⟩ := g.schemes code _ (f ∘ s) (d a) (fun _ => d _)
    obtain ⟨u,rfl⟩ := (onto _).mp dy
    refine ⟨u,fun x => ?_⟩
    rw [hy,t,comp_update]
    unfold Code.unary
    dsimp only
    rw [e,code.agreesOn _ _ _ (Code.sameUpdate k 0 (f x)),and_iff_right (d x)]
  · intro p hp s a one
    obtain ⟨code,t⟩ := Code.captured _ f onto inj hp
    obtain ⟨c,e,b,k,_,y,dy,hy⟩ := g.schemes code _ (f ∘ s) (d a) (fun _ => d _)
    obtain ⟨u,rfl⟩ := (onto _).mp dy
    have bridge (x z : M) : code.binary b w (f x) (f z) ↔
        p (update (update s 0 x) 1 z) := by
      rw [t,comp_update,comp_update]
      exact code.agreesOn _ _ _ (Code.sameUpdate (Code.sameUpdate k 0 (f x)) 1 (f z))
    refine ⟨u,fun z => ?_⟩
    rw [hy,and_iff_right (d z)]
    unfold imageTest
    rw [e]
    constructor
    · rintro ⟨v,dv,h,hz,_⟩
      obtain ⟨x,rfl⟩ := (onto _).mp dv
      exact ⟨x,h,(bridge x z).mp hz⟩
    · rintro ⟨x,h,hz⟩
      refine ⟨_,d x,h,(bridge x z).mpr hz,?_⟩
      intro v dv l
      obtain ⟨i,rfl⟩ := (onto _).mp dv
      exact congrArg f ((one x h).unique ((bridge x i).mp l) hz)

noncomputable def carrierType (w : W) : Type :=
  have := (L.smallDom w).to_subtype
  Shrink.{0} (L.domain w)
noncomputable def enumeration (w : W) : carrierType w ≃ L.domain w :=
  have := (L.smallDom w).to_subtype
  (equivShrink.{0} (L.domain w)).symm
noncomputable def value (w : W) (i : carrierType w) := (enumeration w i).val
def rel (w : W) (x y : carrierType w) := value w x ∈ value w y
theorem valInj (w : W) : Injective (value w) :=
  fun _ _ e => (enumeration w).injective (Subtype.ext e)
theorem valOnto (w : W) (z : Value) : z ∈ L.domain w ↔ ∃ x, value w x = z := by
  constructor
  · intro h
    obtain ⟨x,e⟩ := (enumeration w).surjective ⟨z,h⟩
    exact ⟨x,congrArg Subtype.val e⟩
  · exact fun ⟨x,h⟩ => h ▸ (enumeration w x).property

theorem symmetricZF : Often (fun w => ModelsZF (rel w)) :=
  good.mono fun w h => h.models _ (valInj w) (valOnto w)

theorem belowEveryCondition (p : P) :
    ∃ w, Hit w p ∧ ModelsZF (rel w) := realize symmetricZF p
end MO424726.Model

namespace MO424726.Model
open Generic Product Set Function OMA.S_mo_424726

theorem emptyAgree (g : G) : agrees ∅ g 1 := fun _ h => (Finset.notMem_empty _ h).elim
def seen (w : W) (a : Value) := ∃ g, InDom w (tr g (check a))
noncomputable def cv (w : W) (a : Value) := V w (check a)
theorem cvMem {w : W} {a z : Value} :
    z ∈ cv w a ↔ ∃ x ∈ a, seen w x ∧ cv w x = z := by
  rw [cv,checkMember]
  constructor
  · rintro ⟨x,h,g,d,e,k⟩
    exact ⟨_,h,⟨g,d⟩,(checkStable w x k).symm.trans e⟩
  · rintro ⟨x,h,⟨g,d⟩,rfl⟩
    exact ⟨x,h,g,d,checkStable w x (emptyAgree g),emptyAgree g⟩

theorem cvIn {w : W} {x} (h : seen w x) : cv w x ∈ L.domain w := by
  obtain ⟨g,d⟩ := h
  exact ⟨_,d,checkStable w _ (emptyAgree g)⟩

theorem seenFixed (x : Value) : Often (fun w => seen w x) :=
  (contains (check x)).mono fun _ d => ⟨1,by rwa [trOne]⟩

-- The check names reflect membership even before evaluation.
theorem rawCheck {a y} : (∃ p, L.edge (check a) y p) ↔
    ∃ x ∈ a, y.2 = (check x).2 := by
  rw [checkEq a]
  let u := (equivShrink.{0} a).symm
  constructor
  · rintro ⟨_,i,g,_,rfl,_⟩
    exact ⟨_,(u i).property,rfl⟩
  · rintro ⟨x,h,e⟩
    obtain ⟨i,eq⟩ := u.surjective ⟨x,h⟩
    refine ⟨topP,i,y.1,emptyAgree _,?_,le_of_eq (turnTop _).symm⟩
    change y = (y.1 * 1,(check (u i).val).2)
    rw [mul_one,eq]; exact Prod.ext rfl e

theorem rawInjective : Injective (fun x => (check x).2) := by
  intro a
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    intro b eq
    have h : check a = check b := Prod.ext ((checkFst _).trans (checkFst _).symm) eq
    apply ZFSet.ext
    intro x
    constructor
    · intro e
      have k := (rawCheck (a := a) (y := check x)).mpr ⟨x,e,rfl⟩
      rw [h] at k
      obtain ⟨z,u,r⟩ := rawCheck.mp k
      exact (ih x e r).symm ▸ u
    · intro e
      have k := (rawCheck (a := b) (y := check x)).mpr ⟨x,e,rfl⟩
      rw [← h] at k
      obtain ⟨z,u,r⟩ := rawCheck.mp k
      exact (ih z u r.symm) ▸ u

theorem diagonalSeen {I : Type*} (d : I → Value) (inj : Injective d)
    {F : I → W → Prop} (h : ∀ i, Often (F i)) :
    Often (fun w => ∀ i, seen w (d i) → F i w) := by
  have aux (x : N) : Often (fun w => ∀ i, x.2 = (check (d i)).2 → F i w) := by
    by_cases e : ∃ i, x.2 = (check (d i)).2
    · obtain ⟨i,l⟩ := e
      exact (h i).mono fun _ k j t => (inj (rawInjective (l.symm.trans t))) ▸ k
    · exact always fun _ i t => (e ⟨i,t⟩).elim
  apply (Often.names aux).mono
  rintro w k i ⟨g,v⟩
  exact k _ v i rfl

theorem seenNames {F : Value → W → Prop} (h : ∀ x, Often (F x)) :
    Often (fun w => ∀ x, seen w x → F x w) :=
  diagonalSeen id injective_id h

variable {I : Type} [LinearOrder I] [WellFoundedLT I]
noncomputable def initStep (i : I) (f : ∀ j : I, j < i → Value) :=
  ZFSet.range fun j : {a : I // a < i} => f j.val j.property
noncomputable def initial : I → Value := wellFounded_lt.fix initStep
theorem initEq (i : I) : initial i = initStep i (fun j _ => initial j) :=
  WellFounded.fix_eq _ _ _

theorem memInitial {z : Value} {i : I} : z ∈ initial i ↔ ∃ j < i, initial j = z := by
  rw [initEq i,initStep,ZFSet.mem_range]
  exact ⟨fun ⟨j,h⟩ => ⟨_,j.property,h⟩,fun ⟨j,t,h⟩ => ⟨⟨j,t⟩,h⟩⟩

theorem irref (a : Value) : a ∉ a := fun h => ZFSet.mem_wf.asymmetric _ _ h h
theorem initialInj : Injective (initial (I := I)) := by
  intro i j h
  rcases lt_trichotomy i j with l|e|l
  · exact (irref _ (memInitial.mpr ⟨_,l,h⟩)).elim
  · exact e
  · exact (irref _ (memInitial.mpr ⟨_,l,h.symm⟩)).elim

theorem natMem {n : ℕ} {z : Value} : z ∈ natV n ↔ ∃ k < n, natV k = z := by
  induction n with
  | zero => simp [natV]
  | succ n ih =>
    rw [natV,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (rfl|⟨k,h,e⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨k,by omega,e⟩
    · rintro ⟨k,h,e⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
      · exact .inl e.symm
      · exact .inr ⟨k,l,e⟩
theorem natInj : Injective natV := by
  intro i j h
  rcases lt_trichotomy i j with l|e|l
  · exact (irref _ (natMem.mpr ⟨_,l,h⟩)).elim
  · exact e
  · exact (irref _ (natMem.mpr ⟨_,l,h.symm⟩)).elim
theorem natLt {i j} : natV i ∈ natV j ↔ i < j := by
  rw [natMem]
  exact ⟨fun ⟨_,h,e⟩ => natInj e ▸ h,fun h => ⟨i,h,rfl⟩⟩

noncomputable def idx (w : W) (i : I) := cv w (initial i)
def vis (w : W) (i : I) := seen w (initial i)
theorem idxMem {w : W} {i : I} {z} :
    z ∈ idx w i ↔ ∃ j < i, vis w j ∧ idx w j = z := by
  simp only [idx,cvMem,memInitial,vis]
  constructor
  · rintro ⟨_,⟨j,h,rfl⟩,d,e⟩
    exact ⟨j,h,d,e⟩
  · rintro ⟨j,h,d,e⟩
    exact ⟨_,⟨j,h,rfl⟩,d,e⟩

theorem idxInj {w : W} {i j : I} (d : vis w i) (t : vis w j)
    (e : idx w i = idx w j) : i = j := by
  rcases lt_trichotomy i j with l|r|l
  · exact (irref _ (idxMem.mpr ⟨_,l,d,e⟩)).elim
  · exact r
  · exact (irref _ (idxMem.mpr ⟨_,l,t,e.symm⟩)).elim

theorem cvPair (a b : Value) : Often (fun w =>
    cv w ({a,b} : Value) = {cv w a,cv w b}) := by
  apply ((seenFixed a).and (seenFixed b)).mono
  intro w t
  apply ZFSet.ext
  intro z
  rw [cvMem,ZFSet.mem_pair]
  simp only [ZFSet.mem_pair]
  constructor
  · rintro ⟨_,(rfl|rfl),_,rfl⟩ <;> simp
  · rintro (rfl|rfl)
    · exact ⟨a,Or.inl rfl,t.1,rfl⟩
    · exact ⟨b,Or.inr rfl,t.2,rfl⟩
theorem cvOp (a b : Value) : Often (fun w =>
    cv w (ZFSet.pair a b) = ZFSet.pair (cv w a) (cv w b)) := by
  apply ((cvPair {a} {a,b}).and ((cvPair a a).and (cvPair a b))).mono
  rintro w ⟨e,h,k⟩
  rw [ZFSet.pair_eq_singleton,ZFSet.pair_eq_singleton] at h
  rw [ZFSet.pair,e,h,k];rfl
end MO424726.Model

namespace MO424726.Model
open Generic Product Set Function OMA.S_mo_424726
theorem openEx {A : Type*} [Countable A] {f : A → W → Prop}
    (h : ∀ i, OpenTruth (f i)) : OpenTruth (fun w => ∃ i, f i w) := by
  apply (Often.all h).mono
  rintro w a ⟨i,k⟩
  obtain ⟨p,t,r⟩ := a i k
  exact ⟨p,t,r.mono fun _ g s => ⟨i,g s⟩⟩
theorem openAll {A : Type*} [Countable A] {f : A → W → Prop}
    (h : ∀ i, OpenTruth (f i)) : OpenTruth (fun w => ∀ i, f i w) := by
  apply (openEx (fun i => (h i).neg)).neg.transfer
  exact always fun _ => by simp

variable {I : Type} [LinearOrder I] [WellFoundedLT I]
theorem everyVis {f : I → W → Prop} (h : ∀ i, Often (f i)) :
    Often (fun w => ∀ i, vis w i → f i w) := diagonalSeen initial initialInj h
theorem openVis {f : I → W → Prop} (h : ∀ i, OpenTruth (f i)) :
    OpenTruth (fun w => ∀ i, vis w i → f i w) := by
  have b : OpenTruth (fun w => ∃ i, vis w i ∧ ¬f i w) := by
    apply (everyVis fun i => (h i).neg).mono
    rintro w a ⟨i,d,k⟩
    obtain ⟨p,t,r⟩ := a i d k
    exact ⟨p,t,(r.and (seenFixed (initial i))).mono fun _ g s => ⟨i,g.2,g.1 s⟩⟩
  apply b.neg.transfer
  exact always fun _ => by simp
variable {r : ℕ} (e : I ↪ Values r)

def reg (i : I) (n : ℕ) (w : W) :=
  ∃ p, Hit w p ∧ p.val (r,0,n) = some (e i).val
def firstAt (i : I) (n : ℕ) (w : W) :=
  reg e i n w ∧ ∀ k, k < n → ¬reg e i k w

omit [LinearOrder I] [WellFoundedLT I] in
theorem regOpen (i : I) (n : ℕ) : OpenTruth (reg e i n) := by
  apply always
  rintro w ⟨p,t,h⟩
  exact ⟨p,t,always fun _ u => ⟨p,u,h⟩⟩
omit [LinearOrder I] [WellFoundedLT I] in
theorem firstOpen (i : I) (n : ℕ) : OpenTruth (firstAt e i n) :=
  (regOpen e i n).conj (openAll fun k => (openConst (k < n)).impl (regOpen e i k).neg)
omit [LinearOrder I] [WellFoundedLT I] in
theorem firstExists (i : I) : Often (fun w => ∃ n, firstAt e i n w) := by
  classical
  apply (dense (fun p : P => ∃ n, p.val (r,0,n) = some (e i).val)
    (fun p => genericSurjection p r 0 (e i))).mono
  rintro w ⟨p,h,n,d⟩
  have t : ∃ n, reg e i n w := ⟨n,p,h,d⟩
  exact ⟨Nat.find t,Nat.find_spec t,fun _ l => Nat.find_min t l⟩
omit [LinearOrder I] [WellFoundedLT I] in
theorem regShift {g : G} (h : agrees {(r,0)} g 1) (w : W) (i : I) (n : ℕ) :
    reg e i n ((change g⁻¹).shift w) ↔ reg e i n w := by
  have eq (p : P) : (turn g⁻¹ p).val (r,0,n) = p.val (r,0,n) := by
    change p.val (slot (g⁻¹)⁻¹ _) = _
    have k : g r 0 = 0 := h _ (Finset.mem_singleton_self _)
    rw [inv_inv,slot,k]
  constructor
  · rintro ⟨p,t,d⟩
    refine ⟨turn g p,((change g⁻¹).hit w _).mp ?_,?_⟩
    · change Hit _ (turn g⁻¹ (turn g p))
      rwa [← turnMul,inv_mul_cancel,turnOne]
    · rw [← eq,← turnMul,inv_mul_cancel,turnOne]; exact d
  · rintro ⟨p,t,d⟩
    exact ⟨_,((change g⁻¹).hit w p).mpr t,(eq p).trans d⟩

omit [LinearOrder I] [WellFoundedLT I] in
theorem firstShift {g : G} (h : agrees {(r,0)} g 1) {i : I} {n : ℕ} {p : P}
    (f : Force p (firstAt e i n)) : Force (turn g p) (firstAt e i n) := by
  have t : Force ((change g⁻¹).cond (turn g p)) (firstAt e i n) := by
    change Force (turn g⁻¹ (turn g p)) _
    rwa [← turnMul,inv_mul_cancel,turnOne]
  apply ((change g⁻¹).pullForce t).mono
  intro w a b
  simpa only [firstAt,regShift e h] using a b
noncomputable def ticket (j : I) (n : ℕ) := ZFSet.pair (initial j) (natV n)
noncomputable def graph (i : I) : N :=
  let T := {a : I × ℕ × P // a.1 < i ∧ Force a.2.2 (firstAt e a.1 a.2.1)}
  (1,Raw.node {(r,0)} T (fun a => a.val.2.2)
    (fun a => (check (ticket a.val.1 a.val.2.1)).1)
    (fun a => (check (ticket a.val.1 a.val.2.1)).2))
theorem graphEq (i : I) : Often (fun w => ∀ z, z ∈ V w (graph e i) ↔
    ∃ j < i, vis w j ∧ ∃ n, firstAt e j n w ∧ ZFSet.pair (idx w j) (natV n) = z) := by
  have a : Often (fun w => ∀ j : I, ∀ n, seen w (ticket j n) →
      vis w j ∧ cv w (ticket j n) = ZFSet.pair (idx w j) (natV n) ∧
      ((∃ p, Hit w p ∧ Force p (firstAt e j n)) → firstAt e j n w)) := by
    have inj : Injective (fun x : I × ℕ => ticket x.1 x.2) := by
      intro x y h
      obtain ⟨l,k⟩ := ZFSet.pair_inj.mp h
      exact Prod.ext (initialInj l) (natInj k)
    have b := diagonalSeen _ inj (fun x =>
      (seenFixed (initial x.1)).and ((cvOp (initial x.1) (natV x.2)).and
       (numbers.and (truth (F := firstAt e x.1 x.2)))))
    apply b.mono
    intro w k j n s
    obtain ⟨t,u,v,l⟩ := k (j,n) s
    exact ⟨t,u.trans (congrArg _ (v n)),l⟩
  have b := everyVis (fun j : I => Often.all fun n =>
    (contains (check (ticket j n))).and (firstOpen e j n))
  apply (a.and b).mono
  rintro w ⟨h,k⟩ z
  rw [L.mem]
  constructor
  · rintro ⟨x,d,⟨p,t,u,g,l,rfl,c⟩,rfl⟩
    let j := u.val.1
    let n := u.val.2.1
    obtain ⟨v,y,s⟩ := h j n ⟨g,d⟩
    exact ⟨j,u.property.1,v,n,s ⟨_,t.up c,firstShift e l u.property.2⟩,
      y.symm.trans (checkStable w _ (emptyAgree g)).symm⟩
  · rintro ⟨j,hj,d,n,f,rfl⟩
    obtain ⟨v,b'⟩ := k j d n
    obtain ⟨p,t,u⟩ := b' f
    have z' : seen w (ticket j n) := ⟨1,by rwa [trOne]⟩
    refine ⟨_,v,⟨p,t,⟨(j,n,p),hj,u⟩,1,fun _ _ => rfl,?_,?_⟩,(h j n z').2.1⟩
    · exact (trOne _).symm
    · exact le_of_eq (turnOne _).symm

variable {w : W}
theorem valDom (x : carrierType w) : value w x ∈ L.domain w := (enumeration w x).property
theorem findChild {x : carrierType w} {z} (h : z ∈ value w x) :
    ∃ t, value w t = z := (valOnto w _).mp (L.transitive (valDom x) h)

theorem simplePair (z x y : carrierType w) :
    (∀ t, rel w t z ↔ t = x ∨ t = y) ↔ value w z = {value w x,value w y} := by
  constructor
  · intro h
    apply ZFSet.ext
    intro a
    rw [ZFSet.mem_pair]
    constructor
    · intro d
      obtain ⟨t,rfl⟩ := findChild d
      simpa only [(valInj w).eq_iff] using (h t).mp d
    · rintro (rfl|rfl)
      · exact (h _).mpr (.inl rfl)
      · exact (h _).mpr (.inr rfl)
  · intro e t
    simp only [rel,e,ZFSet.mem_pair,(valInj w).eq_iff]
theorem codeEq (model : ModelsZF (rel w)) (p x y : carrierType w) :
    PairCode (rel w) p x y ↔ value w p = ZFSet.pair (value w x) (value w y) := by
  have s (z : carrierType w) : (∀ t, rel w t z ↔ t = x) ↔ value w z = {value w x} := by
    simpa only [or_self,ZFSet.pair_eq_singleton] using simplePair z x x
  simp only [PairCode,s,simplePair,ZFSet.pair]
  constructor
  · intro h
    apply ZFSet.ext
    intro a
    rw [ZFSet.mem_pair]
    constructor
    · intro d
      obtain ⟨t,rfl⟩ := findChild d
      exact (h t).mp d
    · intro d
      have l : a ∈ L.domain w := by
        rcases d with rfl|rfl
        · obtain ⟨c,u⟩ := model.pair x x
          rw [← ZFSet.pair_eq_singleton,← (simplePair _ _ _).mp u]; exact valDom _
        · obtain ⟨c,u⟩ := model.pair x y
          rw [← (simplePair _ _ _).mp u]; exact valDom _
      obtain ⟨t,rfl⟩ := (valOnto w _).mp l
      exact (h t).mpr d
  · intro e t
    rw [rel,e,ZFSet.mem_pair]

theorem atEq (model : ModelsZF (rel w)) (f x y : carrierType w) :
    AtVal (rel w) f x y ↔ ZFSet.pair (value w x) (value w y) ∈ value w f := by
  simp only [AtVal,codeEq model]
  constructor
  · rintro ⟨p,h,t⟩
    rw [← t];exact h
  · intro h
    obtain ⟨p,t⟩ := findChild h
    exact ⟨p,by rw [rel,t];exact h,t⟩
omit [LinearOrder I] [WellFoundedLT I] in
theorem regUnique {i j : I} {n} (a : reg e i n w) (b : reg e j n w) : i = j := by
  obtain ⟨p,u,t⟩ := a
  obtain ⟨q,v,s⟩ := b
  obtain ⟨m,l,k⟩ := u.common v
  exact e.injective (Subtype.ext (Option.some.inj ((l _ _ t).symm.trans (k _ _ s))))

omit [LinearOrder I] [WellFoundedLT I] in
theorem firstUnique {i : I} {n m} (a : firstAt e i n w) (b : firstAt e i m w) : n = m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (b.2 _ h a.1).elim
  · exact h
  · exact (a.2 _ h b.1).elim

include e in
theorem countedIndex (i : I) : Often (fun w => ModelsZF (rel w) →
    ∀ a o, value w a = idx w i → value w o = omegaV → Counted (rel w) o a) := by
  apply ((graphEq e i).and ((contains (graph e i)).and (everyVis (firstExists e)))).mono
  rintro w ⟨h,d,k⟩ model a o ha ho
  obtain ⟨f,hf⟩ := (valOnto w _).mp ⟨_,d,rfl⟩
  have ev (x y) : AtVal (rel w) f x y ↔ ∃ j < i, vis w j ∧ ∃ n,
      firstAt e j n w ∧ idx w j = value w x ∧ natV n = value w y := by
    simp only [atEq model,hf,h,ZFSet.pair_inj]
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro p t
    rw [rel,hf,h] at t
    obtain ⟨j,l,v,n,_,u⟩ := t
    have b : natV n ∈ value w o := ho.symm ▸ (ZFSet.mem_range.mpr ⟨n,rfl⟩ : natV n ∈ omegaV)
    obtain ⟨x,hx⟩ := (valOnto w _).mp (cvIn v)
    obtain ⟨y,hy⟩ := findChild b
    change value w x = idx w j at hx
    refine ⟨x,y,?_,?_,(codeEq model _ _ _).mpr ?_⟩
    · rw [rel,ha,hx]; exact idxMem.mpr ⟨_,l,v,rfl⟩
    · rw [rel,hy]; exact b
    · rw [hx,hy]; exact u.symm
  · intro x t
    rw [rel,ha,idxMem] at t
    obtain ⟨j,l,v,hx⟩ := t
    obtain ⟨n,g⟩ := k j v
    have b : natV n ∈ value w o := by rw [ho]; exact ZFSet.mem_range.mpr ⟨n,rfl⟩
    obtain ⟨y,hy⟩ := findChild b
    refine ⟨y,(ev x y).mpr ⟨j,l,v,n,g,hx,hy.symm⟩,?_⟩
    intro z u
    obtain ⟨j',_,v',n',g',t',hz⟩ := (ev x z).mp u
    obtain rfl := idxInj v v' (hx.trans t'.symm)
    obtain rfl := firstUnique e g g'
    exact valInj w (hz.symm.trans hy.symm)
  · intro x y z u t
    obtain ⟨j,_,_,n,g,hx,hz⟩ := (ev x z).mp u
    obtain ⟨j',_,_,n',g',hy,hz'⟩ := (ev y z).mp t
    obtain rfl := natInj (hz.trans hz'.symm)
    obtain rfl := regUnique e g.1 g'.1
    exact valInj w (hx.symm.trans hy)
end MO424726.Model

namespace MO424726.Model
open Generic Product Set Function OMA.S_mo_424726
variable {w : W}
def closedSet (b : Value) : Prop := ∀ x ∈ b, ∀ y ∈ x, y ∈ b
theorem cutOrd {a : carrierType w} (h : OMA.S_mo_424726.Ord (rel w) a)
    {b : Value} (k : closedSet b) (sub : ∀ z ∈ b, z ∈ value w a) :
    value w a = b ∨ b ∈ value w a := by
  by_cases e : ∀ z ∈ value w a, z ∈ b
  · exact .inl (ZFSet.ext fun z => ⟨e z,sub z⟩)
  push Not at e
  obtain ⟨x,⟨hx,ne⟩,l⟩ := ZFSet.mem_wf.has_min {z | z ∈ value w a ∧ z ∉ b} e
  obtain ⟨t,rfl⟩ := findChild hx
  have eq : value w t = b := by
    apply ZFSet.ext
    intro z
    constructor
    · intro d
      obtain ⟨i,rfl⟩ := findChild d
      by_contra g
      exact l _ ⟨h.1 t hx i d,g⟩ d
    · intro d
      obtain ⟨i,rfl⟩ := findChild (sub z d)
      rcases h.2 i t (sub _ d) hx with rfl|r|r
      · exact (ne d).elim
      · exact r
      · exact (ne (k _ d _ r)).elim
  exact .inr (eq ▸ hx)
theorem memOmega {x : Value} : x ∈ omegaV ↔ ∃ n, natV n = x := ZFSet.mem_range
theorem omegaLimit {o : carrierType w} (e : value w o = omegaV) : LimitOrd (rel w) o := by
  have num (i) : rel w i o ↔ ∃ n, natV n = value w i := by rw [rel,e,memOmega]
  have get (n) : ∃ i, value w i = natV n :=
    findChild (x := o) (by rw [e,memOmega];exact ⟨n,rfl⟩)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i h j k
    obtain ⟨n,u⟩ := (num i).mp h
    rw [rel,← u,natMem] at k
    obtain ⟨m,_,v⟩ := k
    exact (num j).mpr ⟨m,v⟩
  · intro i j h k
    obtain ⟨n,u⟩ := (num i).mp h
    obtain ⟨m,v⟩ := (num j).mp k
    rw [← (valInj w).eq_iff,rel,rel,← u,← v,natLt,natLt,natInj.eq_iff]
    omega
  · obtain ⟨i,h⟩ := get 0
    exact ⟨i,(num i).mpr ⟨0,h.symm⟩⟩
  · intro i h
    obtain ⟨n,u⟩ := (num i).mp h
    obtain ⟨j,v⟩ := get (n+1)
    exact ⟨j,(num j).mpr ⟨_,v.symm⟩, by rw [rel,← u,v,natLt];omega⟩

theorem omegaEq {o : carrierType w} (l : LimitOrd (rel w) o)
    (min : ∀ i, rel w i o → ¬ LimitOrd (rel w) i) : value w o = omegaV := by
  have all (n) : natV n ∈ value w o := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      apply (cutOrd l.1 (b := natV n) ?_ ?_).resolve_left
      · intro e
        cases n with
        | zero =>
          obtain ⟨x,k⟩ := l.2.1
          rw [rel,e,natV] at k
          exact ZFSet.notMem_empty _ k
        | succ n =>
          have d : natV n ∈ value w o := ih _ (by omega)
          obtain ⟨x,h⟩ := findChild d
          obtain ⟨y,u,t⟩ := l.2.2 x (by rw [rel,h];exact d)
          rw [rel,e,natMem] at u
          obtain ⟨m,k,g⟩ := u
          rw [rel,h,← g,natLt] at t
          omega
      · intro x h y t
        obtain ⟨j,r,rfl⟩ := natMem.mp h
        obtain ⟨i,s,rfl⟩ := natMem.mp t
        exact natLt.mpr (s.trans r)
      · intro x h
        obtain ⟨j,r,rfl⟩ := natMem.mp h
        exact ih _ r
  apply (cutOrd l.1 (b := omegaV) ?_ ?_).resolve_right
  · intro d
    obtain ⟨x,h⟩ := findChild d
    exact min x (by rw [rel,h];exact d) (omegaLimit h)
  · intro x h y t
    obtain ⟨n,rfl⟩ := memOmega.mp h
    obtain ⟨j,_,rfl⟩ := natMem.mp t
    exact memOmega.mpr ⟨_,rfl⟩
  · intro x h
    obtain ⟨n,rfl⟩ := memOmega.mp h
    exact all n

variable {I : Type} [LinearOrder I] [WellFoundedLT I]
-- Every visible level lies below any internally uncountable ordinal.
theorem levels {r : ℕ} (e : I ↪ Values r) : Often (fun w => ModelsZF (rel w) →
    ∀ a o, OMA.S_mo_424726.Ord (rel w) a → value w o = omegaV →
      ¬ Counted (rel w) o a → ∀ i : I, vis w i → idx w i ∈ value w a) := by
  apply (everyVis (countedIndex e)).mono
  intro w t model a o h eq ne i
  induction i using WellFounded.induction (wellFounded_lt (α := I)) with
  | h i ih =>
    intro d
    apply (cutOrd h (b := idx w i) ?_ ?_).resolve_left
    · exact fun k => ne (t i d model a o k eq)
    · intro x u y v
      obtain ⟨j,s,_,rfl⟩ := idxMem.mp u
      obtain ⟨k,l,g,rfl⟩ := idxMem.mp v
      exact idxMem.mpr ⟨_,l.trans s,g,rfl⟩
    · intro x u
      obtain ⟨j,s,v,rfl⟩ := idxMem.mp u
      exact ih j s v
theorem pairName (a b : N) : ∃ x, Often (fun w => V w x = {V w a,V w b}) := by
  let s := Set.range (fun t : Bool => if t then a else b)
  have : Small.{0} s := small_range _
  let F : Test := fun w y => y = V w a ∨ y = V w b
  have k : Often (fun w => V w a ∈ L.domain w ∧ V w b ∈ L.domain w) :=
    ((contains a).and (contains b)).mono fun _ t => ⟨⟨_,t.1,rfl⟩,⟨_,t.2,rfl⟩⟩
  refine ⟨collect (supp a ⊔ supp b) s F,?_⟩
  apply ((collection (F := F) (m := supp a ⊔ supp b) (s := s) ?_ ?_ ?_).and k).mono
  · rintro w ⟨t,x,y⟩
    apply ZFSet.ext
    intro z
    rw [t,ZFSet.mem_pair]
    exact ⟨And.right,fun d => ⟨by rcases d with rfl|rfl <;> assumption,d⟩⟩
  · intro g t w z
    simp only [F,supports (le_sup_left) t,supports (le_sup_right) t]
  · intro x
    apply (((L.openEq x a).neg.conj (L.openEq x b).neg).neg).transfer
    exact always fun _ => by unfold F;tauto
  · apply ((contains a).and (contains b)).mono
    rintro w ⟨ha,hb⟩ z _ (rfl|rfl)
    · exact ⟨a,⟨true,rfl⟩,ha,rfl⟩
    · exact ⟨b,⟨false,rfl⟩,hb,rfl⟩

theorem opOpen (x y f : N) : OpenTruth (fun w => ZFSet.pair (V w x) (V w y) ∈ V w f) := by
  obtain ⟨a,h⟩ := pairName x x
  obtain ⟨b,k⟩ := pairName x y
  obtain ⟨p,t⟩ := pairName a b
  apply (L.openMem p f).transfer
  apply (h.and (k.and t)).mono
  rintro w ⟨u,v,l⟩
  change V w p ∈ V w f ↔ _
  rw [l,u,v,ZFSet.pair_eq_singleton];rfl

def digit (x : N) (n v : ℕ) (w : W) :=
  ZFSet.pair (natV n) (natV v) ∈ V w x
def live (f : N) (i : I) (x : N) (w : W) :=
  ZFSet.pair (V w x) (idx w i) ∈ V w f ∧ ∀ n, ∃ v, digit x n v w
def afterK (x y : N) (k : ℕ) (w : W) :=
  ∀ n, k < n → ∀ u v, digit x n u w → digit y n v w → u < v
def ranked (f : N) (J : Type) [LinearOrder J] [WellFoundedLT J] (w : W) :=
  (∀ i : J, vis w i → ∃ x, InDom w x ∧ live f i x w) ∧
  ∀ i : J, vis w i → ∀ j : J, vis w j → i < j →
    ∀ x, InDom w x → ∀ y, InDom w y → live f i x w → live f j y w →
      ∃ k, afterK x y k w

theorem digitOpen (x : N) (n v : ℕ) : OpenTruth (digit x n v) := by
  apply (opOpen (check (natV n)) (check (natV v)) x).transfer
  exact numbers.mono fun _ k => by rw [k,k]; rfl
theorem liveOpen (f : N) (i : I) (x : N) : OpenTruth (live f i x) :=
  (opOpen x (check (initial i)) f).conj (openAll fun n => openEx (digitOpen x n))
theorem afterOpen (x y : N) (k : ℕ) : OpenTruth (afterK x y k) :=
  openAll fun n => (openConst (k < n)).impl (openAll fun u => openAll fun v =>
    (digitOpen x n u).impl ((digitOpen y n v).impl (openConst (u < v))))
theorem rankedOpen (f : N) : OpenTruth (ranked f I) :=
  (openVis fun i : I => OpenTruth.existsName (liveOpen f i)).conj
    (openVis fun i : I => openVis fun j : I => (openConst (i < j)).impl
      (OpenTruth.allNames fun x => OpenTruth.allNames fun y =>
        (liveOpen f i x).impl ((liveOpen f j y).impl (openEx (afterOpen x y)))))

theorem rankingRequired {r : ℕ} (e : I ↪ Values r) : Often (fun w => ModelsZF (rel w) →
    ∀ o a D f, value w o = omegaV → OMA.S_mo_424726.Ord (rel w) a →
    ¬ Counted (rel w) o a → (∀ x, rel w x D → Func (rel w) x o o) →
    (∀ i, rel w i a → ∃ x, rel w x D ∧ AtVal (rel w) f x i) →
    (∀ x y i j, AtVal (rel w) f x i → AtVal (rel w) f y j → rel w i j →
      Earlier (rel w) o x y) → ∀ b, V w b = value w f → ranked b I w) := by
  apply (levels e).mono
  intro w h m o a D f eq oa nc dom onto sep b hb
  have lvl := h m a o oa eq nc
  have num (n : ℕ) : ∃ x, value w x = natV n :=
    findChild (x := o) (by rw [eq,memOmega]; exact ⟨n,rfl⟩)
  constructor
  · intro i d
    obtain ⟨z,hz⟩ := findChild (lvl i d)
    obtain ⟨x,dx,tx⟩ := onto z (by rw [rel,hz]; exact lvl i d)
    obtain ⟨y,dy,hy⟩ := valDom x
    change V w y = value w x at hy
    refine ⟨y,dy,?_,?_⟩
    · rw [hy,hb,← hz]; exact (atEq m _ _ _).mp tx
    · intro n
      obtain ⟨u,hu⟩ := num n
      obtain ⟨v,ev,_⟩ := (dom x dx).2 u (by rw [rel,hu,eq,memOmega]; exact ⟨_,rfl⟩)
      obtain ⟨p,hp,pc⟩ := ev
      obtain ⟨u',v',_,hv',pc'⟩ := (dom x dx).1 p hp
      have t := (ZFSet.pair_inj.mp (((codeEq m _ _ _).mp pc).symm.trans
        ((codeEq m _ _ _).mp pc'))).2
      rw [rel,eq,memOmega] at hv'
      obtain ⟨j,hj⟩ := hv'
      refine ⟨j,?_⟩
      rw [digit,hy,← hu,hj,← t,← (codeEq m _ _ _).mp pc];exact hp
  · intro i d j g l x dx y dy hx hy
    obtain ⟨z,hz⟩ := findChild (lvl i d)
    obtain ⟨t,ht⟩ := findChild (lvl j g)
    obtain ⟨u,hu⟩ := (valOnto w (V w x)).mp ⟨_,dx,rfl⟩
    obtain ⟨v,hv⟩ := (valOnto w (V w y)).mp ⟨_,dy,rfl⟩
    obtain ⟨c,hc,cut⟩ := sep u v z t
      (by rw [atEq m,hu,hz,← hb]; exact hx.1)
      (by rw [atEq m,hv,ht,← hb]; exact hy.1)
      (by rw [rel,hz,ht];exact idxMem.mpr ⟨_,l,d,rfl⟩)
    rw [rel,eq,memOmega] at hc
    obtain ⟨k,hk⟩ := hc
    refine ⟨k,?_⟩
    intro n hn s r' hs hr
    obtain ⟨p,hp⟩ := num n
    obtain ⟨q,hq⟩ := num s
    obtain ⟨b',hb'⟩ := num r'
    have res := cut p (by rw [rel,hp,eq,memOmega]; exact ⟨_,rfl⟩)
      (by rw [rel,hp,← hk,natLt]; exact hn) q b'
      (by rw [atEq m,hu,hp,hq]; exact hs) (by rw [atEq m,hv,hp,hb'];exact hr)
    rwa [rel,hq,hb',natLt] at res
end MO424726.Model

namespace MO424726.Model
open Generic Product Set Function OMA.S_mo_424726 Cardinal
abbrev Width (n : ℕ) := (beth (n : Ordinal.{0})).ord.ToType
abbrev Stage (n : ℕ) := Width n ×ₗ Bool
theorem widthSize (n : ℕ) : mk (Width n) = beth n := by
  rw [Width,mk_toType,card_ord]
theorem stageEmbed (n : ℕ) : Nonempty (Stage n ↪ Values n) := by
  let l : Index → Index → Prop := (· < ·)
  have b (i : Width n) : Ordinal.typein (α := Width n) (· < ·) i < Ordinal.type l := by
    rw [show Ordinal.type l = K.ord from Ordinal.type_toType _]
    exact (Ordinal.typein_lt_self i).trans (Cardinal.ord_strictMono
      (beth_strictMono (Ordinal.natCast_lt_omega0 n)))
  let f : Width n → Index := fun i => Ordinal.enum l ⟨Ordinal.typein (α := Width n) (· < ·) i,b i⟩
  have v (i) : allowed n (f i) := by
    change Ordinal.typein l (Ordinal.enum l ⟨Ordinal.typein (α := Width n) (· < ·) i,b i⟩) < _
    rw [Ordinal.typein_enum]
    exact Ordinal.typein_lt_self _
  have inj : Injective (fun i => (⟨f i,v i⟩ : Values n)) := by
    intro i j h
    exact Ordinal.typein_injective _ (congrArg Subtype.val
      ((Ordinal.enum l).injective (congrArg Subtype.val h)))
  rw [← le_def]
  apply le_trans _ (mk_le_of_injective inj)
  rw [Stage,← mk_congr toLex,mk_prod,lift_id,lift_id,widthSize]
  have h := aleph0_le_beth.{0} n
  exact (mul_le_mul_right (mk_le_aleph0.trans h : mk Bool ≤ beth n) _).trans
    (mul_eq_self h).le

theorem wide {A : Type} (h : mk A < K) : ∃ n, mk A < mk (Width n) := by
  by_contra! ne
  apply h.not_ge
  rw [K,beth_limit Ordinal.isSuccLimit_omega0]
  apply ciSup_le'
  intro i
  obtain ⟨n,t⟩ := Ordinal.lt_omega0.mp i.property
  rw [t,← widthSize]
  exact ne n

def allRanks (f : N) (w : W) := ∀ n, ranked f (Stage n) w
theorem allOpen (f : N) : OpenTruth (allRanks f) :=
  openAll fun n => rankedOpen (I := Stage n) f
theorem needAll : Often (fun w => ModelsZF (rel w) → HasRanking (rel w) →
    ∃ b, InDom w b ∧ allRanks b w) := by
  apply (Often.all (fun n => rankingRequired (stageEmbed n).some)).mono
  rintro w k m ⟨o,a,D,f,l,t,oa,nc,_,dom,_,onto,sep⟩
  obtain ⟨b,d,h⟩ := valDom f
  exact ⟨b,d,fun n => k n m o a D f (omegaEq l t) oa nc dom onto sep b h⟩
end MO424726.Model

namespace MO424726.Model
open Generic Product Set Function OMA.S_mo_424726
def low (c : ℕ) (p : P) : Rows c :=
  ⟨{ val := fun d => if d.1 ≤ c then p.val d else none
     valid := by intro d v e; split at e; exact p.valid _ _ e; cases e
     fin := by
       apply p.fin.subset
       intro d t e
       exact t (by simp [e]) },by
     intro d v e
     change (if d.1 ≤ c then p.val d else none) = some v at e
     split at e <;> first | assumption | cases e⟩
variable {c : ℕ} {p q : P}
theorem lowEq (h : low c p = low c q) {d : Slot} (l : d.1 ≤ c) :
    p.val d = q.val d := by
  have e := congrArg (fun z : Rows c => z.val.val d) h
  simpa only [low,if_pos l] using e

def cols (x : N) : Set ℤ := Prod.snd '' (supp x : Set (ℕ × ℤ))
theorem colsFin (x : N) : (cols x).Finite := (supp x).finite_toSet.image _
def short (c : ℕ) (g : G) := ∀ i ≤ c, g i = 1
theorem bounded (p : P) (f : N) : ∃ c, ∀ g, short c g → turn g p = p ∧ agrees (supp f) g 1 := by
  classical
  let s := (p.fin.image Prod.fst).toFinset ∪ (supp f).image Prod.fst
  refine ⟨s.sup id,?_⟩
  intro g h
  constructor
  · apply condExt
    funext d
    change p.val (slot g⁻¹ d) = _
    by_cases l : d.1 ≤ s.sup id
    · simp [slot,h _ l]
    · have none (u : Slot) (e : u.1 = d.1) : p.val u = none := by
        by_contra t
        apply l
        apply Finset.le_sup (f := id) (b := d.1)
        exact Finset.mem_union.mpr (.inl (((p.fin.image Prod.fst).mem_toFinset).mpr ⟨u,t,e⟩))
      rw [none (slot g⁻¹ d) rfl,none d rfl]
  · intro j hj
    rw [h j.1 (Finset.le_sup (f := id) (b := j.1)
      (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨_,hj,rfl⟩))))];rfl

noncomputable def reflect (c : ℕ) (s : Set ℤ) (k : ℤ) : G :=
  fun i => if i ≤ c then 1 else Involutive.toPerm _ (permInv s k)
theorem reflShort (c s k) : short c (reflect c s k) :=
  fun _ l => if_pos l
theorem reflInv (c s k) : (reflect c s k)⁻¹ = reflect c s k := by
  funext i
  simp only [Pi.inv_apply,reflect]
  split
  · exact inv_one
  · rfl
theorem lowTurn {g : G} (h : short c g) (p : P) : low c (turn g p) = low c p := by
  apply Subtype.ext
  apply condExt
  funext d
  by_cases l : d.1 ≤ c
  · simp only [low,turn,slot,Pi.inv_apply,h _ l,inv_one]; rfl
  · simp [low,l]

theorem joinMove (c : ℕ) (p q : P) (s : Set ℤ) (hs : s.Finite)
    (a : ∀ d : Slot, d.1 ≤ c ∨ col d ∈ s → ∀ v, p.val d = some v → q.val d = some v) :
    ∃ g, short c g ∧ (∀ i j, j ∈ s → g i j = j) ∧ ∃ r, r ≤ turn g p ∧ r ≤ q := by
  obtain ⟨k,h⟩ := fresh _ _ (finUsed q) (hs.union (finUsed p))
  let g := reflect c s k
  refine ⟨g,reflShort _ _ _,?_,merge q (turn g p),?_,left _ _⟩
  · intro i j t
    by_cases l : i ≤ c
    · unfold g; rw [reflShort c s k _ l]; rfl
    · change reflect _ _ _ _ _ = _
      rw [reflect,if_neg l]
      exact if_pos (Or.inl t)
  · intro d v e
    change p.val (slot g⁻¹ d) = some v at e
    change (q.val d).or (p.val (slot g⁻¹ d)) = some v
    cases f : q.val d with
    | none => exact e
    | some w =>
      rw [show g⁻¹ = g from reflInv _ _ _] at e
      have u := h (col d) (has f)
      by_cases t : d.1 ≤ c ∨ col d ∈ s
      · have eq : slot g d = d := by
          by_cases l : d.1 ≤ c
          · simp [slot,g,reflShort c s k _ l]
          · rw [slot,show g d.1 = _ from if_neg l]
            change (d.1,perm s k (col d),d.2.2) = d
            rw [perm,if_pos (Or.inl (t.resolve_left l))];rfl
        rw [eq] at e
        exact f.symm.trans (a d t v e)
      · have m := has e
        rw [slot,show g d.1 = _ from if_neg (not_or.mp t).1] at m
        change perm s k (col d) ∈ used p at m
        rw [perm,if_neg (not_or.mpr ⟨(not_or.mp t).2,fun z => u (Or.inl z)⟩)] at m
        exact (u (Or.inr m)).elim
def apart (c : ℕ) (x y : N) :=
  ∀ j ∈ supp y, c < j.1 → j.2 ∉ cols x

theorem clearMove (c : ℕ) (p q : P) (x y : N)
    (a : ∀ d : Slot, d.1 ≤ c → ∀ v, p.val d = some v → q.val d = some v) :
    ∃ g, short c g ∧ apart c x (tr g y) ∧ ∃ r, r ≤ turn g p ∧ r ≤ q := by
  obtain ⟨k,h⟩ := fresh _ _ ((finUsed q).union (colsFin x)) ((finUsed p).union (colsFin y))
  let g := reflect c ∅ k
  have eq (i : ℕ) (l : c < i) (j : ℤ) : g i j = k-j := by
    unfold g
    rw [reflect,if_neg l.not_ge]
    change perm ∅ k j = _
    simp [perm]
  refine ⟨g,reflShort _ _ _,?_,merge q (turn g p),?_,left _ _⟩
  · intro j t
    obtain ⟨b,u,rfl⟩ := Finset.mem_image.mp t
    change c < b.1 → g b.1 (y.1 b.1 b.2) ∉ cols x
    intro l m
    rw [eq _ l] at m
    have r : y.1 b.1 b.2 ∈ cols y :=
      ⟨_,Finset.mem_image.mpr ⟨b,u,rfl⟩,rfl⟩
    exact h _ (.inr m) (.inr (by simpa using r))
  · intro d v e
    change p.val (slot g⁻¹ d) = some v at e
    change (q.val d).or (p.val (slot g⁻¹ d)) = some v
    cases f : q.val d with
    | none => exact e
    | some w =>
      rw [show g⁻¹ = g from reflInv _ _ _] at e
      by_cases l : d.1 ≤ c
      · have t : slot g d = d := by simp [slot,g,reflShort c ∅ k _ l]
        rw [t] at e
        exact f.symm.trans (a d l v e)
      · have m := has e
        change g d.1 (col d) ∈ used p at m
        rw [eq _ (lt_of_not_ge l)] at m
        exact (h _ (.inl (has f)) (.inl m)).elim

theorem transport {g : G} {F H : W → Prop}
    (h : Force p F) (t : ∀ w, F ((change g⁻¹).shift w) → H w) :
    Force (turn g p) H := by
  have u : Force ((change g⁻¹).cond (turn g p)) F := by
    change Force (turn g⁻¹ (turn g p)) _
    rwa [← turnMul,inv_mul_cancel,turnOne]
  exact ((change g⁻¹).pullForce u).mono fun w a d => t w (a d)

theorem liveMove {I : Type} [LinearOrder I] [WellFoundedLT I] {i : I} {f x : N} {g : G}
    (k : agrees (supp f) g 1) (h : Force p (live f i x)) :
    Force (turn g p) (live f i (tr g x)) := by
  apply transport h
  intro w a
  unfold live digit idx cv at a ⊢
  rwa [supports le_rfl k,related g w x,related g w (check _),checkStable w _ (emptyAgree g)] at a

theorem digitMove {x : N} {n v : ℕ} (g : G) (h : Force p (digit x n v)) :
    Force (turn g p) (digit (tr g x) n v) := by
  apply transport h
  intro w a
  rwa [digit,related] at a

def upperCols (c : ℕ) (x : N) := {j : ℤ | ∃ i > c, (i,j) ∈ supp x}
theorem upperSub (c : ℕ) (x : N) : upperCols c x ⊆ cols x := by
  rintro j ⟨i,_,d⟩
  exact ⟨_,d,rfl⟩
theorem localDigit {x : N} {n v : ℕ} (h : Force p (digit x n v))
    (a : ∀ d : Slot, d.1 ≤ c ∨ col d ∈ upperCols c x →
        ∀ u, p.val d = some u → q.val d = some u) :
    Force q (digit x n v) := by
  apply (digitOpen x n v).neg.mono
  intro w t hq
  by_contra ne
  obtain ⟨r,hr,nr⟩ := t ne
  obtain ⟨i,li,ki⟩ := hq.common hr
  obtain ⟨g,sh,s,u,l,k⟩ := joinMove c p (w.seq i) _ ((colsFin x).subset (upperSub c x))
    (fun d z m e => li d m (a d z m e))
  have ag : agrees (supp x) g 1 := by
    intro j d
    by_cases b : j.1 ≤ c
    · rw [sh _ b];rfl
    · exact s _ _ ⟨_,lt_of_not_ge b,d⟩
  have y := (digitMove g h).down l
  obtain ⟨w',z,yes,no⟩ := realize (y.and (nr.down (k.trans ki))) u
  have pos := yes z
  rw [digit,supported _ _ _ ag] at pos
  exact no z pos

theorem joint {r : P} {x y : N} {k n v u : ℕ}
    (b : apart c x y) (p' : p ≤ r) (q' : q ≤ r) (e : low c p = low c q)
    (t : Force r (afterK x y k)) (l : k < n) (a : Force p (digit x n u))
    (d : Force q (digit y n v)) : u < v := by
  classical
  let z := splice (cols x) p q
  have h : Force z (digit x n u) := by
    apply localDigit (c := c) a
    intro j hj i f
    change (if col j ∈ cols x then p.val j else q.val j) = some i
    split
    · exact f
    next g => exact (lowEq e (hj.resolve_right fun y' => g (upperSub _ _ y'))).symm.trans f
  have g : Force z (digit y n v) := by
    apply localDigit (c := c) d
    intro j hj i f
    change (if col j ∈ cols x then p.val j else q.val j) = some i
    split
    next s =>
      apply (lowEq e _).trans f
      apply hj.resolve_right
      rintro ⟨m,l',r'⟩
      exact b _ r' l' s
    · exact f
  obtain ⟨_,hit,m,o,cut⟩ := realize (h.and (g.and (t.down (spliceLe _ p' q')))) z
  exact cut hit n l u v (m hit) (o hit)
end MO424726.Model

namespace MO424726.Model
open Generic Product Set Function OMA.S_mo_424726
variable {p q : P} {c n : ℕ} {f x y : N}
theorem extractNat {F : ℕ → W → Prop} (o : ∀ i, OpenTruth (F i))
    (a : Force p (fun w => ∃ i, F i w)) : ∃ q, q ≤ p ∧ ∃ i, Force q (F i) := by
  obtain ⟨w,t,b,d⟩ := realize (a.and (Often.all o)) p
  obtain ⟨i,h⟩ := b t
  obtain ⟨r,u,z⟩ := d i h
  obtain ⟨m,l,k⟩ := t.common u
  exact ⟨_,l,i,z.down k⟩

theorem witness (a : Force p (allRanks f)) (i : Stage n) :
    ∃ q, q ≤ p ∧ ∃ x, Force q (live f i x) := by
  apply extract (liveOpen f i)
  exact (a.and (seenFixed (initial i))).mono fun _ h t => (h.1 t n).1 i h.2

theorem compareLive {i j : Stage n} (a : Force p (allRanks f)) (l : i < j)
    (u : Force p (live f i x)) (v : Force p (live f j y)) :
    ∃ q, q ≤ p ∧ ∃ k, Force q (afterK x y k) := by
  apply extractNat (afterOpen x y)
  apply ((a.and (u.and v)).and (((contains x).and (contains y)).and
    ((seenFixed (initial i)).and (seenFixed (initial j))))).mono
  rintro w ⟨⟨h,s,t⟩,⟨dx,dy⟩,di,dj⟩ b
  exact (h b n).2 i di j dj l x dx y dy (s b) (t b)
theorem readDigit {i : Stage n} (u : Force p (live f i x)) (m : ℕ) :
    ∃ q, q ≤ p ∧ ∃ v, Force q (digit x m v) :=
  extractNat (digitOpen x m) (u.mono fun _ h t => (h t).2 m)

structure Block (c : ℕ) (p : P) (f : N) {n : ℕ} (i : Width n) where
  r : P
  le : r ≤ p
  a : N
  b : N
  lower : Force r (live f (toLex (i,false)) a)
  upper : Force r (live f (toLex (i,true)) b)
  disjoint : apart c a b
  k : ℕ
  cut : Force r (afterK a b k)

theorem blockExists (t : Force p (allRanks f))
    (s : ∀ g, short c g → turn g p = p ∧ agrees (supp f) g 1)
    (i : Width n) : Nonempty (Block c p f i) := by
  obtain ⟨u,h,y,v⟩ := witness t (n := n) (toLex (i,true))
  obtain ⟨z,k,x,d⟩ := witness (t.down h) (n := n) (toLex (i,false))
  obtain ⟨g,l,b,r,hr,kr⟩ := clearMove c u z x y (fun j _ a e => k j a e)
  have lo := d.down kr
  have hi := (liveMove (s g l).2 v).down hr
  have below := kr.trans (k.trans h)
  obtain ⟨q,hq,m,cut⟩ := compareLive (t.down below)
    (show toLex (i,false) < toLex (i,true) from Prod.Lex.right _ (by decide)) lo hi
  exact ⟨⟨q,hq.trans below,x,tr g y,lo.down hq,hi.down hq,b,m,cut⟩⟩

abbrev Signature (c : ℕ) := Rows c × Set (Rows c × ℕ × ℕ)
theorem smallSig (c : ℕ) : Cardinal.mk (Signature c) < K :=
  smallProd (rowBound c) (niceNameBound c)
def signature {i : Width n} (b : Block c p f i) : Signature c :=
  (low c b.r,{z | ∃ q, q ≤ b.r ∧ low c q = z.1 ∧ Force q (digit b.b z.2.1 z.2.2)})

theorem conflict (t : Force p (allRanks f))
    (s : ∀ g, short c g → turn g p = p ∧ agrees (supp f) g 1)
    {i j : Width n} (l : i < j) (a : Block c p f i) (b : Block c p f j)
    (e : signature a = signature b) : False := by
  have h : low c b.r = low c a.r := congrArg Prod.fst e.symm
  obtain ⟨g,d,_,r,u,v⟩ := clearMove c b.r a.r a.b b.a
    (fun _ m _ z => (lowEq h m).symm.trans z)
  have first := a.upper.down v
  have second := (liveMove (s g d).2 b.lower).down u
  obtain ⟨q,hq,k,cmp⟩ := compareLive (t.down (v.trans a.le))
    (show toLex (i,true) < toLex (j,false) from Prod.Lex.left _ _ l) first second
  let m := max k b.k + 1
  obtain ⟨z,hz,w,dw⟩ := readDigit (first.down hq) m
  obtain ⟨z',hz',w',dw'⟩ := readDigit (second.down (hz.trans hq)) m
  have uw := dw.down hz'
  have lt : w < w' := by
    obtain ⟨_,hit,h1,h2,h3⟩ := realize (uw.and (dw'.and
      (cmp.down (hz'.trans hz)))) z'
    exact h3 hit m (Nat.lt_succ_of_le (le_max_left _ _)) w w' (h1 hit) (h2 hit)
  have lowMatch : (low c z',m,w) ∈ (signature a).2 :=
    ⟨z',hz'.trans (hz.trans (hq.trans v)),rfl,uw⟩
  rw [e] at lowMatch
  obtain ⟨z'',le,eq,y⟩ := lowMatch
  have back : turn g⁻¹ z' ≤ b.r := by
    have a' := turnLe g⁻¹ (hz'.trans (hz.trans (hq.trans u)))
    rwa [← turnMul,inv_mul_cancel,turnOne] at a'
  have bd := digitMove g⁻¹ dw'
  rw [← trMul,inv_mul_cancel,trOne] at bd
  have l' : low c (turn g⁻¹ z') = low c z'' := by
    have inv : short c g⁻¹ := fun i hi => by simp [d _ hi]
    exact (lowTurn inv _).trans eq.symm
  exact lt.not_ge (joint b.disjoint back le l' b.cut
    (Nat.lt_succ_of_le (le_max_right _ _)) bd y).le

theorem impossible (p : P) (f : N) : ¬ Force p (allRanks f) := by
  intro t
  obtain ⟨c,s⟩ := bounded p f
  obtain ⟨n,h⟩ := wide (smallSig c)
  let b := fun i : Width n => (blockExists t s i).some
  have inj : Injective (fun i => signature (b i)) := by
    intro i j e
    rcases lt_trichotomy i j with l|r|l
    · exact (conflict t s l _ _ e).elim
    · exact r
    · exact (conflict t s l _ _ e.symm).elim
  exact h.not_ge (Cardinal.mk_le_of_injective inj)

theorem countermodel : ∃ (M : Type) (R : M → M → Prop), ModelsZF R ∧ ¬ HasRanking R := by
  obtain ⟨w,_,m,h,o⟩ := realize (symmetricZF.and
    (needAll.and (Often.names allOpen))) topP
  refine ⟨carrierType w,rel w,m,?_⟩
  intro a
  obtain ⟨f,d,r⟩ := h m a
  obtain ⟨p,_,t⟩ := o f d r
  exact impossible p f t
end MO424726.Model

theorem OMA.disproof : ¬ (∀ (M : Type) (R : M → M → Prop),
    OMA.S_mo_424726.ModelsZF R → OMA.S_mo_424726.HasRanking R) := by
  intro h
  obtain ⟨M,R,zf,no⟩ := MO424726.Model.countermodel
  exact no (h M R zf)

#print axioms OMA.disproof
