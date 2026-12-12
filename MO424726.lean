import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
MO 424726, Charles Wang, "Choicelessly assigning ordinals to fast growing functions".
The formal statements below separate the ZFC constructions from the
combinatorial obstruction used in the symmetric-extension argument.
-/
namespace MO424726

abbrev Baire := ℕ → ℕ
abbrev First := (Ordinal.omega.{0} 1).ToType

def Before (x y : Baire) : Prop := ∃ N, ∀ n ≥ N, x n < y n

theorem before_asymm {x y : Baire} (a : Before x y) (b : Before y x) : False := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact (hi (max i j) (le_max_left _ _)).not_ge (hj _ (le_max_right _ _)).le

theorem countablePred (a : First) : Countable {b : First // b < a} := by
  have h := Ordinal.typein_lt_type (α := First) (· < ·) a
  rw [Ordinal.type_toType, Cardinal.lt_omega_iff_card_lt, Ordinal.card_typein,
    Cardinal.lt_aleph_one_iff] at h
  exact Cardinal.mk_le_aleph0_iff.mp h

theorem dominatingChain (g : First → Baire) : ∃ F : First → Baire,
    (∀ i j, i < j → Before (F i) (F j)) ∧ ∀ i n, g i n < F i n := by
  classical
  have num (j : First) : ∃ e : {i : First // i < j} → ℕ, Function.Injective e :=
    @Countable.exists_injective_nat _ (countablePred j)
  choose e he using num
  let step (j : First) (prev : ∀ i : First, i < j → Baire) (n : ℕ) : ℕ :=
    let v (k : ℕ) : ℕ :=
      if h : ∃ i, e j i = k then prev h.choose.val h.choose.property n else 0
    max (g j n) ((Finset.range (n+1)).sup v) + 1
  have wf : WellFounded ((· < ·) : First → First → Prop) := IsWellFounded.wf
  let F : First → Baire := wf.fix step
  have hj (j : First) : F j = step j (fun k _ => F k) := WellFounded.fix_eq wf step j
  have grow (i j : First) (hij : i < j) : Before (F i) (F j) := by
    let t : {i : First // i < j} := ⟨i,hij⟩
    refine ⟨e j t, fun n hn => ?_⟩
    rw [hj j]
    unfold step
    apply Nat.lt_succ_of_le
    apply le_trans _ (le_max_right _ _)
    have hm : e j t ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    refine le_trans ?_ (Finset.le_sup (f := _) hm)
    have hx : ∃ u, e j u = e j t := ⟨t,rfl⟩
    simp only [dif_pos hx, he j hx.choose_spec, t, le_refl]
  refine ⟨F,grow,?_⟩
  intro i n
  rw [hj i]
  exact Nat.lt_succ_of_le (le_max_left _ _)

/-- The edited question, in the ordinary Lean universe with choice. -/
theorem partialRank : ∃ (D : Set Baire) (φ : D → First), Function.Surjective φ ∧
    ∀ x y, φ x < φ y → Before x.val y.val := by
  obtain ⟨F,h,_⟩ := dominatingChain (fun _ _ => 0)
  have inj : Function.Injective F := by
    intro i j eq
    rcases lt_trichotomy i j with l|e|g
    · have ht := h i j l
      rw [eq] at ht
      exact (before_asymm ht ht).elim
    · exact e
    · have ht := h j i g
      rw [eq] at ht
      exact (before_asymm ht ht).elim
  let f : First ≃ Set.range F := Equiv.ofInjective F inj
  refine ⟨_, f.symm, f.symm.surjective, ?_⟩
  intro x y xy
  have ht := h _ _ xy
  change Before (f (f.symm x)).val (f (f.symm y)).val at ht
  simpa using ht

/-- The unedited full-domain problem implies an unbounded family. -/
theorem totalNeedsUnbounded {I : Type} [LinearOrder I] [NoMaxOrder I]
    (φ : Baire → I) (surj : Function.Surjective φ)
    (mono : ∀ x y, Before x y → φ x ≤ φ y) :
    ∃ f : I → Baire, ¬ ∃ g, ∀ i, Before (f i) g := by
  refine ⟨Function.surjInv surj, ?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨i,hi⟩ := exists_gt (φ g)
  have h := mono _ _ (hg i)
  rw [Function.surjInv_eq surj] at h
  exact hi.not_ge h

/-- Possible coordinate values in the intermediate ZFC universe.
Rectangles give a strict inequality within each pair of levels.
Compatibility gives a crossing at arbitrarily large coordinates. -/
theorem rectangleObstruction {I : Type} [LinearOrder I]
    (lo hi : I → ℕ → Set ℕ)
    (inh : ∀ i n, (hi i n).Nonempty)
    (rect : ∀ i, ∃ N, ∀ n ≥ N, ∀ a ∈ lo i n, ∀ b ∈ hi i n, a < b)
    (cross : ∀ i j, i < j → ∀ N, ∃ n ≥ N, ∃ b ∈ hi i n, ∃ a ∈ lo j n, b < a) :
    ∃ h : I → Baire, Function.Injective h := by
  classical
  let h := fun i n => Nat.find (inh i n)
  have sep (i j : I) (ij : i < j) : h i ≠ h j := by
    obtain ⟨N,hN⟩ := rect j
    obtain ⟨n,hn,b,hb,a,ha,ba⟩ := cross i j ij N
    have h1 : h i n ≤ b := Nat.find_min' (inh i n) hb
    have h2 : a < h j n := hN n hn a ha _ (Nat.find_spec (inh j n))
    intro e
    rw [e] at h1
    exact (lt_of_le_of_lt h1 (ba.trans h2)).false
  refine ⟨h, ?_⟩
  intro i j e
  exact (lt_trichotomy i j).elim (fun l => (sep i j l e).elim)
    (fun r => r.resolve_right (fun g => sep j i g e.symm))

#print axioms partialRank
#print axioms totalNeedsUnbounded
#print axioms rectangleObstruction
/-- If an ω₁-indexed family has no strict eventual bound, a chain can
be made to dominate that family diagonally. -/
theorem totalOfUnbounded (g : First → Baire) (hu : ¬ ∃ b, ∀ i, Before (g i) b) :
    ∃ φ : Baire → First, Function.Surjective φ ∧
      ∀ x y, (∃ N, ∀ n ≥ N, x n ≤ y n) → φ x ≤ φ y := by
  classical
  obtain ⟨F,grow,dom⟩ := dominatingChain g
  have wf : WellFounded ((· < ·) : First → First → Prop) := IsWellFounded.wf
  have fails (b : Baire) : {i | ¬ Before (F i) b}.Nonempty := by
    by_contra h
    apply hu
    refine ⟨b,fun i => ?_⟩
    have pos : Before (F i) b := by by_contra hn; exact h ⟨i,hn⟩
    obtain ⟨N,hn⟩ := pos
    refine ⟨N,fun n hN => lt_trans ?_ (hn n hN)⟩
    exact dom i n
  let φ := fun b => wf.min _ (fails b)
  have spec (b : Baire) : ¬ Before (F (φ b)) b := wf.min_mem _ (fails b)
  have lower (b : Baire) (i : First) (h : i < φ b) : Before (F i) b := by
    by_contra hn
    exact wf.not_lt_min {j | ¬ Before (F j) b} (x := i) hn h
  refine ⟨φ,?_,?_⟩
  · intro i
    refine ⟨F i,?_⟩
    rcases lt_trichotomy (φ (F i)) i with h|h|h
    · exact (spec (F i) (grow _ _ h)).elim
    · exact h
    · have bad := lower (F i) _ h
      exact (before_asymm bad bad).elim
  · rintro x y ⟨N,h⟩
    apply le_of_not_gt
    intro lt
    obtain ⟨k,hk⟩ := lower x _ lt
    exact spec y ⟨max k N, fun n hn =>
      lt_of_lt_of_le (hk n (le_trans (le_max_left _ _) hn))
        (h n (le_trans (le_max_right _ _) hn))⟩
#print axioms totalOfUnbounded
/- A finite-support forcing interface. Smaller conditions are stronger.
   The hypotheses refer to arbitrary separated levels. Independence is a
   compatibility property for deciding two digits under any strengthening.
   This structure abstracts forcing, it is not a construction of a ZF model. -/
structure SupportData (I P T : Type) [LinearOrder I] [Preorder P] where
  placed : P → T → I → Bool → Prop
  digit : P → T → ℕ → ℕ → Prop
  independent : T → T → Prop
  realize : ∀ i b, ∃ p x, placed p x i b
  persist : ∀ {p q x i b}, q ≤ p → placed p x i b → placed q x i b
  persistDigit : ∀ {p q x n v}, q ≤ p → digit p x n v → digit q x n v
  decideDigit : ∀ p x n, ∃ q, q ≤ p ∧ ∃ v, digit q x n v
  apart : ∀ {p q x y i j b c}, placed p x i b → placed q y j c →
    ∃ r z, r ≤ p ∧ placed r z j c ∧ independent x z ∧
      (∀ s, s ≤ r → ∀ n v, digit s z n v → ∃ t, t ≤ q ∧ digit t y n v)
  combine : ∀ {p q r x y n v w}, independent x y → q ≤ p → r ≤ p →
    digit q x n v → digit r y n w →
    ∃ s, s ≤ p ∧ digit s x n v ∧ digit s y n w
  separate : ∀ {p x y i j b c}, placed p x i b → placed p y j c →
    (i < j ∨ (i = j ∧ b = false ∧ c = true)) →
    ∃ q, q ≤ p ∧ ∃ N, ∀ n ≥ N, ∀ r, r ≤ q → ∀ v w,
      digit r x n v → digit r y n w → v < w

theorem supportBound {I P T : Type} [LinearOrder I] [Preorder P]
    (D : SupportData I P T) : ∃ h : I → Baire, Function.Injective h := by
  let possible (p : P) (x : T) (n : ℕ) : Set ℕ :=
    {v | ∃ q, q ≤ p ∧ D.digit q x n v}
  have block (i : I) : ∃ p x y, D.placed p x i false ∧ D.placed p y i true ∧
      ∃ N, ∀ n ≥ N, ∀ v ∈ possible p x n, ∀ w ∈ possible p y n, v < w := by
    obtain ⟨p,x,hx⟩ := D.realize i false
    obtain ⟨q,y,hy⟩ := D.realize i true
    obtain ⟨r,z,rp,hz,ind,_⟩ := D.apart hx hy
    have hx' := D.persist rp hx
    obtain ⟨s,sr,N,sep⟩ := D.separate hx' hz (.inr ⟨rfl,rfl,rfl⟩)
    refine ⟨s,x,z,D.persist sr hx',D.persist sr hz,N,?_⟩
    rintro n hn v ⟨u,us,hv⟩ w ⟨t,ts,hw⟩
    obtain ⟨a,ha,h1,h2⟩ := D.combine ind us ts hv hw
    exact sep n hn a ha v w h1 h2
  choose p x y hx hy rect using block
  apply rectangleObstruction (fun i => possible (p i) (x i)) (fun i => possible (p i) (y i)) _ rect
  · intro i j ij M
    obtain ⟨r,z,rp,hz,_,back⟩ := D.apart (hy i) (hx j)
    obtain ⟨s,sr,N,sep⟩ := D.separate (D.persist rp (hy i)) hz (.inl ij)
    let n := max M N
    obtain ⟨u,us,v,hv⟩ := D.decideDigit s (y i) n
    obtain ⟨t,tu,w,hw⟩ := D.decideDigit u z n
    have ts := le_trans tu us
    have hw' := back t (le_trans ts sr) n w hw
    exact ⟨n,le_max_left _ _,v,⟨u,le_trans us (le_trans sr rp),hv⟩,w,hw',
      sep n (le_max_right _ _) t ts v w (D.persistDigit tu hv) hw⟩
  · intro i n
    obtain ⟨q,hq,v,hv⟩ := D.decideDigit (p i) (y i) n
    exact ⟨v,q,hq,hv⟩
#print axioms supportBound
end MO424726

/-!
Finite partial functions on rows, columns and digit positions.
After factoring out a finite set, reindex the remaining copies in each
row by the integers. Opposite columns relative to k/2 are swapped.
-/
namespace MO424726.Product
abbrev Slot := ℕ × ℤ × ℕ
def col (c : Slot) := c.2.1
def flip (k : ℤ) (c : Slot) : Slot := (c.1,k - col c,c.2.2)
theorem twice (k : ℤ) : Function.Involutive (flip k) := by
  rintro ⟨a,b,c⟩
  simp [flip,col]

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

def move (k : ℤ) (p : Cond ok) : Cond ok where
  val c := p.val (flip k c)
  valid c v h := p.valid (flip k c) v h
  fin := Set.Finite.preimage (twice k).injective.injOn p.fin

theorem moveMove (k : ℤ) (p : Cond ok) : move k (move k p) = p := by
  have e : (move k (move k p)).val = p.val := funext fun c => congrArg p.val (twice k c)
  cases p
  simp only [move] at *
  congr

theorem monoMove (k : ℤ) {p q : Cond ok} (h : p ≤ q) : move k p ≤ move k q :=
  fun c v l => h (flip k c) v l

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

theorem right {p q : Cond ok} (h : ∀ c, col c ∈ used p → col c ∉ used q) :
    merge p q ≤ q := by
  intro c v e
  change (p.val c).or (q.val c) = some v
  cases f : p.val c with
  | none => exact e
  | some a => exact (h c (has f) (has e)).elim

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

structure Name (ok : ℕ → A → Prop) where
  supp : Set ℤ
  finite : supp.Finite
  digit : Cond ok → ℕ → ℕ → Prop
  dense : ∀ p n, ∃ q, q ≤ p ∧ ∃ v, digit q n v
  localize : ∀ {p q n v}, digit p n v →
    (∀ c, col c ∈ supp → ∀ a, p.val c = some a → q.val c = some a) → digit q n v

theorem persist {p q : Cond ok} {x : Name ok} {n v} (h : q ≤ p)
    (d : x.digit p n v) : x.digit q n v := x.localize d fun c _ => h c

def rename (k : ℤ) (x : Name ok) : Name ok where
  supp := (fun i => k-i) ⁻¹' x.supp
  finite := Set.Finite.preimage (show Function.Injective (fun i : ℤ => k-i) from
    fun _ _ e => sub_right_injective e).injOn x.finite
  digit p := x.digit (move k p)
  dense p n := by
    obtain ⟨q,h,v,d⟩ := x.dense (move k p) n
    refine ⟨move k q,?_,v,?_⟩
    · simpa only [moveMove] using monoMove k h
    · rw [moveMove]; exact d
  localize := by
    intro p q n v d t
    apply x.localize d
    intro c hc a h
    exact t (flip k c) (by change k - (k - col c) ∈ x.supp; simpa using hc) a h

def Apart (x y : Name ok) := ∀ i ∈ x.supp, i ∉ y.supp

theorem combine {p q r : Cond ok} {x y : Name ok} {n v w}
    (a : Apart x y) (hq : q ≤ p) (hr : r ≤ p)
    (l : x.digit q n v) (u : y.digit r n w) :
    ∃ s, s ≤ p ∧ x.digit s n v ∧ y.digit s n w := by
  refine ⟨_,spliceLe x.supp hq hr,x.localize l ?_,y.localize u ?_⟩
  · intro c hc b e
    simp [splice,hc,e]
  · intro c hc b e
    have hn : col c ∉ x.supp := fun m => a _ m hc
    simp [splice,hn,e]

theorem fresh (s t : Set ℤ) (hs : s.Finite) (ht : t.Finite) :
    ∃ k : ℤ, ∀ i ∈ s, k-i ∉ t := by
  obtain ⟨k,hk⟩ := ((hs.prod ht).image (fun z => z.1 + z.2)).exists_notMem
  exact ⟨k,fun i hi h => hk ⟨(i,k-i),⟨hi,h⟩,add_sub_cancel i k⟩⟩

variable {I : Type} [LinearOrder I]

/-- Ground data for two adjacent levels per index. Invariance is required
only for the column reflections and membership below stronger conditions.
The last field is the cutoff consequence of forcing eventual comparison. -/
structure Levels (ok : ℕ → A → Prop) (I : Type) [LinearOrder I] where
  holds : Cond ok → Name ok → I → Bool → Prop
  witness : ∀ i b, ∃ p x, holds p x i b
  stronger : ∀ {p q x i b}, q ≤ p → holds p x i b → holds q x i b
  symmetry : ∀ k, ∀ {p x i b}, holds p x i b → holds (move k p) (rename k x) i b
  cutoff : ∀ {p x y i j b c}, holds p x i b → holds p y j c →
    (i < j ∨ (i = j ∧ b = false ∧ c = true)) →
    ∃ q, q ≤ p ∧ ∃ N, ∀ n ≥ N, ∀ r, r ≤ q → ∀ v w,
      x.digit r n v → y.digit r n w → v < w

def assemble (L : Levels ok I) : SupportData I (Cond ok) (Name ok) where
  placed := L.holds
  digit p x := x.digit p
  independent := Apart
  realize := L.witness
  persist := L.stronger
  persistDigit := fun h d => persist h d
  decideDigit p x := x.dense p
  combine := fun a h k d e => combine a h k d e
  separate := L.cutoff
  apart := by
    intro p q x y i j b c _ hy
    obtain ⟨k,f⟩ := fresh _ _ ((finUsed p).union x.finite) ((finUsed q).union y.finite)
    have dis : ∀ d, col d ∈ used p → col d ∉ used (move k q) := by
      rintro d hd ⟨e,he,h⟩
      apply f _ (Or.inl hd)
      left
      refine ⟨flip k e,he,?_⟩
      change k - col e = k - col d
      rw [h]
    refine ⟨merge p (move k q),rename k y,left _ _,
      L.stronger (right dis) (L.symmetry k hy),?_,?_⟩
    · exact fun a ha h => f a (Or.inr ha) (Or.inr h)
    · intro s hs n v e
      have t := monoMove k (le_trans hs (right dis))
      rw [moveMove] at t
      exact ⟨_,t,e⟩

theorem productBound (L : Levels ok I) : ∃ f : I → Baire, Function.Injective f :=
  supportBound (assemble L)

theorem noLargeLevels (large : Cardinal.mk Baire < Cardinal.mk I) :
    ¬ Nonempty (Levels ok I) := by
  rintro ⟨L⟩
  obtain ⟨f,h⟩ := productBound L
  exact large.not_ge (Cardinal.mk_le_of_injective h)
#print axioms noLargeLevels

abbrev Index := (Cardinal.beth Ordinal.omega0.{0}).ord.ToType
theorem largeIndex : Cardinal.mk Baire < Cardinal.mk Index := by
  let graph := fun f : Baire => {z : ℕ × ℕ | f z.1 = z.2}
  have inj : Function.Injective graph := by
    intro f g h
    funext n
    have t : (n,g n) ∈ graph g := rfl
    rw [← h] at t
    exact t
  apply lt_of_le_of_lt (Cardinal.mk_le_of_injective inj)
  unfold Index
  rw [Cardinal.mk_toType,Cardinal.card_ord,Cardinal.mk_set,Cardinal.mk_prod,
    Cardinal.mk_nat,Cardinal.lift_id,Cardinal.aleph0_mul_aleph0]
  have e := Cardinal.beth_succ (0 : Ordinal.{0})
  rw [Cardinal.beth_zero] at e
  rw [← e]
  exact Cardinal.beth_strictMono (by simp)

theorem bethObstruction : ¬ Nonempty (Levels ok Index) := noLargeLevels largeIndex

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

def changeCol (f : ℤ → ℤ) (c : Slot) : Slot := (c.1,f (col c),c.2.2)

noncomputable def act (s : Set ℤ) (k : ℤ) (p : Cond ok) : Cond ok where
  val c := p.val (changeCol (perm s k) c)
  valid c v h := p.valid (changeCol (perm s k) c) v h
  fin := by
    have h : Function.Involutive (changeCol (perm s k)) := by
      rintro ⟨i,j,n⟩
      simp [changeCol,col,permInv s k j]
    exact Set.Finite.preimage h.injective.injOn p.fin

theorem compatibleOn (p q : Cond ok) (s : Set ℤ) (hs : s.Finite)
    (agree : ∀ c, col c ∈ s → ∀ v, p.val c = some v → q.val c = some v) :
    ∃ k r, r ≤ act s k p ∧ r ≤ q := by
  obtain ⟨k,h⟩ := fresh _ _ (finUsed q) (hs.union (finUsed p))
  refine ⟨k,merge q (act s k p),?_,left _ _⟩
  intro c v e
  change p.val (changeCol (perm s k) c) = some v at e
  change (q.val c).or (p.val (changeCol (perm s k) c)) = some v
  cases f : q.val c with
  | none => exact e
  | some w =>
    have u := h (col c) (has f)
    by_cases t : col c ∈ s
    · have eq : changeCol (perm s k) c = c := by
        change (c.1,perm s k (col c),c.2.2) = c
        rw [perm,if_pos (Or.inl t)]
        rfl
      rw [eq] at e
      exact f.symm.trans (agree c t v e)
    · have d : k - col c ∉ s := fun l => u (Or.inl l)
      have m := has e
      change perm s k (col c) ∈ used p at m
      rw [perm,if_neg (not_or.mpr ⟨t,d⟩)] at m
      exact (u (Or.inr m)).elim

/-- Locality is derived rather than postulated. Regularity means that a
digit decision forced densely below p is already forced by p. -/
structure SymReal (ok : ℕ → A → Prop) where
  supp : Set ℤ
  finite : supp.Finite
  digit : Cond ok → ℕ → ℕ → Prop
  dense : ∀ p n, ∃ q, q ≤ p ∧ ∃ v, digit q n v
  stronger : ∀ {p q n v}, q ≤ p → digit p n v → digit q n v
  fixed : ∀ k, ∀ {p n v}, digit p n v → digit (act supp k p) n v
  regular : ∀ p n v, (∀ q, q ≤ p → ∃ r, r ≤ q ∧ digit r n v) → digit p n v

def localName (x : SymReal ok) : Name ok where
  supp := x.supp
  finite := x.finite
  digit := x.digit
  dense := x.dense
  localize := by
    intro p q n v h agree
    apply x.regular
    intro r hr
    obtain ⟨k,u,hu,ur⟩ := compatibleOn p r x.supp x.finite
      (fun c l a e => hr c a (agree c l a e))
    exact ⟨u,ur,x.stronger hu (x.fixed k h)⟩

/-- A concrete collapse product. In row n the allowed values are
ordinals below the initial ordinal of beth n. -/
def allowed (n : ℕ) (a : Index) :=
  Ordinal.typein ((· < ·) : Index → Index → Prop) a < (Cardinal.beth n).ord

theorem noCollapseLevels : ¬ Nonempty (Levels allowed Index) :=
  bethObstruction
#print axioms localName
#print axioms noCollapseLevels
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

#print axioms niceNameBound
#print axioms noCollapse
#print axioms genericSurjection
end MO424726.Product

/-!
Every proposed table of finite-support real names has a pair of
translated entries whose failures of eventual comparison are dense
below a common condition. No forcing theorem is used in this statement.
-/
namespace MO424726.Product
variable {A : Type} {ok : ℕ → A → Prop} {I : Type} [LinearOrder I]

structure Ticket (ok : ℕ → A → Prop) where
  condition : Cond ok
  real : SymReal ok

/-- Orbit under the group generated by row-preserving reflections. -/
inductive Orbit (t : Ticket ok) : Cond ok → Name ok → Prop where
  | start : Orbit t t.condition (localName t.real)
  | reflect {p x} : Orbit t p x → ∀ k, Orbit t (move k p) (rename k x)

def AtLevel (T : I → Bool → Ticket ok) (p : Cond ok) (x : Name ok)
    (i : I) (b : Bool) := ∃ q, p ≤ q ∧ Orbit (T i b) q x

def BadTail (p : Cond ok) (x y : Name ok) :=
  ∀ q, q ≤ p → ∀ N : ℕ, ∃ n ≥ N, ∃ r, r ≤ q ∧ ∃ v w,
    x.digit r n v ∧ y.digit r n w ∧ w ≤ v

/-- The cardinal obstruction produces an explicit pair in the orbit.
No assumptions on the table beyond the individual symmetric names. -/
theorem orbitFailure (large : Cardinal.mk Baire < Cardinal.mk I)
    (T : I → Bool → Ticket ok) :
    ∃ i b j c, (i < j ∨ (i = j ∧ b = false ∧ c = true)) ∧
      ∃ p x y, AtLevel T p x i b ∧ AtLevel T p y j c ∧ BadTail p x y := by
  by_contra h
  apply noLargeLevels (ok := ok) large
  refine ⟨⟨AtLevel T,?_,?_,?_,?_⟩⟩
  · intro i b
    exact ⟨_,_,_,le_refl _,Orbit.start⟩
  · rintro p q x i b hq ⟨u,d,o⟩
    exact ⟨u,le_trans hq d,o⟩
  · rintro k p x i b ⟨q,d,o⟩
    exact ⟨_,monoMove k d,o.reflect k⟩
  · intro p x y i j b c hx hy lt
    have no : ¬ BadTail p x y := fun bad => h ⟨i,b,j,c,lt,p,x,y,hx,hy,bad⟩
    unfold BadTail at no
    push Not at no
    obtain ⟨q,d,N,t⟩ := no
    exact ⟨q,d,N,fun n u r e v w a b => t n u r e v w a b⟩

theorem collapseOrbitFailure (T : Index → Bool → Ticket allowed) :
    ∃ i b j c, (i < j ∨ (i = j ∧ b = false ∧ c = true)) ∧
      ∃ p x y, AtLevel T p x i b ∧ AtLevel T p y j c ∧ BadTail p x y :=
  orbitFailure largeIndex T

#print axioms orbitFailure
#print axioms collapseOrbitFailure
end MO424726.Product
