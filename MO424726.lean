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
