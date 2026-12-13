import Gacs.Statements

/-!
# Local clocks from stable trajectories

Each cell runs several copies of the same rule. After each step a permutation moves
the outputs between registers. Reading one copy in its successive registers preserves
the product bound, even if errors in different registers are completely correlated.

Two trajectories that differ everywhere suffice to encode any cyclic word. One pair
of registers is read at a fixed position every two steps. The comparison does not
need to know the position of the cell, the time, or either ideal trajectory.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs.Registers

variable {S I A : Type*}

/-- The alphabet equivalence allows the registers to be numbered by a single finite alphabet.
The contents of register `i` move to register `σ i` after each application of `f`. -/
def update (f : Rule S) (e : A ≃ (I → S)) (σ : Equiv.Perm I) : Rule A :=
  fun l c r => e.symm fun j =>
    f (e l (σ.symm j)) (e c (σ.symm j)) (e r (σ.symm j))

/-- A history of the copy initially in register `i`. -/
def follow (e : A ≃ (I → S)) (σ : Equiv.Perm I) (i : I)
    (η : History ℤ A) : History ℤ S :=
  fun t x => e (η t x) ((σ ^ t) i)

theorem follow_violations (f : Rule S) (e : A ≃ (I → S)) (σ : Equiv.Perm I)
    (i : I) (η : History ℤ A) :
    violSet f.step (follow e σ i η) ⊆ violSet (update f e σ).step η := by
  rintro ⟨t, x⟩
  rw [mem_violSet, mem_violSet]
  apply mt
  intro h
  simp only [follow, h, Rule.step, update, e.apply_symm_apply, pow_succ',
    Equiv.Perm.mul_apply, σ.symm_apply_apply]

section Laws

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

omit [MeasurableSingletonClass S] [Fintype S] in
theorem measurable_follow (e : A ≃ (I → S)) (σ : Equiv.Perm I) (i : I) :
    Measurable (follow e σ i) :=
  Measurable.of_eval fun t => Measurable.of_eval fun x =>
    (measurable_of_countable (fun a : A => e a ((σ ^ t) i))).comp (measurable_coord t x)

/-- Taking a single moving register costs no power or constant in the noise parameter. -/
theorem follow_productBounded {f : Rule S} {e : A ≃ (I → S)} {σ : Equiv.Perm I}
    {ρ : ℝ≥0∞} {μ : Measure (History ℤ A)}
    (h : ProductBounded (fun _ => (update f e σ).step) ρ μ) (i : I) :
    ProductBounded (fun _ => f.step) ρ (μ.map (follow e σ i)) := by
  intro B
  have hm : MeasurableSet {η | ∀ p ∈ B, p ∈ violSetT (fun _ => f.step) η} := by
    simp only [Set.ofPred_forall]
    exact B.measurableSet_biInter fun p _ => measurableSet_violated f p.1 p.2
  rw [Measure.map_apply (measurable_follow e σ i) hm]
  refine (measure_mono ?_).trans (h B)
  exact fun η hη p hp => follow_violations f e σ i η (hη p hp)

/-- A uniform deviation estimate for all registers loaded with either of two stable
trajectories. The threshold is independent of the number of registers and the permutation. -/
theorem follow_stable {f : Rule S} {y₀ y₁ : History ℤ S}
    (h₀ : StableTrajectory f y₀) (h₁ : StableTrajectory f y₁) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (e : A ≃ (I → S)) (σ : Equiv.Perm I) (i : I)
      (y : History ℤ S), (y = y₀ ∨ y = y₁) → ∀ μ : Measure (History ℤ A),
      IsProbabilityMeasure μ → (∀ᵐ η ∂μ, ∀ x, e (η 0 x) i = y 0 x) →
      ProductBounded (fun _ => (update f e σ).step) (ENNReal.ofReal ρ) μ →
      ∀ (t : ℕ) (x : ℤ), μ {η | follow e σ i η t x ≠ y t x} ≤ ENNReal.ofReal δ := by
  obtain ⟨r, hr, h⟩ := h₀.2 δ hδ
  obtain ⟨s, hs, k⟩ := h₁.2 δ hδ
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro e σ i y hy μ hμ hstart hbound t x
  have hm := measurable_follow e σ i
  have hp : IsProbabilityMeasure (μ.map (follow e σ i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ
  have hi : ∀ᵐ ξ ∂(μ.map (follow e σ i)), ξ 0 = y 0 := by
    apply (ae_map_iff hm.aemeasurable ((measurable_pi_apply 0) (measurableSet_singleton (y 0)))).2
    filter_upwards [hstart] with η hη
    ext z
    simpa [follow] using hη z
  have hb := follow_productBounded hbound i
  have he : MeasurableSet {ξ : History ℤ S | ξ t x ≠ y t x} :=
    (measurable_coord t x (measurableSet_singleton (y t x))).compl
  change μ (follow e σ i ⁻¹' {ξ | ξ t x ≠ y t x}) ≤ _
  rw [← Measure.map_apply hm he]
  rcases hy with rfl | rfl
  · exact h _ hp hi (hb.mono (ENNReal.ofReal_le_ofReal (min_le_left r s))) t x
  · exact k _ hp hi (hb.mono (ENNReal.ofReal_le_ofReal (min_le_right r s))) t x

end Laws

variable {p : ℕ}

/-- Two successive shifts move a pair forward one position on the cycle. -/
def shift (p : ℕ) : Equiv.Perm (ZMod p × Bool) where
  toFun := fun ⟨j, b⟩ => if b then (j+1, false) else (j, true)
  invFun := fun ⟨j, b⟩ => if b then (j, false) else (j-1, true)
  left_inv := by rintro ⟨j, _ | _⟩ <;> simp
  right_inv := by rintro ⟨j, _ | _⟩ <;> simp

theorem shift_even (j : ZMod p) (b : Bool) (n : ℕ) :
    (shift p ^ (2*n)) (j, b) = (j + n, b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, add_comm (2*n) 2, pow_add,
      Equiv.Perm.mul_apply, ih, pow_two, Equiv.Perm.mul_apply]
    cases b <;> simp [shift, add_assoc]

/-- Read a bit by testing whether the two specified registers disagree. -/
def read [DecidableEq S] (e : A ≃ (I → S)) (i j : I) (a : A) : Bool :=
  decide (e a i ≠ e a j)

def load (e : A ≃ (ZMod p × Bool → S)) (y₀ y₁ : History ℤ S)
    (w : ZMod p → Bool) : ℤ → A :=
  fun x => e.symm fun i => if i.2 && w i.1 then y₁ 0 x else y₀ 0 x

/-- Any prescribed cyclic word can be read in reverse order at every cell, with a
uniform error bound. The rule and the readout are the same for all words. -/
theorem cyclic_word [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    [DecidableEq S] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {f : Rule S} {y₀ y₁ : History ℤ S}
    (h₀ : StableTrajectory f y₀) (h₁ : StableTrajectory f y₁)
    (hne : ∀ t x, y₀ t x ≠ y₁ t x) (e : A ≃ (ZMod p × Bool → S))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (w : ZMod p → Bool) (μ : Measure (History ℤ A)),
      IsProbabilityMeasure μ → (∀ᵐ η ∂μ, η 0 = load e y₀ y₁ w) →
      ProductBounded (fun _ => (update f e (shift p)).step) (ENNReal.ofReal ρ) μ →
      ∀ (n : ℕ) (x : ℤ), μ {η | read e (0, false) (0, true) (η (2*n) x) ≠ w (-n)} ≤
        ENNReal.ofReal δ := by
  obtain ⟨ρ, hρ, h⟩ := follow_stable (A := A) (I := ZMod p × Bool) h₀ h₁ (δ/2) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  intro w μ hμ hstart hb n x
  let y : History ℤ S := if w (-n) then y₁ else y₀
  have hleft := h e (shift p) (-n, false) y₀ (.inl rfl) μ hμ (by
    filter_upwards [hstart] with η hη
    simp [hη, load]) hb (2*n) x
  have hright := h e (shift p) (-n, true) y (by unfold y; split <;> simp) μ hμ (by
    filter_upwards [hstart] with η hη
    intro z
    cases hw : w (-n) <;> simp [hη, load, y, hw]) hb (2*n) x
  simp only [follow, shift_even, neg_add_cancel] at hleft hright
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hleft hright).trans ?_))
  · intro η hη
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    apply hη
    rw [read, hn.1, hn.2]
    cases hw : w (-n) <;> simp [y, hw, hne]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The 1986 existence statement suffices for every integer period. The alphabet can
be identified with `Fin m` and the observable is a fixed function on that alphabet. -/
theorem clocks_of_gacs1986 (hg : Gacs1986Theorem) (p : ℕ) [NeZero p] :
    ∃ (m : ℕ) (F : Rule (Fin m)) (D : Fin m → Bool) (ξ : (ZMod p → Bool) → ℤ → Fin m),
      ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (w : ZMod p → Bool) (μ : Measure (History ℤ (Fin m))),
        IsProbabilityMeasure μ → (∀ᵐ η ∂μ, η 0 = ξ w) →
        ProductBounded (fun _ => F.step) (ENNReal.ofReal ρ) μ →
        ∀ (n : ℕ) (x : ℤ), μ {η | D (η (2*n) x) ≠ w (-n)} ≤ ENNReal.ofReal δ := by
  obtain ⟨s, f, y₀, y₁, h₀, h₁, hne⟩ := hg
  let e := (Fintype.equivFin (ZMod p × Bool → Fin s)).symm
  exact ⟨_, update f e (shift p), read e (0, false) (0, true), load e y₀ y₁,
    fun _ hδ => cyclic_word h₀ h₁ hne e _ hδ⟩

end Gacs.Registers

namespace Gacs

open Registers

/-- One copy follows the first trajectory. The second follows the first or the second
according to the stored bit. Their inequality is a time-independent local field. -/
theorem Gacs1986Theorem.remembers (hg : Gacs1986Theorem) : GacsTheorem := by
  obtain ⟨s, f, y₀, y₁, h₀, h₁, hne⟩ := hg
  let m := Fintype.card (Bool → Fin s)
  let e : Fin m ≃ (Bool → Fin s) := (Fintype.equivFin _).symm
  obtain ⟨ρ, hρ, h⟩ := follow_stable (A := Fin m) (I := Bool) h₀ h₁ (1/8) (by norm_num)
  refine ⟨m, update f e 1, Registers.read e false true, ρ, hρ, ?_⟩
  intro b
  let y : History ℤ (Fin s) := if b then y₁ else y₀
  let ξ : ℤ → Fin m := fun x => e.symm fun j => if j then y 0 x else y₀ 0 x
  refine ⟨ξ, ?_⟩
  intro μ hμ hG hstart x t
  have hb := hG.productBounded
  have hleft := h e 1 false y₀ (.inl rfl) μ hμ (by
    filter_upwards [hstart] with η hη
    simp [hη, ξ]) hb t x
  have hright := h e 1 true y (by unfold y; split <;> simp) μ hμ (by
    filter_upwards [hstart] with η hη
    simp [hη, ξ]) hb t x
  simp only [follow, one_pow, Equiv.Perm.one_apply] at hleft hright
  let good := {η : History ℤ (Fin m) | Registers.read e false true (η t x) = b}
  have hbad : μ goodᶜ ≤ ENNReal.ofReal (1/8) + ENNReal.ofReal (1/8) := by
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hleft hright))
    intro η hη
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    apply hη
    change Registers.read e false true (η t x) = b
    rw [Registers.read, hn.1, hn.2]
    cases b <;> simp [y, hne]
  have htotal : (1 : ℝ≥0∞) ≤ μ good + μ goodᶜ := by
    simpa using (measure_union_le (μ := μ) good goodᶜ)
  change 2 / 3 < μ good
  by_contra! hlow
  have hle := htotal.trans (add_le_add hlow hbad)
  have hreal := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  norm_num at hreal

end Gacs
