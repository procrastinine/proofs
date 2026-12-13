module

public import Mbl.Localization.Entanglement.Front

/-!
# The low-entropy fraction on an infinite chain

Pointwise convergence at each fixed time suffices to pass a finite
window estimate to the limiting state. Each volume may have its own
exceptional time set. Even local uniform convergence in time is
unnecessary for this step.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Filter MeasureTheory Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    [(atTop : Filter J).IsCountablyGenerated] {T K : ℝ}

/-- Events persisting in all sufficiently large volumes inherit any
eventual uniform bound on the finite-window fraction. -/
lemma time_fraction_persistent {F : J → Set ℝ} {A : Set ℝ} (hT : 0 < T)
    (h : ∀ t ∈ A, ∀ᶠ j in atTop, t ∈ F j)
    (hb : ∀ᶠ j in atTop, timeFraction (F j) T ≤ K) : timeFraction A T ≤ K := by
  let G := fun j => {t | ∀ k ≥ j, t ∈ F k} ∩ Set.Icc 0 T
  have hg : Monotone G := fun _ _ hij _ ht =>
    ⟨fun k hk => ht.1 k (hij.trans hk),ht.2⟩
  have hs : A ∩ Set.Icc 0 T ⊆ ⋃ j, G j := by
    intro t ht
    obtain ⟨j,hj⟩ := eventually_atTop.1 (h t ht.1)
    exact Set.mem_iUnion.mpr ⟨j,hj,ht.2⟩
  have hvol (j : J) : volume (G j) ≤ ENNReal.ofReal (T*K) := by
    obtain ⟨k,hk,hjk⟩ := (hb.and (eventually_ge_atTop j)).exists
    have hsub : G j ⊆ F k ∩ Set.Icc 0 T := fun _ ht => ⟨ht.1 k hjk,ht.2⟩
    have hne : volume (F k ∩ Set.Icc 0 T) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono Set.inter_subset_right)
    rw [timeFraction, inv_mul_le_iff₀ hT] at hk
    exact (measure_mono hsub).trans ((ofReal_measureReal hne).symm.le.trans
      (ENNReal.ofReal_le_ofReal hk))
  have hn : 0 ≤ T*K := by
    obtain ⟨j,hj⟩ := hb.exists
    rw [timeFraction, inv_mul_le_iff₀ hT] at hj
    exact measureReal_nonneg.trans hj
  rw [timeFraction, inv_mul_le_iff₀ hT, measureReal_def]
  have hh := (measure_mono (μ := volume) hs).trans
    ((hg.measure_iUnion).le.trans (iSup_le hvol))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hn)

variable {A D : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    [∀ j, DecidableEq (D j)]
    {Y : ∀ j, ℝ → Matrix (A j) (D j) ℂ}

/-- A fourth moment uniform over all sufficiently large intervals passes
to a lower-tail estimate for entropy in the thermodynamic limit. -/
theorem infinite_fraction (hT : 0 < T) (hy : ∀ j, Continuous (Y j))
    (hu : ∀ j t, frobSq (Y j t) = 1)
    (hb : ∀ᶠ j in atTop, mean (fun t => ‖Y j t‖^4) T ≤ K)
    {η : ℝ → ℝ} (hη : ∀ t, Tendsto (fun j => minEntropy (Y j t)) atTop (𝓝 (η t)))
    (s : ℝ) : timeFraction {t | η t < s} T ≤ Real.exp (2*s)*K := by
  refine time_fraction_persistent (F := fun j => {t | minEntropy (Y j t) < s}) hT
    (fun t ht => (hη t).eventually (gt_mem_nhds ht)) ?_
  filter_upwards [hb] with j hj
  exact (fraction_minEntropy (hy j) (hu j) hT s).trans
    (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)

end Mbl.Localization.Entanglement
