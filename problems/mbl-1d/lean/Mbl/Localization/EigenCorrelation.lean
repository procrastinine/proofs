module

public import Mbl.Localization.AllStates
public import Mbl.Localization.Wick

/-!
# Connected spin correlations in every eigenstate

For a pair of distinct sites the occupied projection has a kernel K.
The connected spin correlation equals −4K². Because the complementary
projection has the opposite entry, twice the absolute kernel is bounded
by the one-particle eigenfunction correlator. The spatial decay exponent
is therefore doubled, with no loss in the probability estimate.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Probability
open scoped ENNReal Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℝ}
    {p : I → ℤ} {hp : Function.Injective p} {U : Modes H}

namespace Modes

/-- The one-particle density matrix of a chosen occupation string. -/
def densityEntry (U : Modes H) (x : Bits I) (i j : I) :=
  CAR.kernel x (fun a => U.entry a i) (fun a => U.entry a j)

theorem density_bound (U : Modes H) (x : Bits I) {i j : I} (hij : i ≠ j) :
    |2 * U.densityEntry x i j| ≤ U.overlap i j := by
  have he : ∑ a, U.entry a i * U.entry a j = 0 := by simpa [hij] using U.complete i j
  rw [← sub_zero (2 * U.densityEntry x i j), ← he,
    densityEntry, CAR.kernel_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun a _ => ?_
  cases h : x a <;> simp [two_mul, abs_mul]

end Modes

namespace Spin

/-- The connected correlation is exactly a negative square. -/
theorem Labeled.connected_eq {v : State (exchange H)} {c : Bits I}
    (h : Labeled hp U v c) {i j : I} (hij : i ≠ j) :
    connected v.vec (siteZ i) (siteZ j) =
      -(((2 * U.densityEntry (c ∘ U.assignment.symm) i j : ℝ) : ℂ) ^ 2) := by
  let F := fermions hp
  let u (k : I) := fun a => U.entry a k
  have he (k : I) : siteZ k = charge ((F.rotate U).wave (u k)) :=
    (fermion_charge hp k).symm.trans (congrArg charge (F.inverse U k).symm)
  have ho : u j ⬝ᵥ u i = 0 := by simpa [u, dotProduct, hij.symm] using U.complete j i
  rw [he, he j, CAR.connected_charge v.unit, h.filled.covariance _ _ ho]
  simp only [Modes.densityEntry, u, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Every normalized eigenvector obeys the squared spatial bound. -/
theorem Marked.connected_bound (h : Marked (exchange H)) (hp : Function.Injective p)
    (ha : PathMatrix p H) (U : Modes H) (v : State (exchange H)) {i j : I} (hij : i ≠ j) :
    ‖connected v.vec (siteZ i) (siteZ j)‖ ≤ U.overlap i j ^ 2 := by
  obtain ⟨c, hc, _⟩ := h.labeled (diagonalizer_spec hp ha U) v
  rw [hc.connected_eq hij, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (U.density_bound _ hij) _

end Spin

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {x : ℤ → ℝ} {i k : ℤ} {M ρ β s ε g q : ℝ}
    {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

/-- Connected correlations are bounded by q² simultaneously in all
finite intervals containing the tested pair. -/
def Clusters (A : Matrix ℤ ℤ ℝ) (x : ℤ → ℝ) (i k : ℤ) (q : ℝ) : Prop :=
  ∀ a b : ℤ, ∀ u v : Finset.Icc a b, (u : ℤ) = i → (v : ℤ) = k →
    ∀ w : State (Spin.exchange (sampled A (Finset.Icc a b) x)),
      ‖connected w.vec (siteZ u) (siteZ v)‖ ≤ q ^ 2

theorem AllMarked.clusters (h : AllMarked A x) (ha : Background A g)
    (hik : i ≠ k) (hl : AllIntervals A x i k q) : Clusters A x i k q := by
  intro a b u v hu hv w
  let U := basis ha.hermitian x (Finset.Icc a b)
  have huv : u ≠ v := by rintro rfl; exact hik (hu.symm.trans hv)
  exact ((h _).connected_bound (sites _).injective
    (Spin.path_diagonal (ha.path_slice _) _) U w huv).trans
    (pow_le_pow_left₀ (U.overlap_nonneg _ _) (hl a b u v hu hv U) 2)

/-- Uniform clustering of all eigenstates with twice the one-particle
spatial exponent, including the exact exceptional probability. -/
theorem eigenstate_clustering (ha : Background A g) (hik : i < k)
    (hμ : ∀ j, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hm : ∀ᵐ x ∂μ, BoundedNear A x i k M) :
    μ {x | ¬ Clusters A x i k ((g ^ (1 - ε)) ^ span i k)} ≤
      ENNReal.ofReal ((g ^ (ε * s * β / 32)) ^ span i k) := by
  have hz : powerLaw ρ β 0 = 0 := by
    simp [powerLaw, Real.zero_rpow (hs.trans hsβ).ne']
  refine (measure_mono_ae ?_).trans (sharp_intervals ha hik (fun i _ => hμ i)
    hρ hs hsβ hβ hM hg hε hw)
  filter_upwards [hm, all_marked ha hμ hz] with y hy h hn
  exact ⟨hy, fun hl => hn (AllMarked.clusters h ha hik.ne hl)⟩

end Extension

end Mbl.Localization
