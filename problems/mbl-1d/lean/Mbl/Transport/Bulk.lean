module

public import Mbl.Transport.Displacement

/-!
# The uniform current and the mean square displacement per site

For unit lattice spacing the position profile has gradient −1 on
every bond. The sign disappears in the current autocorrelation.
Both the spatial moment and the regularized response are divided
by the number of sites, which exceeds the number of bonds by one.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace Mbl.Transport

open Mbl.Limits Memory

variable {n : ℕ}

theorem position_derivative {A : Type*} [CStarAlgebra A]
    {H : A} {q : Fin (n+1) → A} (hH : IsSelfAdjoint H) (ht : Commute H (∑ i, q i)) :
    HasDerivAt (orbit H (profile q (position n))) (-(∑ i, bondCurrent H q i)) 0 := by
  simpa only [orbit_zero, gradient_position, current, neg_one_smul, sum_neg_distrib] using
    profile_derivative hH ht (position n) 0

lemma position_weight (n : ℕ) :
    (∑ i, ‖gradient (position n) i‖^2) = (n : ℝ) := by simp [gradient_position]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {Q : Fin (n+1) → E} {j : E} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {η C δ : ℝ}

def meanSquaredDisplacement (Q : Fin (n+1) → E) (U : E ≃ₗᵢ[ℂ] E) :=
  (∑ i, ∑ k, ((i.val : ℝ) - k.val)^2 * (⟪Q i, U (Q k) - Q k⟫_ℂ).re) / (n+1 : ℝ)

lemma regularized_neg (D : Dynamics E) (j : E) (η : ℝ) :
    regularized D (-j) η = regularized D j η := by
  simp only [regularized, map_neg, inner_neg_left, inner_neg_right, neg_neg]

private lemma per_site {x B : ℝ} (hB : 0 ≤ B) (h : x ≤ B * n) : x/(n+1:ℝ) ≤ B := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem msd_bound {U : E ≃ₗᵢ[ℂ] E} {B : ℝ} (ht : U (∑ i, Q i) = ∑ i, Q i)
    (hB : 0 ≤ B)
    (h : ‖U (profile Q (position n)) - profile Q (position n)‖^2 ≤
      B * ∑ i, ‖gradient (position n) i‖^2) :
    0 ≤ meanSquaredDisplacement Q U ∧ meanSquaredDisplacement Q U ≤ B := by
  rw [meanSquaredDisplacement, ← msd ht]
  rw [position_weight] at h
  exact ⟨by positivity, per_site hB h⟩

/-- The same uniform motion bound controls charge spreading and
the response of the full current per site. The density law is
allowed to have arbitrary total mass. -/
theorem bulk (ht : ∀ t, D.U t (∑ i, Q i) = ∑ i, Q i)
    (hlaw : ∀ t, ⟪profile Q (position n), D.U t (profile Q (position n))⟫_ℂ = charFun μ t)
    (hj : HasDerivAt (fun t => D.U t (profile Q (position n))) (-j) 0)
    (hflow : ∀ t : ℝ, 0 ≤ t → ‖D.U t (profile Q (position n)) - profile Q (position n)‖^2 ≤
      C * (1+t)^(2*δ) * ∑ i, ‖gradient (position n) i‖^2)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ < 1/2) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ meanSquaredDisplacement Q (D.U t) ∧
      meanSquaredDisplacement Q (D.U t) ≤ C*(1+t)^(2*δ)) ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → 0 ≤ regularized D j η / (n+1:ℝ) ∧
      regularized D j η / (n+1:ℝ) ≤ 4*C*η^(1-2*δ)) ∧
    Tendsto (fun η => regularized D j η / (n+1:ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hr (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1) :
      0 ≤ regularized D j η / (n+1:ℝ) ∧ regularized D j η / (n+1:ℝ) ≤ 4*C*η^(1-2*δ) := by
    have hh := integrated_current hlaw hj hflow hδ hδ' hη hη'
    rw [regularized_neg, position_weight] at hh
    exact ⟨div_nonneg hh.1 (by positivity), per_site (by positivity) hh.2.1⟩
  refine ⟨fun t h => msd_bound (ht t) (by positivity) (hflow t h),hr,?_⟩
  have hh : Tendsto (fun η : ℝ => 4*C*η^(1-2*δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_one] using response_majorant C 1 hδ'
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
    exact (hr η hη.1 hη.2).1
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
  exact (hr η hη.1 hη.2).2

end Mbl.Transport
