module

public import Quench.Measurement.ProjectionTest
public import Quench.Protocol.Evolution

/-!
# Optimal finite measurements

The operational distance takes the supremum over all projections.
Diagonalizing the difference of the two states realizes this supremum
and identifies it with one half of the absolute spectral sum.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open Protocol Protocol.State Complex
open scoped InnerProductSpace

variable {J K H : Type*} [Fintype J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {P : H →ₗ[ℂ] H}
  (ρ σ : State J H) (e : OrthonormalBasis K ℂ H)

def distance :=
  sSup {x : ℝ | ∃ P : H →ₗ[ℂ] H, Test P ∧ x = ρ.expect P - σ.expect P}

theorem Test.lower (h : Test P) : ρ.expect P - σ.expect P ≤ distance ρ σ := by
  apply le_csSup _ (show ρ.expect P - σ.expect P ∈
    {x : ℝ | ∃ Q : H →ₗ[ℂ] H, Test Q ∧ x = ρ.expect Q - σ.expect Q} from ⟨P,h,rfl⟩)
  use 1
  rintro _ ⟨Q,hQ,rfl⟩
  exact (sub_le_self _ (hQ.nonnegative σ)).trans (hQ.le_one ρ)

theorem zero_test : Test (0 : H →ₗ[ℂ] H) := by
  constructor
  · intro x y
    simp
  · simp

theorem distance_nonneg : 0 ≤ distance ρ σ := by
  have he := (zero_test (H := H)).lower ρ σ
  simpa [State.expect, State.mean] using he

theorem distance_upper {d : ℝ}
    (h : ∀ P : H →ₗ[ℂ] H, Test P → ρ.expect P - σ.expect P ≤ d) :
    distance ρ σ ≤ d := by
  refine csSup_le ⟨_, 0, zero_test, rfl⟩ ?_
  rintro _ ⟨P,hP,rfl⟩
  exact h P hP

theorem distance_le_one : distance ρ σ ≤ 1 :=
  distance_upper ρ σ fun _ hp => (sub_le_self _ (hp.nonnegative σ)).trans (hp.le_one ρ)

def event (s : Finset K) : H →ₗ[ℂ] H := by
  classical
  exact spectralMap e (fun k => ((if k ∈ s then 1 else 0 : ℝ) : ℂ))

theorem event_test (s : Finset K) : Test (event e s) := by
  classical
  refine ⟨spectralMap_symmetric _ _, ?_⟩
  intro x
  unfold event
  rw [spectralMap_mul]
  congr 2
  ext k
  by_cases h : k ∈ s <;> simp [h]

theorem event_value (s : Finset K) : ρ.expect (event e s) = ∑ i ∈ s, ρ.diagonal (e i) := by
  classical
  unfold event
  rw [State.expect_of_form ρ (spectralMap_real _ _)]
  simp [ite_mul]

theorem outcome_sum : ∑ i, ρ.diagonal (e i) = 1 := by
  simp only [diagonal]
  rw [sum_comm]
  simp only [← mul_sum, e.sum_sq_norm_inner_right, ρ.basis.norm_eq_one, one_pow, mul_one,
    ρ.mass]

theorem Test.expansion (h : Test P) : ρ.expect P = ∑ i, ρ.diagonal (P (e i)) := by
  rw [h.mean]
  simp only [diagonal, h.symm _ _]
  rw [sum_comm (f := fun i j => ρ.weight j * ‖⟪e i, P (ρ.basis j)⟫_ℂ‖^2)]
  simp only [← mul_sum, e.sum_sq_norm_inner_right]

/-- A diagonalization of the difference of two density operators. -/
structure Spectrum (e : OrthonormalBasis K ℂ H) (w : K → ℝ) : Prop where
  diagonal : ∀ x, ρ.diagonal x - σ.diagonal x = spectralForm e w x

variable {ρ σ e} {w : K → ℝ}

theorem Spectrum.eigen (h : Spectrum ρ σ e w) (i : K) :
    ρ.diagonal (e i) - σ.diagonal (e i) = w i := by
  classical
  rw [h.diagonal, spectralForm, Fintype.sum_eq_single i]
  · simp
  intro k hk
  simp [e.inner_eq_ite, Ne.symm hk]

theorem Spectrum.zero (h : Spectrum ρ σ e w) : ∑ i, w i = 0 := by
  simp only [← h.eigen, sum_sub_distrib, outcome_sum, sub_self]

theorem Spectrum.cost (h : Spectrum ρ σ e w) (hp : Test P) :
    ρ.expect P - σ.expect P = ∑ i, w i * ‖P (e i)‖^2 := by
  rw [hp.expansion ρ e, hp.expansion σ e, ← sum_sub_distrib]
  simp only [h.diagonal, spectralForm, hp.symm _ _]
  rw [sum_comm]
  simp only [← mul_sum, e.sum_sq_norm_inner_right]

theorem positive_part (f : K → ℝ) (h : ∑ i, f i = 0) :
    ∑ i ∈ univ.filter (fun i => 0 < f i), f i = (∑ i, |f i|)/2 := by
  have he (i : K) : 2 * (if 0 < f i then f i else 0) = |f i| + f i := by
    split_ifs with hi
    · rw [abs_of_pos hi]; ring
    · rw [abs_of_nonpos (le_of_not_gt hi)]; ring
  rw [sum_filter, eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm, mul_sum]
  simp only [he, sum_add_distrib, h, add_zero]

theorem Spectrum.trace (h : Spectrum ρ σ e w) :
    distance ρ σ = (∑ i, |w i|)/2 := by
  rw [← positive_part w h.zero]
  apply le_antisymm
  · apply distance_upper
    intro P hp
    rw [h.cost hp, sum_filter]
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · exact mul_le_of_le_one_right hi.le (pow_le_one₀ (norm_nonneg _)
        ((hp.contraction _).trans_eq (e.norm_eq_one _)))
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  · have he := (event_test e (univ.filter fun i => 0 < w i)).lower ρ σ
    rwa [event_value, event_value, ← sum_sub_distrib,
      sum_congr rfl (fun i _ => h.eigen i)] at he

theorem spectrum_exists [FiniteDimensional ℂ H] (ρ σ : State J H) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) (w : Fin (Module.finrank ℂ H) → ℝ),
       Spectrum ρ σ b w := by
  obtain ⟨b,v,h⟩ := symmetric_form ((spectralMap_symmetric ρ.basis ρ.weight).sub
    (spectralMap_symmetric σ.basis σ.weight))
  refine ⟨b,v,⟨fun x => Complex.ofReal_injective ?_⟩⟩
  specialize h x
  rw [LinearMap.sub_apply, inner_sub_right, spectralMap_real, spectralMap_real] at h
  rw [ofReal_sub]
  exact h


theorem entropy_upper (hρ : ρ.Faithful) (hσ : σ.Faithful) :
    distance ρ σ ≤ Real.sqrt (2 * (ρ.relative σ + σ.relative ρ)) := by
  apply distance_upper
  intro P hP
  exact (le_abs_self _).trans (Real.le_sqrt_of_sq_le (hP.gap hρ hσ))

theorem comparison_error {τ : State J H}
    (hτ : τ.Faithful) (hσ : σ.Faithful)
    (hc : ∀ P : H →ₗ[ℂ] H, Test P → |τ.expect P - ρ.expect P| ≤ 1/4) :
    (1/16) * Real.exp (-(33 + 32 * τ.relative σ)) ≤ 1 - distance ρ σ := by
  rw [le_sub_comm]
  apply distance_upper
  intro P hp
  linarith [hp.total_error hσ hτ (hc P hp)]

theorem entropy_error (hρ : ρ.Faithful) (hσ : σ.Faithful) :
    (1/16) * Real.exp (-(33 + 32 * ρ.relative σ)) ≤ 1 - distance ρ σ :=
  comparison_error hρ hσ (by intro _ _; simp)

theorem diagonal_distance (ρ σ : State J H) (e : OrthonormalBasis K ℂ H) :
    (∑ i, |ρ.diagonal (e i) - σ.diagonal (e i)|)/2 ≤ distance ρ σ := by
  let f i := ρ.diagonal (e i) - σ.diagonal (e i)
  have hf : ∑ i, f i = 0 := by simp [f, sum_sub_distrib, outcome_sum]
  have he := (event_test e (univ.filter fun i => 0 < f i)).lower ρ σ
  rw [event_value, event_value, ← sum_sub_distrib] at he
  exact (positive_part f hf).symm.le.trans he

end Quench.Discrimination
end
