module

public import Quench.Potts.Pressure.RowPressure
public import Quench.Potts.RowAdjoint

/-!
# Positive vacuum and complex row eigenvalues

The positive vector of the real row defines one of the simultaneous
eigenlines used at complex weights. Positivity bounds the growth of
that eigenline in every complex direction by the real pressure.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Vacuum

open Matrix Real

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
variable [Nonempty C] {s : Equiv.Perm J} (Ω : Vacuum s C)
local notation "RM" => Matrix (J → C) (J → C) ℝ

omit [Nonempty C] in
theorem map_eigen {M : RM} {z : ℝ} (h : M *ᵥ Ω.x = z • Ω.x) :
    M.map Complex.ofReal *ᵥ (fun b => (Ω.x b : ℂ)) = (z : ℂ) • (fun b => (Ω.x b : ℂ)) := by
  funext i
  simpa [Matrix.mulVec, dotProduct, Complex.ofReal_sum] using congrArg Complex.ofReal (congrFun h i)

/-- Choose the Perron line in the complex transfer algebra. -/
def line : RowLine C s where
  v := fun b => (Ω.x b : ℂ)
  ne := by
    obtain ⟨b⟩ := (inferInstance : Nonempty (J → C))
    exact Function.ne_iff.mpr ⟨b, Complex.ofReal_ne_zero.mpr (Ω.pos b).ne'⟩
  eigen := fun r hr => ⟨(Ω.growth r : ℂ), by
    rw [transfer_ofReal]
    exact Ω.map_eigen (Ω.right hr.le)⟩

theorem line_growth {r : ℝ} (hr : 0 ≤ r) :
    Ω.line.value (transfer C s (r : ℂ)) = (Ω.growth r : ℂ) := by
  rw [transfer_ofReal]
  exact Ω.line.value_eq (Ω.map_eigen (Ω.right hr))

theorem line_energy : Ω.line.energy = Ω.energy := by
  unfold RowLine.energy
  rw [Ω.line.value_eq (Ω.map_eigen Ω.stationary), Complex.ofReal_re]

theorem line_shift : Ω.line.value ((shift s.symm).map Complex.ofReal) = 1 := by
  have h : Ω.line.value ((shift s).map Complex.ofReal) = 1 := by
    have he : shift s *ᵥ Ω.x = (1:ℝ) • Ω.x := by rw [one_smul, Ω.shift_invariant]
    rw [Ω.line.value_eq (Ω.map_eigen he), Complex.ofReal_one]
  have he := Ω.line.shift_inverse_value
  simpa [h] using he

omit [Nonempty C] [DecidableEq J] in
theorem transfer_le (s : Equiv.Perm J) (r : ℂ) (b a : J → C) :
    ‖transfer C s r b a‖ ≤ T s ‖r‖ b a := by
  unfold transfer T row
  rw [Matrix.of_apply, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul]
  have h (x y : C) : ‖(if x = y then 1 else 0 : ℂ)‖ = δ x y := by
    by_cases he : x = y <;> simp [δ,he]
  apply mul_le_mul (norm_add_le _ _ |>.trans (by rw [h])) _ (norm_nonneg _)
    (add_nonneg (δ_nonneg _ _) (norm_nonneg _))
  exact (norm_add_le _ _).trans (by rw [norm_one, norm_mul, h, norm_mul, Complex.norm_natCast]; rfl)

theorem line_norm (r : ℂ) :
    ‖Ω.line.value (transfer C s r)‖ ≤ Ω.growth ‖r‖ := by
  let b := Ω.line.pivot
  rw [RowLine.value, norm_div]
  change ‖∑ a, transfer C s r b a * (Ω.x a : ℂ)‖ / ‖(Ω.x b : ℂ)‖ ≤ _
  rw [Complex.norm_of_nonneg (Ω.pos b).le, div_le_iff₀ (Ω.pos b)]
  have he := congrFun (Ω.right (norm_nonneg r)) b
  change ∑ a, T s ‖r‖ b a * Ω.x a = Ω.growth ‖r‖ * Ω.x b at he
  rw [← he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul, Complex.norm_of_nonneg (Ω.pos a).le]
  exact mul_le_mul_of_nonneg_right (transfer_le _ _ _ _) (Ω.pos a).le

theorem line_bound (r : ℂ) :
    ‖Ω.line.value (transfer C s r)‖ ≤
      exp (cost C ‖r‖ * (2 * Fintype.card J - Ω.energy)) :=
  (Ω.line_norm r).trans ((log_le_iff_le_exp (Ω.growth_positive (norm_nonneg r))).mp
    (Ω.log_growth (norm_nonneg r)))

end Quench.Potts.Vacuum
end
