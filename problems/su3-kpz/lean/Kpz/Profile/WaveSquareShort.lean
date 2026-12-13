import Kpz.Profile.WaveSquareRailChange

/-!
# A uniform Taylor bound for a rescaled edge

The horizontal and reflected vertical evaluations have the same linear
coefficient. On a fixed spectral disk the operator norm of the remainder
is controlled by a single unit-time random variable with all moments.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement

open Square Square.Disk Square.Disk.Table

variable {n : ℕ}

private lemma matrix_unit_bound (i j : Fin n) :
    ‖Matrix.single i j (1:ℂ)‖ ≤ 1 := by
  have hh (x : Fin n) := CStarRing.norm_star_mul_self (x := Matrix.single x j (1:ℂ))
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_single_same, one_mul] at hh
  have h : ‖Matrix.single j j (1:ℂ)‖ ≤ 1 := by
    nlinarith only [hh j, sq_nonneg (‖Matrix.single j j (1:ℂ)‖-1/2)]
  nlinarith only [h,hh i,sq_nonneg (‖Matrix.single i j (1:ℂ)‖-1)]

lemma operator_bound {A : Operator n} {M : ℝ} (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A‖ ≤ (n:ℝ)^2*M := by
  have he : A = ∑ i, ∑ j, (A i j) • Matrix.single i j (1:ℂ) := by
    simp_rw [Matrix.smul_single,smul_eq_mul,mul_one]
    exact matrix_eq_sum_single _
  calc
    ‖A‖ = ‖∑ i, ∑ j, (A i j) • Matrix.single i j (1:ℂ)‖ := congrArg _ he
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (matrix_unit_bound _ _)).trans (h _ _)
    _ = _ := by simp [sq,mul_assoc]

lemma rail_view (e : Bool) (X : Edge n) (r : ℝ) (z : ℂ) :
    rail e (stretch r X) z = view e X (if e then (r:ℂ)*(1+z) else -((r:ℂ)*(1+z))) := by
  cases e <;> simp [rail,view,stretch_value]
  congr 1
  ring

private lemma view_error {X : Edge n} (h : Ready X) (e : Bool)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (i j : Fin n) :
    ‖view e X z i j - (1 : Operator n) i j - z*(if e then jet X i j else -(jet X i j))‖ ≤
      2*‖z‖^2*Table.size 0 X := by
  have hs := Table.size_pos 0 X
  have ha := h.expansion e i j (le_trans hz one_le_two)
  have hb : ‖z^2 * bend e X i j‖ ≤ ‖z‖^2 * Table.size 0 X := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (h.bend_bound e i j) (by positivity)
  have ht := (norm_add_le _ _).trans (add_le_add ha hb)
  rw [sub_add_cancel] at ht
  exact ht.trans (by linarith only
    [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz (show 2 ≤ 3 by decide)) hs])

lemma rail_error {X : Edge n} (h : Ready X) (e : Bool) {z : ℂ} {r : ℝ}
    (hr : ‖(r:ℂ)*(1+z)‖ ≤ 1) :
    ‖rail e (stretch r X) z - 1 - ((r:ℂ)*(1+z)) • jet X‖ ≤
      n^2*(2*‖(r:ℂ)*(1+z)‖^2*Table.size 0 X) := by
  refine operator_bound fun i j => ?_
  rw [rail_view,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  cases e
  · have hb : ‖-((r:ℂ)*(1+z))‖ ≤ 1 := by rwa [norm_neg]
    simpa using view_error h false hb i j
  · exact view_error h true hr i j

theorem short_cost (n : ℕ) [NeZero n] (e : Bool) {L : ℝ} (hl : 1 ≤ L) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {X : Edge n}, Ready X →
      ‖jet X‖ ≤ c * Table.size 0 X ∧ ∀ {z : ℂ} {r : ℝ},
      ‖z‖ ≤ 1000*L → 0 < r → r ≤ 1/(2000*L) →
        ‖rail e (stretch r X) z - 1 - ((r:ℂ)*(1+z)) • jet X‖ ≤
          r^2 * c * Table.size 0 X := by
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have ht : 1 ≤ 2*(2000*L)^2 := one_le_mul_of_one_le_of_one_le
    one_le_two (one_le_pow₀ (by linarith only [hl]))
  have he : (n:ℝ)^2 ≤ n^2*(2*(2000*L)^2) :=
    le_mul_of_one_le_right (sq_nonneg _) ht
  refine ⟨n^2*(2*(2000*L)^2), (one_le_pow₀ hn).trans he, ?_⟩
  intro X hX
  have hs := Table.size_pos 0 X
  refine ⟨(operator_bound hX.jet_bound).trans (mul_le_mul_of_nonneg_right he hs),?_⟩
  intro z r hz hr hr'
  have ha : ‖(r:ℂ)*(1+z)‖ ≤ r*(2000*L) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply le_trans (norm_add_le _ _)
    rw [norm_one]
    linarith only [hl,hz]
  have hb := ha.trans ((le_div_iff₀ (by positivity)).mp hr')
  refine (rail_error hX e hb).trans ?_
  rw [show r^2 * (n^2*(2*(2000*L)^2)) * Table.size 0 X =
    n^2 * (2*(r*(2000*L))^2*Table.size 0 X) by ring]
  gcongr

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement
