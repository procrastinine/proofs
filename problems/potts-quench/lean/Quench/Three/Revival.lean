module

public import Quench.Three.Characters.Match
public import Quench.Potts.Marks.Matrix
public import Quench.Kubo.Evolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Return of every low-energy state of the critical three-colour ring

Measure time in units of the ring length divided by the velocity. The
phase above the vacuum tends to one at time fifteen on every bounded
window. An energy expectation bound then suffices for a vector estimate.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Revival

open Real Matrix Spectral Modular
open scoped Classical

variable {n : ℕ} {ε D : ℝ}
local notation "X" => (Fin n → Colour)

def scaled (L : RowLine Colour (finRotate n)) : ℝ :=
  n * L.gap (ringVacuum Colour n) ell

theorem scaled_nonneg (L : RowLine Colour (finRotate n)) : 0 ≤ scaled L :=
  mul_nonneg (Nat.cast_nonneg n) (L.gap_nonneg _ ell_pos.le ell_upper)

theorem energy_grid (D : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n), scaled L ≤ D →
      ∃ k : ℤ, |15 * scaled L - k * (2 * π)| ≤ ε := by
  filter_upwards [uniform_site (D + ε + 2*π) (show 0 < ε / 30 by positivity),
    vacuum_limit.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 30 by positivity))] with n hn hv
  rw [Real.dist_eq] at hv
  intro L hd
  have he : scaled L = n * L.rate normalization +
      -(n:ℝ) * (ringVacuum Colour n).line.rate normalization := by
    rw [scaled, L.gap_eq _ normalization, mul_sub, neg_mul, sub_eq_add_neg]
  obtain ⟨a,ha,_⟩ := hn L (by linarith [(abs_lt.mp hv).1,pi_pos])
  refine ⟨a.height / 2 + 1,?_⟩
  have ha' : a.height = 2 * (a.height / 2) := by unfold Label.height; omega
  have hr : 15 * a.rate = ↑(a.height / 2 : ℤ) * (2 * π) := by
    rw [Label.rate]
    nth_rw 1 [ha']
    push_cast
    ring
  rw [Int.cast_add, Int.cast_one]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hv₁,hv₂⟩ := abs_lt.mp hv
  rw [abs_le]
  constructor <;> linarith

theorem phase_return (D : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n), scaled L ≤ D →
      ‖Complex.exp (-Complex.I * (15 * scaled L)) - 1‖ ≤ ε := by
  filter_upwards [energy_grid D hε] with n hn
  intro L hL
  obtain ⟨k,hk⟩ := hn L hL
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(15 * scaled L - k * (2 * π)))
  rw [Real.norm_eq_abs,abs_neg] at h
  refine le_trans (le_of_eq ?_) (h.trans hk)
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k,?_⟩
  push_cast
  ring


def returnTime (n : ℕ) := 15 * (n:ℝ) / velocity ell
def groundPhase (n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * returnTime n * (ringVacuum Colour n).energy)

theorem relative (L : RowLine Colour (finRotate n)) :
    ‖Complex.exp (-Complex.I * returnTime n * L.energy) - groundPhase n‖ =
    ‖Complex.exp (-Complex.I * (15 * scaled L)) - 1‖ := by
  have hp : ‖groundPhase n‖ = 1 := by
    simp [groundPhase, Complex.norm_exp]
  have he : Complex.exp (-Complex.I * returnTime n * L.energy) =
      Complex.exp (-Complex.I * (15 * scaled L)) * groundPhase n := by
    rw [groundPhase, ← Complex.exp_add]
    congr 1
    unfold scaled RowLine.gap returnTime
    push_cast
    ring
  rw [he,← sub_one_mul, norm_mul, hp, mul_one]

theorem all_phases (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n),
      ‖Complex.exp (-Complex.I * returnTime n * L.energy) - groundPhase n‖^2 ≤
        ε * (1 + scaled L) := by
  filter_upwards [phase_return (4 / ε) (Real.sqrt_pos.mpr hε)] with n hn
  intro L
  rw [relative]
  by_cases h : scaled L ≤ 4 / ε
  · have he := pow_le_pow_left₀ (norm_nonneg _) (hn L h) 2
    rw [Real.sq_sqrt hε.le] at he
    exact he.trans (le_mul_of_one_le_right hε.le (le_add_of_nonneg_right (scaled_nonneg _)))
  have ht : 4 < scaled L * ε := (div_lt_iff₀ hε).mp (lt_of_not_ge h)
  have hc : ‖Complex.exp (-Complex.I * (15 * scaled L)) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp [Complex.norm_exp]
    norm_num
  exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans (by linarith)

variable {S : RowSpectrum Colour n}

theorem coefficient (h : S.Orthonormal) (M : Matrix X X ℂ) (d : X → ℂ)
    (he : ∀ i, M *ᵥ (S.line i).v = d i • (S.line i).v) (ψ : X → ℂ) (i : X) :
    star (S.line i).v ⬝ᵥ (M *ᵥ ψ) = d i * (star (S.line i).v ⬝ᵥ ψ) := by
  conv_lhs => rhs; rhs; rw [← h.resolve ψ]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, he, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, h i]
  simp [mul_ite, mul_comm]

theorem energy_mean (h : S.Orthonormal) (ψ : X → ℂ) :
    ∑ i, scaled (S.line i) * ‖star (S.line i).v ⬝ᵥ ψ‖^2 =
      (n:ℝ) / velocity ell *
      ((star ψ ⬝ᵥ ((H (finRotate n)).map Complex.ofReal *ᵥ ψ)).re -
       (ringVacuum Colour n).energy * (∑ j, ‖ψ j‖^2)) := by
  have he : (star ψ ⬝ᵥ ((H (finRotate n)).map Complex.ofReal *ᵥ ψ)).re =
      ∑ i, (S.line i).energy * ‖star (S.line i).v ⬝ᵥ ψ‖^2 := by
    conv_lhs => arg 1; lhs; rw [← h.resolve ψ]
    simp only [star_sum,star_smul,sum_dotProduct,smul_dotProduct,smul_eq_mul,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [coefficient h _ (fun i => ((S.line i).energy:ℂ)) (fun i => (S.line i).H_action),
      mul_comm, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he,← h.parseval, Finset.mul_sum,← sum_sub_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  unfold scaled RowLine.gap
  ring

/-- Convergence is uniform over normalized states whose mean energy above the
minimum is at most a fixed multiple of the inverse circumference. -/
theorem state_return (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ψ : (Fin n → Colour) → ℂ, (∑ j, ‖ψ j‖^2) = 1 →
      (n:ℝ) / velocity ell *
        ((star ψ ⬝ᵥ ((H (finRotate n)).map Complex.ofReal *ᵥ ψ)).re -
        (ringVacuum Colour n).energy) ≤ D →
      ∑ j, ‖(Kubo.unitary Colour n (returnTime n) *ᵥ ψ) j - groundPhase n * ψ j‖^2 < ε := by
  let δ := ε / (2 * (1 + D))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [all_phases hδ] with m hm
  intro ψ hψ hE
  obtain ⟨S, hs, _⟩ := RowSpectrum.exists_orthonormal Colour m (finRotate 3)
  let u := Kubo.unitary Colour m (returnTime m) *ᵥ ψ - groundPhase m • ψ
  let w (i) := ‖star (S.line i).v ⬝ᵥ ψ‖^2
  have hμ : ∑ i, scaled (S.line i) * w i ≤ D := by
    unfold w
    rw [energy_mean hs,hψ,mul_one]
    exact hE
  have hw : ∑ i, w i = 1 := (hs.parseval ψ).trans hψ
  change ∑ j, ‖u j‖^2 < ε
  rw [← hs.parseval]
  calc
    _ ≤ ∑ i, δ * (w i + scaled (S.line i) * w i) := by
      refine sum_le_sum fun i _ => ?_
      rw [show u = _ from rfl, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        coefficient hs _ _ (fun i => Kubo.unitary_action (S.line i) (returnTime m)),
        ← sub_mul, norm_mul, mul_pow]
      refine (mul_le_mul_of_nonneg_right (hm (S.line i)) (sq_nonneg _)).trans_eq ?_
      unfold w
      ring
    _ = δ * (1 + ∑ i, scaled (S.line i) * w i) := by
      rw [← Finset.mul_sum, sum_add_distrib, hw]
    _ ≤ δ * (1 + D) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε / 2 := by
      unfold δ
      have : 0 < 1 + D := by linarith
      field_simp
    _ < ε := by linarith
end Quench.Potts.Three.Revival
end
