module

public import Quench.Massive.Harmonic
public import Quench.Massive.Series

/-!
# Collecting the Laurent series in the variable of the integrated density
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

def profile (r : ℝ) (z : ℂ) :=
  (1+(r:ℂ)*harmonic 1 z)^(1/2:ℂ) * (1+(r:ℂ)*harmonic 1 (-z))^(1/2:ℂ)

def disk (r : ℝ) (z : ℂ) :=
  ‖(r:ℂ)*harmonic 1 z‖ < 1 ∧ ‖(r:ℂ)*harmonic 1 (-z)‖ < 1

theorem disk_of_height (hr : 0 < r) (hz : r * exp (2*π*|z.im|) < 1) :
    disk r z := by
  unfold disk
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,harmonic_norm,
    Int.cast_one,Complex.neg_im]
  constructor <;> apply lt_of_le_of_lt _ hz <;> apply mul_le_mul_of_nonneg_left _ hr.le <;>
    apply Real.exp_le_exp.mpr <;>
    nlinarith [pi_pos,le_abs_self z.im,neg_le_abs z.im]

private def diagonal : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2,(-p.1).toNat + p.2)
  invFun p := ((p.1:ℤ) - p.2,min p.1 p.2)
  left_inv p := by ext <;> simp; omega
  right_inv p := by ext <;> simp; omega

def piece (r : ℝ) (z : ℂ) (j : ℕ) := (bin j:ℂ) * ((r:ℂ) * harmonic 1 z)^j

private theorem diagonal_pos (r : ℝ) (z : ℂ) (n j : ℕ) :
    piece r z (n+j) * piece r (-z) j =
      (r:ℂ)^n * harmonic n z * ↑(bin (n+j) * bin j * (r^2)^j) := by
  have he : harmonic 1 z ^ j * harmonic 1 (-z) ^ j = 1 := by
    rw [← mul_pow,harmonic_mul,one_pow]
  rw [piece,piece,pow_add,mul_pow,mul_pow,mul_pow,harmonic_pos]
  push_cast
  linear_combination ((r:ℂ)^n * harmonic 1 z ^ n * (bin (n+j):ℂ) * (bin j:ℂ) *
    ((r:ℂ)^2)^j) * he

private theorem diagonal_eq (r : ℝ) (z : ℂ) (k : ℤ) (j : ℕ) :
    piece r z (diagonal (k,j)).1 * piece r (-z) (diagonal (k,j)).2 =
      ((r:ℂ)^k.natAbs * harmonic k z) * ↑(bin (k.natAbs+j) * bin j * (r^2)^j) := by
  by_cases h : 0 ≤ k
  · lift k to ℕ using h
    simpa [diagonal] using diagonal_pos r z k j
  obtain ⟨n,hn⟩ : ∃ n : ℕ, k = -(n:ℤ) := ⟨(-k).toNat,by omega⟩
  subst k
  rw [harmonic_neg,mul_comm (piece _ _ _)]
  simpa [diagonal] using diagonal_pos r (-z) n j

/-- The same coefficients apply on every interior horizontal line. -/
theorem profile_expansion (hr : 0 < r) (hr' : r < 1) (hz : disk r z) :
    HasSum (fun m : ℤ => (profileCoeff r m.natAbs:ℂ) * harmonic m z) (profile r z) := by
  have h₁ := bin_complex hz.1
  have h₂ := bin_complex hz.2
  have h : HasSum (fun p : ℕ × ℕ => piece r z p.1 * piece r (-z) p.2) (profile r z) :=
    h₁.mul h₂ (summable_mul_of_summable_norm h₁.summable.norm h₂.summable.norm)
  apply (diagonal.hasSum_iff.mpr h).prod_fiberwise
  intro k
  have hc : HasSum (fun j => (↑(bin (k.natAbs+j) * bin j * (r^2)^j):ℂ))
      (corr r k.natAbs:ℂ) := Complex.ofRealCLM.hasSum (corr_sum hr hr' _)
  rw [profileCoeff,Complex.ofReal_mul,Complex.ofReal_pow,mul_right_comm]
  apply (hc.mul_left _).congr_fun
  intro j
  exact diagonal_eq r z k j

end Quench.Bethe.Massive
end
