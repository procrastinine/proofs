module

public import Quench.Kubo.PhysicalError
public import Quench.Three.Moments.Moment
public import Quench.Three.Spin.Exponential

/-!
# From one marked colour to a basis of local spin fields
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

def axisSpin (a b : Colour) := (3 / √2) * (δ a b - 1/3)

theorem axis_spin (a : Colour) :
    axisSpin a = standard ∘ (Equiv.swap 0 a).symm := by
  ext c
  have h : (Equiv.swap 0 a).symm c = 0 ↔ c = a := by rw [Equiv.symm_apply_eq,Equiv.swap_apply_left]
  simp only [Function.comp_apply,axisSpin,standard,spinMark,δ,h,eq_comm]

theorem axis_decompose (hf : ∑ a, f a = 0) (d : Colour) :
    (∑ a, (√2 / 3 * f a) * axisSpin a d) = f d := by
  have he (a : Colour) : √2 / 3 * f a * axisSpin a d =
      f a * δ a d - f a / 3 := by
    rw [axisSpin]
    field_simp
  simp only [he,sum_sub_distrib,← sum_div,hf,zero_div,sub_zero,δ,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true]

theorem axis_site (hf : ∑ a, f a = 0) (j : Fin n) :
    (∑ a, (√2 / 3 * f a) • Twist.site j (axisSpin a)) = Twist.site j f := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [Twist.site,Matrix.sum_apply,axis_decompose hf]
  simp [Twist.site,Matrix.sum_apply,h]

def squareAmplitude (N : ℕ) := √(meanSpin normalization standard N)

theorem squareAmplitude_pos (hn : 0 < N) : 0 < squareAmplitude N :=
  sqrt_pos.mpr (full_positive standard_centred standard_unit N hn)

/-- The reference partition bound for each colour direction. -/
def AxisBounded (n : ℕ) (β b M R : ℝ) :=
  ∀ (j : Fin n) (a : Colour),
    BoundedTilt (M * trace (heatMatrix Colour n β)) (exponent Colour n β)
      (b⁻¹ • Kubo.embed (Fin n → Colour) (Twist.site j (axisSpin a))) R

theorem axis_bound (h : PointExponential standard) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧
    ∀ᶠ N : ℕ in atTop, ∀ β : ℝ, |velocity ell*β-N| ≤ 1 → ∀ n : ℕ, N ≤ n →
      AxisBounded n β (squareAmplitude N) M R := by
  obtain ⟨R,M,hR,hM,h⟩ := h
  refine ⟨R,M,hR,hM,?_⟩
  filter_upwards [h] with N hN
  intro β hβ n hn j a
  have hs : (Kubo.embed (Fin n → Colour) (Twist.site j (axisSpin a))).IsHermitian := by
    rw [IsHermitian]
    ext x y
    by_cases he : x = y <;> simp [Kubo.embed_apply,Twist.site,he,Ne.symm]
  have hs' := hs.smul (show IsSelfAdjoint (squareAmplitude N)⁻¹ by rfl)
  refine ⟨hs',fun y hy => ⟨(exponent_hermitian _ _ _).add (hs'.smul (by rfl)),?_⟩⟩
  have hh := hN β hβ n hn j y hy
  rw [← reindex_trace (Twist.global (Fin n) (Equiv.swap 0 a)),reindex_exp,map_add,
    map_smul,map_sub,map_smul,map_one,colour_H,map_smul,colour_site,← axis_spin] at hh
  rw [exponent,smul_smul,← map_smul,← map_add,← embed_exp,embed_trace,Complex.ofReal_re,
    ← div_eq_mul_inv]
  exact hh

end Quench.Potts.Three.Magnetic
end
