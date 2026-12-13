module

public import Quench.Three.Fusion.Far
public import Quench.Potts.RowImaginary
public import Quench.Potts.RowMomentum
public import Quench.Potts.RowBasis

/-!
# Charged and neutral lines on a three-state physical ring

First select the common basis in which the global colour cycle is
diagonal. Its eigenvalue is a cube root of unity. The limiting values
of the auxiliary rows distinguish the two charge sectors.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

variable {n : ℕ}

/-- A joint eigenline that also diagonalizes the global colour cycle. -/
structure Level (n : ℕ) extends RowLine Colour (finRotate n) where
  cycle : colourShift n 1 *ᵥ v = toRowLine.value (colourShift n 1) • v

theorem relabel_three (n : ℕ) :
    (relabel (Fin n) (finRotate 3)).map Complex.ofReal = colourShift n 1 := by
  ext b a
  simp [relabel, colourShift, Function.comp_def, finRotate_apply, apply_ite Complex.ofReal]

theorem level_basis (n : ℕ) :
    ∃ b : OrthonormalBasis (Configuration n) ℂ (EuclideanSpace ℂ (Configuration n)),
      ∀ k, ∃ L : Level n, L.v = (b k).ofLp := by
  obtain ⟨b, hb⟩ := row_basis (finRotate n) (finRotate 3)
  refine ⟨b, fun k => ?_⟩
  obtain ⟨L, hv, he⟩ := hb k
  rw [relabel_three] at he
  exact ⟨⟨L, he⟩, hv⟩

namespace Level

variable (L : Level n)

def charge : ℂ := L.value (colourShift n 1)

def Neutral : Prop := L.charge = 1

theorem charge_sq : colourShift n 2 *ᵥ L.v = L.charge^2 • L.v := by
  rw [← colourShift_sq, sq, ← Matrix.mulVec_mulVec, L.cycle, Matrix.mulVec_smul,
    L.cycle, smul_smul, charge, sq]

theorem charge_sq_value : L.value (colourShift n 2) = L.charge^2 :=
  L.value_eq L.charge_sq

theorem charge_cube : L.charge^3 = 1 := by
  have he : colourShift n 1 ^ 3 *ᵥ L.v = L.charge^3 • L.v := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, L.cycle, Matrix.mulVec_smul,
      colourShift_sq, L.charge_sq, smul_smul, pow_succ, mul_comm]
    rfl
  rw [← L.value_eq he, colourShift_cube, L.value_one]

theorem charged_sum (h : ¬ L.Neutral) : L.charge + L.charge^2 = -1 := by
  have hc : L.charge - 1 ≠ 0 := sub_ne_zero.mpr h
  have he := L.charge_cube
  apply mul_left_cancel₀ hc
  linear_combination he

def y (t : ℂ) := L.value (Y n t)
def z (t : ℂ) := L.value (Z n t)
def w (t : ℂ) := L.value (Wpair n t)

theorem y_action (t : ℂ) : Y n t *ᵥ L.v = L.y t • L.v := by
  rw [y, Y, L.value_eq (L.remainder_eigen _ _), L.remainder_eigen]

theorem z_action (t : ℂ) : Z n t *ᵥ L.v = L.z t • L.v :=
  L.y_action (t+3)

theorem first (hn : 0 < n) {t : ℂ} (ht : t.im ≠ 0) :
    L.y t = parityFactor n * Complex.tan (Real.pi * t/2) ^ (2*n) * L.z t := by
  rw [y, z, first_fusion hn ht, L.value_smul]

theorem second (hn : 0 < n) {t : ℂ} (ht : t.im ≠ 0) :
    L.z (t-1/2) * L.z (t+1/2) = 1 + L.w t := by
  rw [z, ← L.value_mul _ (L.z_action (t+1/2)), second_fusion hn ht,
    L.value_add, L.value_one]
  rfl

variable {A : Type*} {l : Filter A} {f : A → ℂ}

theorem z_limit (hn : 0 < n) (h : Tendsto (fun i => (f i).im) l atTop) :
    Tendsto (fun i => L.z (f i)) l (𝓝 (L.charge + L.charge^2)) := by
  rw [← L.charge_sq_value, charge, ← L.value_add]
  exact L.continuous_value.continuousAt.tendsto.comp (large_Z hn h)

theorem w_limit (hn : 0 < n) (h : Tendsto (fun i => (f i).im) l atTop) :
    Tendsto (fun i => L.w (f i)) l (𝓝 (1 + L.charge + L.charge^2)) := by
  rw [← L.charge_sq_value, charge, ← L.value_one, ← L.value_add, ← L.value_add]
  exact L.continuous_value.continuousAt.tendsto.comp (large_Wpair hn h)

theorem far_neutral (hn : 0 < n) (h : Tendsto (fun i => (f i).im) l atTop)
    (hL : L.Neutral) :
    Tendsto (fun i => L.z (f i)) l (𝓝 2) ∧ Tendsto (fun i => L.w (f i)) l (𝓝 3) := by
  unfold Neutral at hL
  have hz := L.z_limit hn h
  have hw := L.w_limit hn h
  norm_num [hL] at hz hw
  exact ⟨hz, hw⟩

theorem far_charged (hn : 0 < n) (h : Tendsto (fun i => (f i).im) l atTop)
    (hL : ¬ L.Neutral) :
    Tendsto (fun i => L.z (f i)) l (𝓝 (-1)) ∧ Tendsto (fun i => L.w (f i)) l (𝓝 0) := by
  have hz := L.z_limit hn h
  have hw := L.w_limit hn h
  rw [L.charged_sum hL] at hz
  rw [add_assoc, L.charged_sum hL, add_neg_cancel] at hw
  exact ⟨hz, hw⟩

end Level

end Quench.Potts.Three.Spectral
end
