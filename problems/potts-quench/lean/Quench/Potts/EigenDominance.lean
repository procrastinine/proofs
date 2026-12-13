module

public import Quench.Potts.FiniteSpeed
public import Quench.Potts.Pair

/-!
# Excitation energies and transfer moduli relative to the same vacuum
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.RowLine

open Real Matrix

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J} (L : RowLine C s) (Ω : Vacuum s C)

theorem eigen_dominated {W : Matrix (J → C) (J → C) ℝ} {D : Matrix (J → C) (J → C) ℂ}
    {a : ℝ} {z : ℂ} (hw : W *ᵥ Ω.x = a • Ω.x) (hd : D *ᵥ L.v = z • L.v)
    (h : ∀ i j, ‖D i j‖ ≤ W i j) : ‖z‖ ≤ a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => ‖L.v i‖ / Ω.x i)
    ⟨L.pivot, mem_univ _⟩
  let c := ‖L.v i‖ / Ω.x i
  have hc : 0 < c := (div_pos (norm_pos_iff.mpr L.pivot_ne) (Ω.pos _)).trans_le
    (hi _ (mem_univ _))
  have he := congrFun hd i
  have hg := congrFun hw i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at he hg
  have hx : c * Ω.x i = ‖L.v i‖ := div_mul_cancel₀ _ (Ω.pos _).ne'
  apply le_of_mul_le_mul_right _ (mul_pos hc (Ω.pos i))
  conv_lhs => rw [hx, ← norm_mul, ← he]
  calc
    _ ≤ ∑ j, W i j * (c * Ω.x j) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [norm_mul]
      exact mul_le_mul (h i j) ((div_le_iff₀ (Ω.pos j)).mp (hi j hj)) (norm_nonneg _)
        ((norm_nonneg _).trans (h i j))
    _ = c * ∑ j, W i j * Ω.x j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hg];ring

variable [Nonempty C]

theorem above_ground : Ω.energy ≤ L.energy := by
  have h := L.eigen_dominated Ω Ω.generator L.G_eigen (fun i j => by
    rw [Matrix.map_apply,Complex.norm_of_nonneg (G_nonneg _ _ _)])
  rw [G_eq,L.value_sub,L.value_smul,L.value_one, mul_one,← L.energy_ofReal] at h
  have hh := (Complex.re_le_norm _).trans h
  simp at hh
  unfold Vacuum.energy
  linarith

theorem transfer_dominated (r : ℂ) :
    ‖L.value (transfer C s r)‖ ≤ Ω.growth ‖r‖ :=
  L.eigen_dominated Ω (Ω.right (norm_nonneg _)) (L.transfer_eigen r)
    (Vacuum.transfer_le _ _)

theorem entire_dominated {l x : ℝ} (hl : 0 ≤ l) (hl' : l < π/2) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    ‖L.entireValue l x‖ ≤ ‖Ω.line.entireValue l x‖ := by
  have hm : (x:ℂ) ∈ Inversion.strip := Inversion.strip_mem.mpr ⟨by simp;linarith,hx'⟩
  have hr := angle_nonneg hl hl' hx (by linarith : x < 1)
  rw [L.entire_eq hl hl' hm,Ω.line.entire_eq hl hl' hm,norm_mul,norm_mul,
    Inversion.weight_real,Ω.line_growth hr,Complex.norm_of_nonneg (Ω.growth_positive hr).le]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [Complex.norm_of_nonneg hr] using L.transfer_dominated Ω (angle l x)

variable {n : ℕ} (K : RowLine C (finRotate n)) (Y : Vacuum (finRotate n) C)
  {l : ℝ} (P : Bulk l)

theorem reduced_dominated (hl : 0 ≤ l) (hl' : l < π/2) :
    ‖K.reduced P (1/2)‖ ≤ ‖Y.line.reduced P (1/2)‖ := by
  rw [K.reduced_norm,Y.line.reduced_norm]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    K.entire_dominated Y hl hl' (by norm_num : (0:ℝ) ≤ 1/2) le_rfl

end Quench.Potts.RowLine
end
