module

public import Quench.Potts.Marks.ArcNormalized
public import Quench.Potts.ArcGrid
public import Quench.Potts.Columns.Signal
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Integrating the two-spin comparison at a fixed harmonic

Each cell of the time circle costs the inverse distance to each
endpoint. Summing the two harmonic series gives a single logarithm.
This estimate is independent of the separation of the spatial marks.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Real Arc SpinTorus

variable {M : ℕ} [NeZero M] {T τ : ℝ}

theorem Arc.cell_bounds (i : Fin M) (ht : τ ∈ Set.Icc (node M i.val) (node M (i.val+1)))
    (hT : |T-M| ≤ 1) :
    τ ∈ Set.Icc (0:ℝ) 1 ∧ |τ-node M i.val| ≤ 1/M ∧
      |T*τ - i.val| ≤ 3 ∧ |T*(1-τ)-(M-i.val:ℕ)| ≤ 3 := by
  have hp := NeZero.pos M
  have hu : τ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(node_mem i.isLt.le).1.trans ht.1,ht.2.trans (node_mem i.isLt).2⟩
  have hx := ht.2
  rw [node_add] at hx
  have h₁ : |τ-node M i.val| ≤ 1/M := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith
  have h₂ : |(T-M)*τ| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_right hT hu.1).trans (by simpa using hu.2)
  have h₃ : |((M:ℝ)*τ-i.val)| ≤ 1 := by
    rw [node,le_div_iff₀ (by positivity)] at h₁
    rw [mul_comm,← div_mul_cancel₀ (i.val:ℝ) (by positivity : (M:ℝ) ≠ 0),
      ← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ))]
    exact h₁
  rw [Nat.cast_sub i.isLt.le]
  exact ⟨hu,h₁,abs_le.mpr ⟨by linarith [abs_le.mp h₂,abs_le.mp h₃],
    by linarith [abs_le.mp h₂,abs_le.mp h₃]⟩,
    abs_le.mpr ⟨by linarith [abs_le.mp hT,abs_le.mp h₂,abs_le.mp h₃],
      by linarith [abs_le.mp hT,abs_le.mp h₂,abs_le.mp h₃]⟩⟩

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n d h : ℕ} [NeZero n] {l β A B : ℝ} {P : Bulk l} {f : C → ℝ}
  {S : RowSpectrum C n}

namespace RowSpectrum

theorem Orthonormal.harmonic_cell (ho : S.Orthonormal) (D : Calibrated C P)
    (hA : 0 ≤ A) (hf : ∀ c, (f c)^2 ≤ A) (e : ℝ) (i : Fin M) (j : Fin n) (k : ℤ)
    (hd : 0 < d) (hm : M ≤ n) (hβ : 0 ≤ β) (hb : |velocity l*β-M| ≤ 1)
    (hh : ∀ a b : ℕ, a+b=M → h ≤ retained d a + retained d b)
    (hZ : ∑ a, S.both l h a ≤ B * heatSize C l n (velocity l*β))
    (hτ : τ ∈ Set.Icc (node M i.val) (node M (i.val+1))) :
    ‖harmonic k τ * Spatial.read e (β*τ) (β*(1-τ)) f f j.val n -
      harmonic k (node M i.val) * rotated P f i j‖ ≤
      4 * A * pairCost d (M-i.val) i.val * B + 8*π*|(k:ℝ)| * A/M := by
  have hv := velocity_pos D.ang D.acute
  obtain ⟨ht,h₁,h₂,h₃⟩ := cell_bounds i hτ hb
  have h₄ : 0 ≤ velocity l * β := mul_nonneg hv.le hβ
  have h₅ := ho.pair_error D hA hf e i j hd hm (mul_nonneg h₄ ht.1) h₂
    (mul_nonneg h₄ (sub_nonneg.mpr ht.2)) h₃ (by ring_nf;assumption) hh
    (by rw [show velocity l * β * τ + velocity l * β * (1-τ) = velocity l*β by ring];exact hZ)
  rw [mul_assoc,mul_div_cancel_left₀ _ hv.ne',mul_assoc,mul_div_cancel_left₀ _ hv.ne'] at h₅
  refine (norm_sub_le_norm_sub_add_norm_sub _ (harmonic k τ * rotated P f i j) _).trans ?_
  rw [← mul_sub,← sub_mul,norm_mul,harmonic_norm,one_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine add_le_add h₅ ?_
  have h₆ := (harmonic_change k τ (node M i.val)).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  exact (mul_le_mul h₆ (ho.rotated_bound D hf i j) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

end RowSpectrum

theorem Arc.cost_sum (M d : ℕ) :
    (∑ i : Fin M, pairCost d (M-i.val) i.val) ≤ 2 * cost d * (1+log M) := by
  let g := fun i : ℕ => cost d / (1+i)
  have hd := cost_pos d
  have he : (∑ i ∈ range M, g i) = cost d * (_root_.harmonic M:ℝ) := by
    simp [g,_root_.harmonic,div_eq_mul_inv,Finset.mul_sum,add_comm]
  rw [Fin.sum_univ_eq_sum_range (fun i => pairCost d (M-i) i)]
  calc
    _ ≤ ∑ i ∈ range M, (g (M-1-i)+g i) := by
      refine sum_le_sum fun i _ => add_le_add ?_ le_rfl
      exact div_le_div_of_nonneg_left hd.le (by positivity)
        (add_le_add_right (Nat.cast_le.mpr (show M-1-i ≤ M-i by omega)) _)
    _ = 2 * cost d * (_root_.harmonic M:ℝ) := by
      rw [sum_add_distrib,sum_range_reflect g M,he];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by positivity)

end Quench.Potts
