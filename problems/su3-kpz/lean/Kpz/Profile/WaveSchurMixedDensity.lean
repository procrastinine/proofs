module

public import Kpz.Profile.WaveSchurMovingBound

/-!
# The kernel density for two real tilts

Changing the sign of a tilt exchanges the two coordinates. On the
diagonal the density is the derivative of the limiting distribution
function, which fixes its mass.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve

variable (T : Tilt)

def psi (y s : ℝ) : ℝ × ℝ :=
  if 0 ≤ y then (T.X y s,T.Y y s) else (T.Y (-y) s,T.X (-y) s)

def kernelDensity (x y s : ℝ) :=
  T.q s * ((psi T x s).1*(psi T y s).1 + (psi T x s).2*(psi T y s).2)

lemma continuous_psi (y : ℝ) : Continuous (psi T y) := by
  unfold psi
  by_cases h : 0 ≤ y
  · simp only [h,ite_true]
    exact continuous_iff_continuousAt.mpr fun s =>
      ((T.pair h).first s).continuousAt.prodMk_nhds ((T.pair h).second s).continuousAt
  have h' := neg_nonneg.mpr (le_of_not_ge h)
  simp only [h,ite_false]
  exact continuous_iff_continuousAt.mpr fun s =>
    ((T.pair h').second s).continuousAt.prodMk_nhds ((T.pair h').first s).continuousAt

lemma psi_nonneg (y s : ℝ) : 0 ≤ (psi T y s).1 ∧ 0 ≤ (psi T y s).2 := by
  unfold psi
  split
  · rename_i h
    exact ⟨(T.pair h).left s,(T.pair h).right s⟩
  rename_i h
  have h' := neg_nonneg.mpr (le_of_not_ge h)
  exact ⟨(T.pair h').right s,(T.pair h').left s⟩

lemma psi_product (y s : ℝ) : (psi T y s).1 * (psi T y s).2 = T.P |y| s := by
  by_cases h : 0 ≤ y
  · simp [psi,h,Tilt.P,abs_of_nonneg]
  simp [psi,h,Tilt.P,abs_of_neg (lt_of_not_ge h),mul_comm]

lemma kernel_density_nonneg (x y s : ℝ) : 0 ≤ kernelDensity T x y s := by
  obtain ⟨hx,hx'⟩ := psi_nonneg T x s
  obtain ⟨hy,hy'⟩ := psi_nonneg T y s
  exact mul_nonneg (T.scalar.positive s).le (add_nonneg (mul_nonneg hx hy) (mul_nonneg hx' hy'))

lemma kernel_density_le (x y s : ℝ) :
    kernelDensity T x y s ≤ kernelDensity T x x s + kernelDensity T y y s := by
  unfold kernelDensity
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (T.scalar.positive s).le
  nlinarith only [sq_nonneg ((psi T x s).1 - (psi T y s).1),
    sq_nonneg ((psi T x s).2 - (psi T y s).2),sq_nonneg (psi T x s).1,
    sq_nonneg (psi T x s).2,sq_nonneg (psi T y s).1,sq_nonneg (psi T y s).2]

lemma continuous_density (x y : ℝ) : Continuous (kernelDensity T x y) := by
  have hx := continuous_psi T x
  have hy := continuous_psi T y
  have hq : Continuous T.q := continuous_iff_continuousAt.mpr (fun s =>
    (T.scalar.first s).continuousAt)
  exact hq.mul ((hx.fst.mul hy.fst).add (hx.snd.mul hy.snd))

theorem kernel_diagonal (y : ℝ) :
    Integrable (kernelDensity T y y) ∧ (∫ s, kernelDensity T y y s) = 1 := by
  refine derivative_mass (continuous_density T y y) (kernel_density_nonneg T y y)
    (p:=T.P |y|) ?_ (distribution_left T y) (T.pair (abs_nonneg y)).normal
  intro s
  convert (T.pair (abs_nonneg y)).product s using 1
  · rfl
  by_cases h : 0 ≤ y
  · simp [kernelDensity,psi,h,abs_of_nonneg,sq]
  simp [kernelDensity,psi,h,abs_of_neg (lt_of_not_ge h),sq,add_comm]

theorem kernel_integrable (x y : ℝ) : Integrable (kernelDensity T x y) := by
  apply ((kernel_diagonal T x).1.add (kernel_diagonal T y).1).mono'
    (continuous_density T x y).aestronglyMeasurable
  filter_upwards with s
  rw [norm_of_nonneg (kernel_density_nonneg T x y s)]
  exact kernel_density_le T x y s

end Kpz.Profile.Schur
