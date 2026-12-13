module

public import Squeezing.WaveQuantumSpinProduct

@[expose] public section

/-!
# Spatial sums of perturbations acting on the input vectors
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open WaveLocalization Filter
open scoped Topology InnerProductSpace
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] {A : Spins ι (E →L[ℂ] E)} {G : Bonds ι}
variable {s t ε K : ℝ}

/-- A localized symmetric perturbation need only act on the two
input vectors. Bounded local truncations suffice to justify moving
it through a commuting observable. -/
def OnInputs (A : Spins ι (E →L[ℂ] E)) (S : Finset ι) (x y q r : E) : Prop :=
  ∃ D : ℕ → E →L[ℂ] E, (∀ n, IsSelfAdjoint (D n)) ∧ (∀ n, Localized A S (D n)) ∧
    Tendsto (fun n => D n x) atTop (𝓝 q) ∧ Tendsto (fun n => D n y) atTop (𝓝 r)

variable {x y q r : E} {S : Finset ι}

omit [Fintype ι] in
theorem OnInputs.bounded {D : E →L[ℂ] E} (hd : IsSelfAdjoint D) (h : Localized A S D)
    (x y : E) : OnInputs A S x y (D x) (D y) :=
  ⟨fun _ => D,fun _ => hd,fun _ => h,tendsto_const_nhds,tendsto_const_nhds⟩

theorem OnInputs.cancel (h : OnInputs A S x y q r) (G : Bonds ι) (s t : ℝ)
    (xs : List (ι × Axis)) :
    ⟪q,product (isolate s G A S t) xs y⟫_ℂ = ⟪x,product (isolate s G A S t) xs r⟫_ℂ := by
  obtain ⟨D,hd,hD,hq,hr⟩ := h
  let X := product (isolate s G A S t) xs
  have hv : Tendsto (fun n => ⟪D n x,X y⟫_ℂ) atTop (𝓝 ⟪q,X y⟫_ℂ) :=
    hq.inner tendsto_const_nhds
  have hw : Tendsto (fun n => ⟪x,X (D n y)⟫_ℂ) atTop (𝓝 ⟪x,X r⟫_ℂ) :=
    tendsto_const_nhds.inner (X.continuous.continuousAt.tendsto.comp hr)
  apply tendsto_nhds_unique hv
  apply hw.congr
  intro n
  have he := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hd n)) x (X y)
  change ⟪x,(X*D n) y⟫_ℂ = ⟪D n x,X y⟫_ℂ
  rw [show X*D n=D n*X from ((hD n).product _ _ _ _).eq]
  exact he.symm

omit [CompleteSpace E] in
theorem element_norm (X : E →L[ℂ] E) (x y : E) :
    ‖⟪x,X y⟫_ℂ‖ ≤ ‖x‖*(‖X‖*‖y‖) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _))

omit [CompleteSpace E] in
theorem element_difference {X Y : E →L[ℂ] E} (he : ⟪q,Y y⟫_ℂ = ⟪x,Y r⟫_ℂ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hq : ‖q‖ ≤ ε) (hr : ‖r‖ ≤ ε) :
    ‖⟪q,X y⟫_ℂ-⟪x,X r⟫_ℂ‖ ≤ 2*ε*‖X-Y‖ := by
  rw [show ⟪q,X y⟫_ℂ-⟪x,X r⟫_ℂ = ⟪q,(X-Y) y⟫_ℂ - ⟪x,(X-Y) r⟫_ℂ by
    rw [sub_apply,sub_apply,inner_sub_right,inner_sub_right,he]; abel]
  have hp := (norm_nonneg q).trans hq
  apply (norm_sub_le _ _).trans
  have ha := (element_norm (X-Y) q y).trans
    (mul_le_mul hq (mul_le_of_le_one_right (norm_nonneg _) hy) (by positivity) hp)
  have hb := (element_norm (X-Y) x r).trans
    (mul_le_mul hx (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (by positivity) zero_le_one)
  linarith only [ha,hb]

variable [PseudoMetricSpace ι] [DecidableEq ι] {C d p : ℝ}

def response (O : E →L[ℂ] E) (x y : E) (q r : ι → ι → E) :=
  ∑ i, ∑ j, (⟪q i j,O y⟫_ℂ - ⟪x,O (r i j)⟫_ℂ)

theorem Physical.response (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (xs : List (ι × Axis))
    {q r : ι → ι → E} (hd : ∀ i j, OnInputs A {i,j} x y (q i j) (r i j))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (he : 0 ≤ ε)
    (hq : ∀ i j, ‖q i j‖ ≤ ε*kernel p i j) (hr : ∀ i j, ‖r i j‖ ≤ ε*kernel p i j) :
    ‖Spin.response (product (solution s G A t) xs) x y q r‖ ≤
      4*ε*Real.exp (speed K (budget C d p)*t)*xs.length*volume C d p^2 := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show 2*ε*Real.exp (speed K (budget C d p)*t)*
    (∑ i, ∑ j, kernel p i j*exposure p {i,j} xs) ≤ _ from
    (mul_le_mul_of_nonneg_left (exposure_sum g hp xs) (by positivity)).trans
      (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  apply (element_difference ((hd i j).cancel G s t xs) hx hy (hq i j) (hr i j)).trans
  apply (mul_le_mul_of_nonneg_left (h.product_error hg g hp hk hG {i,j} ht xs)
    (mul_nonneg (by norm_num) (mul_nonneg he (kernel_nonneg _ _ _)))).trans
  exact le_of_eq (by ring)

end Spin
end Squeezing.WaveQuantum
