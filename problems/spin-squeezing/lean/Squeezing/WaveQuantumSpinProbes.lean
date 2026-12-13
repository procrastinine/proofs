module

public import Squeezing.WaveQuantumSpinPairTransfer

@[expose] public section

/-!
# Replacing the measured field on the evolved vacuum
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

open DiffuseSpin (Schur len)
variable {e : HilbertBasis (Config ι) ℂ E} {B : ℝ}
variable [PseudoMetricSpace ι] {C d p θ : ℝ} {X Y L : ι → E}

variable [DecidableEq ι] {x y : ℝ → E} {q r : ℝ → ι → ι → E}
variable {U : E ≃ₗᵢ[ℂ] E} {m η : ℝ}

omit [CompleteSpace E] in
theorem covariance_error (u v w : E) :
    |covarianceForm u w-covarianceForm v w| ≤ ‖u-v‖*‖w‖ := by
  rw [covarianceForm,covarianceForm,←Complex.sub_re,←inner_sub_left]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

omit [CompleteSpace E] in
theorem pair_error {u v u' v' : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hu' : ‖u-u'‖ ≤ η) (hv' : ‖v-v'‖ ≤ η) :
    |covarianceForm u v-covarianceForm u' v'| ≤ 2*((1+η)*η) := by
  have he := (norm_nonneg _).trans hu'
  have ht : ‖u'‖ ≤ 1+η := by
    rw [←sub_sub_cancel u u']
    exact (norm_sub_le _ _).trans (add_le_add hu hu')
  have h₁ := (covariance_error u u' v).trans
    (mul_le_mul hu' hv (norm_nonneg _) he)
  have h₂ := (covariance_error v v' u').trans
    (mul_le_mul hv' ht (norm_nonneg _) he)
  rw [covariance_symm v u',covariance_symm v' u'] at h₂
  exact (abs_sub_le _ (covarianceForm u' v) _).trans
    ((add_le_add h₁ h₂).trans (by nlinarith [sq_nonneg η]))

def inFrame (U : E ≃ₗᵢ[ℂ] E) (A : Spins ι (E →L[ℂ] E)) (v : E) (i : ι) (a : Axis) :=
  U.symm (A i a v)

omit [PseudoMetricSpace ι] [Fintype ι] [DecidableEq ι] in
theorem Physical.frame_norm (h : Physical s A) (U : E ≃ₗᵢ[ℂ] E)
    {v : E} (hv : ‖v‖ ≤ 1) (i : ι) (a : Axis) : ‖inFrame U A v i a‖ ≤ 1 := by
  rw [inFrame,U.symm.norm_map]
  exact ((A i a).le_opNorm _).trans
    ((mul_le_mul (h.bounded i a) hv (norm_nonneg _) zero_le_one).trans (by simp))

omit [PseudoMetricSpace ι] [Fintype ι] [DecidableEq ι] [CompleteSpace E] in
theorem frame_error {w v : E} {i : ι} {a : Axis}
    (h : ‖A i a v-U w‖ ≤ η) : ‖inFrame U A v i a-w‖ ≤ η := by
  rw [←U.norm_map (_-_),map_sub,inFrame,U.apply_symm_apply]
  exact h

theorem Physical.signal_transfer (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (he : 0 ≤ ε) (hx : Perturbed A G s p t ε x q)
    (hd : ∀ u ∈ Set.Icc 0 t, ∀ i j, OnInputs A {i,j} (x u) (x u) (q u i j) (q u i j))
    (i : ι) (hz : |covarianceForm (A i .x (x t)) (x t)-1| ≤ η) :
    |covarianceForm (solution s G A t i .x (x 0)) (x 0)-1| ≤
      responseCost C d p K t ε+η := by
  have hh := h.matrix_comparison hg g hp hk hG ht he hx hx hd [(i,.x)]
  simp only [product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.length_cons,List.length_nil,Nat.cast_one,zero_add] at hh
  apply (abs_sub_le _ (covarianceForm (A i .x (x t)) (x t)) _).trans
  apply add_le_add _ hz
  rw [abs_sub_comm,covarianceForm,covarianceForm,h.symmetric,h.solution_symmetric hg,
    ←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hh

theorem Physical.field_transfer (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (he : 0 ≤ ε) (hx : Perturbed A G s p t ε x q)
    (hd : ∀ u ∈ Set.Icc 0 t, ∀ i j, OnInputs A {i,j} (x u) (x u) (q u i j) (q u i j))
    (i j : ι) (a b : Axis) {z z' : E} (hz : ‖A i a (x t)-U z‖ ≤ η)
    (hz' : ‖A j b (x t)-U z'‖ ≤ η) :
    |covarianceForm (solution s G A t i a (x 0)) (solution s G A t j b (x 0))-
      covarianceForm z z'| ≤ 2*(responseCost C d p K t ε+(1+η)*η) := by
  have hf := h.frame_norm U (hx.normalized _ (Set.right_mem_Icc.mpr ht))
  have hh := h.pair_transfer hg g hp hk hG ht he hx hd i j a b
    (W:=U.toLinearIsometry) (U.apply_symm_apply _) (U.apply_symm_apply _)
  have hb := pair_error (hf i a) (hf j b) (frame_error hz) (frame_error hz')
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hb).trans (le_of_eq (by ring)))

theorem Physical.mixed_transfer (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (he : 0 ≤ ε) (hx : Perturbed A G s p t ε x q)
    (hy : Perturbed A G s p t ε y r)
    (hd : ∀ u ∈ Set.Icc 0 t, ∀ i j, OnInputs A {i,j} (x u) (y u) (q u i j) (r u i j))
    (i : ι) (a : Axis) {z l : E} (hz : ‖A i a (x t)-U z‖ ≤ η) (hw : U (y 0) = y t)
    (hm : 0 ≤ m) (hL : l = (m:ℂ) • y 0) :
    |covarianceForm (solution s G A t i a (x 0)) l-covarianceForm z l| ≤
      m*(responseCost C d p K t ε+(1+η)*η) := by
  have hh := h.probe_transfer hg g hp hk hG ht he hx hy hd i a
    (W:=U.toLinearIsometry) (U.apply_symm_apply _) hw hm hL
  have hhη := (norm_nonneg _).trans hz
  have hL' : ‖l‖ ≤ m := by
    rw [hL,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
    exact mul_le_of_le_one_right hm (hy.normalized _ (Set.left_mem_Icc.mpr ht))
  have hb := (covariance_error (inFrame U A (x t) i a) z l).trans
    (mul_le_mul (frame_error hz) hL' (norm_nonneg _) hhη)
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hb).trans
    (by nlinarith [mul_nonneg hm (sq_nonneg η)]))

end Spin
end Squeezing.WaveQuantum
