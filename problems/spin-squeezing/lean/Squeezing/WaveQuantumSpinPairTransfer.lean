module

public import Squeezing.WaveQuantumSpinCollective

@[expose] public section

/-!
# Vacuum pairs and one-quantum probes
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
variable {W : E →ₗᵢ[ℂ] E} {m : ℝ}

omit [Fintype ι] [PseudoMetricSpace ι] [DecidableEq ι] in
theorem Physical.symmetric (h : Physical s A) (i : ι) (a : Axis) (u v : E) :
    ⟪A i a u,v⟫_ℂ = ⟪u,A i a v⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint (A i a) from
    h.hermitian i a) u v

omit [PseudoMetricSpace ι] [DecidableEq ι] in
theorem Physical.solution_symmetric (h : Physical s A) (hg : Symmetric G) (t : ℝ)
    (i : ι) (a : Axis) (u v : E) :
    ⟪solution s G A t i a u,v⟫_ℂ = ⟪u,solution s G A t i a v⟫_ℂ := by
  have he : IsSelfAdjoint (solution s G A t i a) := by
    rw [IsSelfAdjoint,solution,conjugate_apply,star_mul,star_mul,evolve_star (h.skew hg),
      evolve_star (h.skew hg),neg_neg,h.hermitian,mul_assoc]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp he u v

def responseCost (C d p K t ε : ℝ) :=
  4*ε*Real.exp (speed K (budget C d p)*t)*volume C d p^2*t

theorem Physical.pair_transfer (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (he : 0 ≤ ε) (hx : Perturbed A G s p t ε x q)
    (hd : ∀ u ∈ Set.Icc 0 t, ∀ i j, OnInputs A {i,j} (x u) (x u) (q u i j) (q u i j))
    (i j : ι) (a b : Axis) {z z' : E} (hz : W z = A i a (x t)) (hz' : W z' = A j b (x t)) :
    |covarianceForm (solution s G A t i a (x 0)) (solution s G A t j b (x 0))-
      covarianceForm z z'| ≤ 2*responseCost C d p K t ε := by
  have hh := h.matrix_comparison hg g hp hk hG ht he hx hx hd [(i,a),(j,b)]
  simp only [product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    mul_apply_eq_comp,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one] at hh
  rw [abs_sub_comm,covarianceForm,covarianceForm,←W.inner_map_map,hz,hz',h.symmetric,
    h.solution_symmetric hg,←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hh.trans (le_of_eq (by unfold responseCost; ring)))

theorem Physical.probe_transfer (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (he : 0 ≤ ε) (hx : Perturbed A G s p t ε x q)
    (hy : Perturbed A G s p t ε y r)
    (hd : ∀ u ∈ Set.Icc 0 t, ∀ i j, OnInputs A {i,j} (x u) (y u) (q u i j) (r u i j))
    (i : ι) (a : Axis) {z l : E} (hz : W z = A i a (x t)) (hw : W (y 0) = y t)
    (hm : 0 ≤ m) (hL : l = (m:ℂ) • y 0) :
    |covarianceForm (solution s G A t i a (x 0)) l-covarianceForm z l| ≤
      m*responseCost C d p K t ε := by
  have hh := h.matrix_comparison hg g hp hk hG ht he hx hy hd [(i,a)]
  simp only [product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.length_cons,List.length_nil,Nat.cast_one,zero_add] at hh
  subst l
  rw [abs_sub_comm,covarianceForm,covarianceForm,inner_smul_right,inner_smul_right,
    ←W.inner_map_map z (y 0),hz,hw,h.symmetric,h.solution_symmetric hg]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [←mul_sub,abs_mul,abs_of_nonneg hm,←Complex.sub_re]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hh) hm

end Spin
end Squeezing.WaveQuantum
