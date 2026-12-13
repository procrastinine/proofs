module

public import Squeezing.GraphEnergySharpStiff
public import Squeezing.GraphEnergyRegularCost

@[expose] public section

/-!
# Spatial estimates for the centered profile and its square

A symmetric stochastic matrix contracts the Euclidean norm of every
column. Consequently the Frobenius square of its centered square costs
at most the original Frobenius square, with no dependence on volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P T U : Mat N} {a b u D E : ℝ}

structure SizeBound (T : Mat N) (D : ℝ) : Prop where
  diag : GraphEnergy.diag T ≤ D
  frob : GraphEnergy.frob T ≤ D

theorem regular_centered (h : Regular P 0) (hn : 0 < N) :
    Centered (P-uniform N) 2 := by
  refine ⟨⟨h.symm.sub (uniform_symm _),fun i => ?_⟩,h.center hn⟩
  have hi (j) : |(P-uniform N) i j| ≤ P i j + uniform N i j := by
    rw [Matrix.sub_apply]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (h.nonneg le_rfl _ _),
      uniform_apply,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)])
  refine (Finset.sum_le_sum fun j _ => hi j).trans ?_
  rw [Finset.sum_add_distrib,h.rows,uniform_rows hn]
  norm_num

theorem column_contraction (h : Regular P 0) (i : Fin N) (x : Fin N → ℝ) :
    (∑ j, P i j*x j)^2 ≤ ∑ j, P i j*x j^2 := by
  let y := ∑ j, P i j*x j
  have hh := Finset.sum_nonneg (s:=Finset.univ) fun j _ =>
    mul_nonneg (h.nonneg le_rfl i j) (sq_nonneg (x j-y))
  have he (j) : P i j*(x j-y)^2 = P i j*x j^2 - (P i j*x j)*(2*y) + P i j*y^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,h.rows] at hh
  unfold y at hh
  linarith only [hh]

theorem left_contraction (h : Regular P 0) (U : Mat N) : frob (P*U) ≤ frob U := by
  unfold frob
  simp only [Matrix.mul_apply]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    column_contraction h i (fun k => U k j)).trans ?_
  have hi (j k) : ∑ i, P i k*U k j^2 = U k j^2 := by
    rw [←Finset.sum_mul]
    have ht : ∑ i, P i k = 1 :=
      (Finset.sum_congr rfl fun i _ => h.symm.apply k i).trans (h.rows k)
    rw [ht,one_mul]
  rw [Finset.sum_comm]
  refine le_trans ?_ Finset.sum_comm.le
  exact Finset.sum_le_sum fun j _ => by
    rw [Finset.sum_comm]
    simp only [hi,le_refl]

theorem regular_size (h : Regular P 0) (hn : 0 < N) :
    SizeBound (P-uniform N) (1+frob P) ∧ SizeBound ((P-uniform N)^2) (1+frob P) := by
  have ht := h.residual_frob hn (by norm_num) 1
  have hd := h.residual_diag hn (by norm_num : (0:ℝ) ≤ 1)
  rw [residual,one_smul,one_pow,one_mul] at ht
  rw [residual,one_smul] at hd
  have he : (P-uniform N)^2 = P*(P-uniform N) := by
    rw [sq,sub_mul,(h.gap hn (by norm_num)).zero_left,sub_zero]
  refine ⟨⟨by linarith only [hd,frob_nonneg P],by linarith only [ht]⟩,⟨?_,?_⟩⟩
  · have hs := h.symm.sub (uniform_symm N)
    rw [diag_psd (psd_square hs),trace_square hs]
    linarith only [ht]
  rw [he]
  linarith only [ht,left_contraction h (P-uniform N)]

theorem SizeBound.mono (h : SizeBound T D) (he : D ≤ E) : SizeBound T E :=
  ⟨h.diag.trans he,h.frob.trans he⟩

theorem SizeBound.scaled (h : SizeBound T D) (a : ℝ) :
    SizeBound (a • T) ((|a|+a^2)*D) := by
  have hd : 0 ≤ D := (diag_nonneg T).trans h.diag
  constructor
  · have he : GraphEnergy.diag (a • T) = |a| * GraphEnergy.diag T := by
      simp only [GraphEnergy.diag,Matrix.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]
    rw [he]
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) h.diag (diag_nonneg _) (by positivity)
  rw [frob_scale]
  exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) h.frob (frob_nonneg _) (by positivity)

theorem SizeBound.add (h : SizeBound T D) (k : SizeBound U E) :
    SizeBound (T+U) (2*(D+E)) := by
  have hd : 0 ≤ D := (diag_nonneg T).trans h.diag
  have he : 0 ≤ E := (diag_nonneg U).trans k.diag
  constructor
  · have ht : GraphEnergy.diag (T+U) ≤ GraphEnergy.diag T + GraphEnergy.diag U := by
      simp only [GraphEnergy.diag,Matrix.add_apply,←Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun _ _ => abs_add_le _ _
    linarith only [ht,h.diag,k.diag,hd,he]
  have ht : GraphEnergy.frob (T+U) ≤ 2*(GraphEnergy.frob T + GraphEnergy.frob U) := by
    simp only [GraphEnergy.frob,Matrix.add_apply,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      by linarith only [sq_nonneg (T i j-U i j)]
  linarith only [ht,h.frob,k.frob]

end Squeezing.GraphEnergy.Sharp
