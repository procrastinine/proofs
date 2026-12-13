module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A block decomposition with overlapping ranges

A sum of vectors, each in a prescribed subspace, has squared norm at
most the largest row sum of the projection Gram matrix times the sum
of the squared lengths. The dual estimate bounds the sum of the squared
lengths of the projections of a single vector. Together they control
an operator with distinct families of input and output subspaces.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

abbrev Operator (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev Vector (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {m n : ℕ} {P Q T : Fin m → Operator n} {W : Operator n} {A B D : ℝ}

abbrev act (X : Operator n) := toEuclideanCLM (𝕜:=ℂ) (n:=Fin n) X

def row (P : Fin m → Operator n) : ℝ := ⨆ i, ∑ j, ‖P i * P j‖

lemma row_nonneg (P : Fin m → Operator n) : 0 ≤ row P :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

structure Planes (P : Fin m → Operator n) : Prop where
  hermitian : ∀ i, (P i)ᴴ = P i
  idempotent : ∀ i, P i * P i = P i

private lemma act_mul (X Y : Operator n) (x : Vector n) :
    act (X*Y) x = act X (act Y x) := by
  unfold act
  rw [map_mul]
  rfl

private lemma real_self (x : Vector n) :
    (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _

namespace Planes

private lemma shift (h : Planes P) (i : Fin m) (x y : Vector n) :
    ⟪act (P i) x,y⟫_ℂ = ⟪x,act (P i) y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  unfold act
  rw [← map_star,Matrix.star_eq_conjTranspose,h.hermitian]

private lemma symmetry (h : Planes P) (i j : Fin m) :
    ‖P i * P j‖ = ‖P j * P i‖ := by
  rw [← l2_opNorm_conjTranspose,conjTranspose_mul,h.hermitian,h.hermitian]

private lemma cross (h : Planes P) {x y : Vector n} {i j : Fin m}
    (hi : act (P i) x = x) (hj : act (P j) y = y) :
    (⟪x,y⟫_ℂ).re ≤ (‖P i * P j‖ * ‖x‖^2 + ‖P i * P j‖ * ‖y‖^2)/2 := by
  have he : ⟪x,y⟫_ℂ = ⟪x,act (P i * P j) y⟫_ℂ := by
    rw [act_mul,hj,← h.shift,hi]
  rw [he]
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left ((act (P i * P j)).le_opNorm y) (norm_nonneg x)).trans
  change ‖x‖ * (‖P i * P j‖ * ‖y‖) ≤ _
  linarith only [mul_nonneg (norm_nonneg (P i * P j)) (sq_nonneg (‖x‖ - ‖y‖))]

theorem synthesis (h : Planes P) {v : Fin m → Vector n}
    (hv : ∀ i, act (P i) (v i) = v i) :
    ‖∑ i, v i‖^2 ≤ row P * ∑ i, ‖v i‖^2 := by
  rw [← real_self,sum_inner]
  simp only [inner_sum,Complex.re_sum]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => h.cross (hv i) (hv j))
  have he : (∑ i, ∑ j, ‖P i * P j‖ * ‖v j‖^2) =
      ∑ i, ∑ j, ‖P i * P j‖ * ‖v i‖^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [h.symmetry]
  simp only [← Finset.sum_div,Finset.sum_add_distrib,he]
  rw [add_self_div_two,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_ciSup
    (Set.finite_range (fun j => ∑ k, ‖P j * P k‖)).bddAbove i) (sq_nonneg _)

theorem analysis (h : Planes P) (x : Vector n) :
    ∑ i, ‖act (P i) x‖^2 ≤ row P * ‖x‖^2 := by
  let v := fun i => act (P i) x
  have hi (i) : act (P i) (v i) = v i := by
    unfold v
    rw [← act_mul,h.idempotent]
  have he : (⟪x,∑ i, v i⟫_ℂ).re = ∑ i, ‖v i‖^2 := by
    rw [inner_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_self,show v i = act (P i) x from rfl,h.shift,← act_mul,h.idempotent]
  have hc := (Complex.re_le_norm ⟪x,∑ i, v i⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [he] at hc
  have hn : 0 ≤ ∑ i, ‖v i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha := pow_le_pow_left₀ hn hc 2
  rw [mul_pow] at ha
  have hb := ha.trans (mul_le_mul_of_nonneg_left (h.synthesis hi) (sq_nonneg _))
  by_cases hz : (∑ i, ‖v i‖^2) = 0
  · change (∑ i, ‖v i‖^2) ≤ _
    rw [hz]
    exact mul_nonneg (row_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hz))
  change (∑ i, ‖v i‖^2) * _ ≤ _
  linarith only [hb]

/-- The support relations need only hold for the individual terms.
Overlaps within each of the two families are allowed. -/
theorem assemble (hp : Planes P) (hq : Planes Q) (hW : W = ∑ i, T i)
    (hP : ∀ i, P i * T i = T i) (hQ : ∀ i, T i * Q i = T i)
    (hd : 0 ≤ D) (ht : ∀ i, ‖T i‖ ≤ D) :
    ‖W‖ ≤ (1/2)*(row P+row Q)*D := by
  have hr := row_nonneg P
  have hs := row_nonneg Q
  change ‖act W‖ ≤ _
  refine (act W).opNorm_le_bound (by positivity) fun x => ?_
  have he : act W x = ∑ i, act (T i) x := by
    rw [hW]
    unfold act
    rw [map_sum,sum_apply]
  have hv (i) : act (P i) (act (T i) x) = act (T i) x := by
    rw [← act_mul,hP]
  have hu (i) : ‖act (T i) x‖^2 ≤ D^2 * ‖act (Q i) x‖^2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    calc
      _ = ‖act (T i) (act (Q i) x)‖ := by rw [← act_mul,hQ]
      _ ≤ ‖act (T i)‖ * ‖act (Q i) x‖ := (act (T i)).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (ht i) (norm_nonneg _)
  have hsum : ∑ i, ‖act (T i) x‖^2 ≤ D^2 * (row Q * ‖x‖^2) := by
    apply le_trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hu i)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hq.analysis x) (sq_nonneg _)
  rw [he,← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  apply (hp.synthesis hv).trans
  apply (mul_le_mul_of_nonneg_left hsum hr).trans
  linarith only [mul_nonneg (sq_nonneg (row P-row Q)) (sq_nonneg (D*‖x‖))]

end Planes

end Kpz.Profile.UniformColour.Certificate.Square


