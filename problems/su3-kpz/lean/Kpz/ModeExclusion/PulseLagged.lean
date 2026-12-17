import Kpz.ModeExclusion.PulseOscillation

/-!
# Error from using an earlier cut in a scalar increment

At fixed delay, the last nontrivial site still differs from term to term.
This gives a square-root bound uniform in the length of the scalar pulse.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Kpz.CurrentBound Microscopic Kpz.Fibre Kpz.LaxFamily Real
variable {n a s : ℕ} {S : Kpz.LaxFamily.Setting n d}
  {T : Hs d →L[ℂ] Hs d} {A : Fin n → Hs d}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
  (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)


open Kpz.Profile.Optical

def lagError (i : Fin n) (j : ℕ) (b : ℤ) :=
  fresh (S.V.T i) b (past hS R ha₁ ha (S.V.T i) 0 b -
    past hS R ha₁ ha (S.V.T i) 0 (b-j))

lemma difference_past (i : Fin n) (j : ℕ) (b : ℤ) :
    past hS R ha₁ ha (S.V.T i) 0 b -
    past hS R ha₁ ha (S.V.T i) 0 (b-j) ∈ HL (Set.Iic (b-1)) :=
  (HL _).sub_mem (past_support hS R ha₁ ha _ _ _)
    (HL_mono (Set.Iic_subset_Iic.mpr (by omega)) (past_support hS R ha₁ ha _ _ _))

lemma lag_last (i : Fin n) (j : ℕ) (b : ℤ) :
    Last b (lagError hS R ha ha₁ i j b) :=
  last_fresh (difference_past hS R ha ha₁ i j b) (S.V.trace_T i)

include hs in
lemma lag_one (i : Fin n) (j : ℕ) (b : ℤ) :
    ‖lagError hS R ha ha₁ i j b‖ ≤ 2*S.V.cT*√j := by
  rw [lagError,fresh_norm (difference_past hS R ha ha₁ i j b),
    ←Real.sqrt_sq (norm_nonneg (qv _ _)),spin_site_norm]
  refine (mul_le_mul_of_nonneg_left (past_price hS R ha ha₁ hs i j b)
    (sqrt_nonneg _)).trans_eq ?_
  rw [show √S.V.cT * (2 * (√j * √S.V.cT)) = 2*(√S.V.cT)^2*√j by ring,
    sq_sqrt S.cV_pos.le]

include hs in
lemma lag_column (i : Fin n) (j L : ℕ) (b : ℤ) :
    ‖∑ x ∈ range L, lagError hS R ha ha₁ i j (x+b)‖ ≤ √L*(2*S.V.cT*√j) := by
  have := S.cV_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),norm_sum_sq_orth]
  · refine (sum_le_sum (fun x (_ : x ∈ range L) =>
      pow_le_pow_left₀ (norm_nonneg _) (lag_one hS R ha ha₁ hs i j (x+b)) 2)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  intro x _ y _ hxy
  exact (lag_last hS R ha ha₁ i j _).orthogonal (lag_last hS R ha ha₁ i j _) (by omega)

def delayedMark (L j : ℕ) (b : ℤ) : TraceSpace d :=
  ((rowDenom a s 0:ℂ)⁻¹) • ∑ i, ∑ x ∈ range L,
    pair d (past hS R ha₁ ha (S.V.T i) 0 (x+b-j)) (qv (S.V.T i) (x+b))

lemma lag_pair (i : Fin n) (j : ℕ) (b : ℤ) :
    observe d (lagError hS R ha ha₁ i j b) =
      observe d (fresh (S.V.T i) b (past hS R ha₁ ha (S.V.T i) 0 b)) -
      pair d (past hS R ha₁ ha (S.V.T i) 0 (b-j)) (qv (S.V.T i) b) := by
  rw [lagError,pair_fresh (difference_past hS R ha ha₁ i j b),
    pair_fresh (past_support hS R ha₁ ha _ _ b),map_sub]
  rfl

lemma lag_expansion (L j : ℕ) (b : ℤ) :
    observe d (Sh b (mark hS R ha₁ ha 0 L)) - delayedMark hS R ha ha₁ L j b =
      ((rowDenom a s 0:ℂ)⁻¹) • ∑ i, observe d (∑ x ∈ range L, lagError hS R ha ha₁ i j (x+b)) := by
  simp only [mark,map_sum,shift_fresh,shift_past,increment,numerator,map_smul,delayedMark,
    lag_pair,Finset.sum_sub_distrib,smul_sub,smul_sum]
  rw [sum_comm (s:=range L)]

include hs in
lemma lag_bound (L j : ℕ) (b : ℤ) :
    ‖observe d (Sh b (mark hS R ha₁ ha 0 L)) - delayedMark hS R ha ha₁ L j b‖ ≤
      (rowDenom a s 0)⁻¹ * (n*(√L*(2*S.V.cT*√j))) := by
  have hd := rowDenom_ge ha₁ hs 0
  rw [lag_expansion,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine (sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    (observe_norm _).trans (lag_column hS R ha ha₁ hs i j L b))).trans_eq ?_
  simp [nsmul_eq_mul]

end Kpz.ModeExclusion.Quantum
