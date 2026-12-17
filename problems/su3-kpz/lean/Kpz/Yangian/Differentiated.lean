import Kpz.Yangian.Physical

/-!
# The Sutherland equation from a regular physical gate

Differentiate the Yang--Baxter equation at coincident physical
rapidities. Only the auxiliary gate and its first derivative at the
chosen rapidity, and the physical value and derivative at zero, occur
in the resulting identity.
-/

noncomputable section

open Matrix Kpz.LaxFamily
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma swap_move (M : PairM ι κ) :
    emb12 M * (emb23 swapM : TripleM ι κ κ) = emb23 swapM * emb13 M := by
  ext ⟨i,j,k⟩ ⟨i',j',k'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, emb12_apply, emb13_apply, emb23_apply,
    swapM, of_apply, ite_and, ite_mul, mul_ite, mul_zero, zero_mul, one_mul, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma swap_reverse (M : PairM ι κ) :
    emb13 M * (emb23 swapM : TripleM ι κ κ) = emb23 swapM * emb12 M := by
  have h := congrArg (fun X => (emb23 swapM : TripleM ι κ κ) * X * emb23 swapM) (swap_move M)
  simp only [mul_assoc, ← emb23_mul, swapM_mul_swapM, emb23_one, mul_one] at h
  rw [← mul_assoc, ← mul_assoc, ← emb23_mul, swapM_mul_swapM, emb23_one, one_mul] at h
  exact h.symm

lemma swap_pair (M N : PairM ι κ) :
    emb12 M * emb13 N * (emb23 swapM : TripleM ι κ κ) =
      emb23 swapM * (emb13 M * emb12 N) := by
  rw [mul_assoc, swap_reverse, ← mul_assoc, swap_move, mul_assoc]

lemma cancel_swap (H : PairM κ κ) (M D : PairM ι κ)
    (he : emb12 M * emb13 D * (emb23 swapM : TripleM ι κ κ) +
          emb12 M * emb13 M * (-Complex.I • (emb23 swapM * emb23 H)) =
        ((-Complex.I • (emb23 swapM * emb23 H)) * emb13 M +
          emb23 swapM * emb13 D) * emb12 M) :
    Complex.I • adM (emb23 H) (emb13 M * emb12 M) =
      emb13 D * emb12 M - emb13 M * emb12 D := by
  rw [swap_pair, mul_smul_comm, ← mul_assoc _ (emb23 swapM), swap_pair,
    add_mul, smul_mul_assoc, smul_mul_assoc] at he
  have hs (X : TripleM ι κ κ) : emb23 swapM * (emb23 swapM * X) = X := by
    rw [← mul_assoc, ← emb23_mul, swapM_mul_swapM, emb23_one, one_mul]
  have h := congrArg ((emb23 swapM : TripleM ι κ κ) * ·) he
  simp only [mul_add, mul_smul_comm, mul_assoc, hs] at h
  simp only [neg_smul] at h
  rw [ad_apply, smul_sub, mul_assoc _ (emb12 M)]
  exact by linear_combination (norm := abel) h

lemma map_deriv {f : ℝ → Mat ι} {M : Mat ι} {u : ℝ}
    (φ : Mat ι →ₐ[ℂ] Mat κ) (h : HasDerivAt f M u) :
    HasDerivAt (fun s => φ (f s)) (φ M) u := by
  let L := (φ.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt u h

theorem differentiated_ybe {R : ℝ → PairM ι κ} {P : ℝ → PairM κ κ}
    {H : PairM κ κ} {D : PairM ι κ} {u : ℝ}
    (hr : HasDerivAt R D u) (hp : P 0 = swapM)
    (hd : HasDerivAt P (-Complex.I • (swapM * H)) 0)
    (hy : ∀ e, emb12 (R u) * emb13 (R (u+e)) * emb23 (P e) =
      emb23 (P e) * emb13 (R (u+e)) * emb12 (R u)) :
    Complex.I • adM (emb23 H) (emb13 (R u) * emb12 (R u)) =
      emb13 D * emb12 (R u) - emb13 (R u) * emb12 D := by
  have hshift : HasDerivAt (fun s => R (u+s)) D (0 : ℝ) := by
    have h := hr.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add u) (by simp)
    simp only [one_smul, Function.comp_def] at h
    exact h
  have h₁ : HasDerivAt (fun s => emb13 (κ := κ) (R (u+s))) (emb13 D) 0 :=
    map_deriv (emb13Hom ι κ κ) hshift
  have h₂ : HasDerivAt (fun s => emb23 (ι := ι) (P s))
      (-Complex.I • (emb23 swapM * emb23 H)) 0 := by
    simpa only [map_smul, map_mul, emb23Hom_apply] using map_deriv (emb23Hom ι κ κ) hd
  have hleft := (h₁.const_mul (emb12 (R u))).fun_mul h₂
  have hright := (h₂.fun_mul h₁).mul_const (emb12 (R u))
  rw [funext hy] at hleft
  have h := hleft.unique hright
  rw [hp, add_zero] at h
  exact cancel_swap H (R u) D h

end Kpz.Yangian

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [NeZero d]
    [Fintype J] [Fintype K] {A : Rep G ι}
    {S : TensorSquare V J} {U : PairSpectrum A V K}
    {z : ℝ → J → ℂ} {r : ℝ → K → ℂ} {root : J} {k : K}

/-- The physical Sutherland relation. The auxiliary site may be any
irreducible spin with consistent scattering phases. -/
theorem physical_sutherland (hp : S.pair.Labels root z) (hs : S.ε root = 1)
    (ha : U.Labels k r) (u : ℝ) :
    let R := fun t => U.op (r t)
    let H := S.bond (fun j => (PairSpectrum.energy z j).re)
    Complex.I • adM (emb23 H) (emb13 (R u) * emb12 (R u)) =
      emb13 (deriv R u) * emb12 (R u) - emb13 (R u) * emb12 (deriv R u) := by
  apply differentiated_ybe (ha.op_differentiable u).hasDerivAt
    (TensorSquare.regular_at_zero hp hs) (TensorSquare.physical_deriv hp hs)
  intro e
  have he := yang_baxter ha.continuous_op ha.continuous_op hp.continuous_op
    ha.gate ha.gate hp.gate u 0 (-e)
  simp only [sub_zero, sub_neg_eq_add, zero_add] at he
  exact he

end Kpz.Yangian
