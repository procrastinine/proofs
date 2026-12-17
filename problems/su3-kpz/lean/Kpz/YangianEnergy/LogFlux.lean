import Kpz.YangianEnergy.BondFlux

/-!
# Differentiating the flux of a logarithmic derivative

If a derivation on matrices acts by multiplication on a transfer
matrix to order n+1, its action on the logarithmic derivative is
determined through order n. The commutator in the resulting flux
accounts for the derivative of the inverse matrix.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace Periodic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T G R : ℝ → Mat ι} {n : ℕ}

def logFlux (R G : ℝ → Mat ι) (u : ℝ) : Mat ι :=
  deriv R u + adM (R u) (G u)

lemma smooth_logFlux (hR : Smooth R) (hG : Smooth G) : Smooth (logFlux R G) :=
  (smooth_deriv hR).add ((hR.mul hG).sub (hG.mul hR))

omit [DecidableEq ι] in
lemma move_linear (D : Mat ι →ₗ[ℝ] Mat ι) (hT : Smooth T) :
    deriv (fun t => D (T t)) = fun t => D (deriv T t) := by
  funext t
  exact (D.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (smooth_diff hT t)).deriv

theorem logFlux_same (D : Mat ι →ₗ[ℝ] Mat ι) (hd : ∀ X Y, D (X * Y) = D X * Y + X * D Y)
    (hT : Smooth T) (hG : Smooth G) (hR : Smooth R) (hu : IsUnit (T 0))
    (ht : Same n (deriv T) (fun t => G t * T t))
    (hr : Same (n+1) (fun t => D (T t)) (fun t => R t * T t)) :
    Same n (fun t => D (G t)) (logFlux R G) := by
  have ha := (ht.symm.linear (hG.mul hT) (smooth_deriv hT) D).trans
    (Same.trans (Same.of_eq (fun t => (congrFun (move_linear D hT) t).symm)) hr.diff)
  have hb := (hr.mono (show n ≤ n+1 by omega)).left (smooth_linear D hT) (hR.mul hT) hG
  have hc := ha.sub hb (smooth_linear D (hG.mul hT)) (smooth_deriv (hR.mul hT))
    (hG.mul (smooth_linear D hT)) (hG.mul (hR.mul hT))
  have he := ht.left (smooth_deriv hT) (hG.mul hT) hR
  let F := fun t => deriv R t * T t - G t * (R t * T t)
  have hf : Smooth F := ((smooth_deriv hR).mul hT).sub (hG.mul (hR.mul hT))
  have hg := he.add (Same.refl F) (hR.mul (smooth_deriv hT)) (hR.mul (hG.mul hT)) hf hf
  refine Same.cancel_right (p := T) ?_ (smooth_linear D hG) (smooth_logFlux hR hG) hT hu
  refine Same.trans (Same.of_eq ?_) (hc.trans (Same.trans (Same.of_eq ?_) (hg.trans (Same.of_eq ?_))))
  · intro t
    rw [hd, add_sub_cancel_right]
  · intro t
    have h := ((smooth_diff hR t).fun_mul (smooth_diff hT t)).deriv
    erw [h]
    unfold F
    abel
  · intro t
    unfold F logFlux
    rw [ad_apply, add_mul, sub_mul, mul_assoc, mul_assoc]
    abel

lemma logFlux_sub (hR : Smooth R) (hT : Smooth T) (G : ℝ → Mat ι) (u : ℝ) :
    logFlux (fun t => R t - T t) G u = logFlux R G u - logFlux T G u := by
  have h := ((smooth_diff hR u).sub (smooth_diff hT u)).deriv
  simp only [logFlux, ad_apply, sub_mul, mul_sub]
  erw [h]
  abel

lemma logFlux_sum {κ : Type*} [Fintype κ] (R : κ → ℝ → Mat ι) (h : ∀ i, Smooth (R i)) :
    (fun t => ∑ i, logFlux (R i) (fun s => ∑ j, R j s) t) =
      deriv (fun s => ∑ i, R i s) := by
  funext t
  have e := iteratedDeriv_fun_sum (f := R) (I := univ) (fun i _ => smooth_at (h i) 1 t)
  simp only [iteratedDeriv_one] at e
  simp only [logFlux, ad_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sub_self, add_zero]
  exact e.symm

end Periodic

end Kpz.Yangian
