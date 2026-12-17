import Kpz.ThermalTransport.Volume

/-!
# Changing a conserved charge in a finite Gibbs weight

The exponential family used for a ring includes a tilt by a second
commuting charge. Differentiating its mean inserts the centered
charge as an ordinary product. Neither of the observables on the
right of that insertion needs to commute with the Hamiltonian.
-/

noncomputable section

open Matrix Kpz.ThermalState
open scoped Matrix.Norms.Frobenius

namespace Kpz.ThermalHierarchy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ}

def tilt (H : Matrix ι ι ℂ) (β : ℝ) (X : Matrix ι ι ℂ) (s : ℝ) :=
  β • H + s • X

omit [Fintype ι] [DecidableEq ι] in
theorem tilt_herm (hh : Hᴴ = H) (hx : Xᴴ = X) (β s : ℝ) :
    (tilt H β X s)ᴴ = tilt H β X s := by
  simp [tilt,hh,hx]

theorem tilt_weight (hc : Commute H X) (β s : ℝ) :
    weight (tilt H β X s) 1 = weight H β * weight X s := by
  simp only [tilt,weight,one_smul,neg_add,← smul_neg]
  exact Matrix.exp_add_of_commute _ _ ((hc.neg_left.neg_right.smul_left β).smul_right s)

theorem tilt_zero (β : ℝ) : weight (tilt H β X 0) 1 = weight H β := by
  simp [weight,tilt]

theorem tilt_gibbs (β : ℝ) (Y : Matrix ι ι ℂ) :
    gibbs (tilt H β X 0) 1 Y = gibbs H β Y := by
  rw [gibbs,partition,tilt_zero]
  rfl

variable (β : ℝ)

theorem tilt_deriv (hc : Commute H X) (s : ℝ) :
    HasDerivAt (fun b => weight (tilt H β X b) 1) (weight (tilt H β X s) 1 * (-X)) s := by
  simp_rw [tilt_weight hc,Matrix.mul_assoc]
  exact (hasDerivAt_weight X s).const_mul _

theorem tilt_Z_deriv (hc : Commute H X) (s : ℝ) :
    HasDerivAt (fun b => partition (tilt H β X b) 1)
      (-trace (weight (tilt H β X s) 1 * X)) s := by
  simpa only [partition,Matrix.mul_neg,trace_neg] using hasDerivAt_trace (tilt_deriv β hc s)

variable [Nonempty ι]

theorem tilt_mean_deriv (hh : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X)
    (Y : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun b => gibbs (tilt H β X b) 1 Y)
      (-connected (tilt H β X s) 1 X Y) s := by
  have ht := hasDerivAt_trace ((tilt_deriv β hc s).mul_const Y)
  have hn := partition_ne_zero _ 1 (tilt_herm hh hx β s)
  refine (ht.div (tilt_Z_deriv β hc s) hn).congr_deriv ?_
  simp only [connected,gibbs,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,trace_neg]
  field_simp
  ring

theorem tilt_real_deriv (hh : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X)
    (Y : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun b => (gibbs (tilt H β X b) 1 Y).re)
      (-(connected (tilt H β X s) 1 X Y).re) s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (tilt_mean_deriv β hh hx hc Y s)

theorem tilt_log_deriv (hh : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X) (s : ℝ) :
    HasDerivAt (fun b => Real.log (partition (tilt H β X b) 1).re)
      (-(gibbs (tilt H β X s) 1 X).re) s := by
  have ht := tilt_herm hh hx β s
  have he : ((partition (tilt H β X s) 1).re : ℂ) = partition (tilt H β X s) 1 := by
    apply Complex.ext <;> simp [partition_im _ _ ht]
  have hd : HasDerivAt (fun b => (partition (tilt H β X b) 1).re)
      (-(trace (weight (tilt H β X s) 1 * X)).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (tilt_Z_deriv β hc s)
  apply (hd.log (partition_pos _ _ ht).ne').congr_deriv
  rw [gibbs,← he,Complex.div_ofReal_re,Complex.ofReal_re,neg_div]

/-- A mixed insertion in the ordinary trace form. -/
theorem tilt_product (hh : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X) (Q J : Matrix ι ι ℂ)
    (hqx : Commute Q X) (L : ℝ) :
    HasDerivAt (fun b => (gibbs (tilt H β X b) 1 (Q * J)).re / L)
      (-(gibbs H β (Q * centered H β X * J)).re / L) 0 := by
  apply ((tilt_real_deriv β hh hx hc (Q * J) 0).div_const L).congr_deriv
  have hm : Commute Q (centered H β X) :=
    hqx.sub_right ((Commute.one_right _).smul_right _)
  rw [hm.eq, Matrix.mul_assoc, gibbs_centered_mul,connected,connected,
    tilt_gibbs,tilt_gibbs,tilt_gibbs]

end Kpz.ThermalHierarchy
