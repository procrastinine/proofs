module

public import Squeezing.AxialThermal
public import Squeezing.Rotational

@[expose] public section

/-!
# Thermal transfer along the spin ladder

Using the unnormalized transition intensities gives the planar spin
as the difference of two adjacent charge contributions. For an energy
which increases outwards the Gibbs weights decrease along each
outward step, so that the axial variance cannot exceed either of the
two planar second moments.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators Exchange HybridCasimir HybridQuench HybridGibbs Conjecture Axial
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {E m r : ι → ℝ}

theorem flux (d : Entries E m r) (w : ι → ℝ) (f : ℝ → ℝ) :
    (∑ i, w i * (r i * f (m i+1/2) - (r i+2*m i) * f (m i-1/2))) =
      ∑ i, ∑ j, d.a i j * ((w i - w j) * f (m i+1/2)) := by
  have he (i j : ι) : d.a i j * ((w i - w j) * f (m i+1/2)) =
      d.a i j * (w i * f (m i+1/2)) - d.a i j * (w j * f (m j-1/2)) := by
    by_cases h : d.a i j = 0
    · simp [h]
    · rw [show m j-1/2 = m i+1/2 by linarith [(d.jump i j h).2.1]]
      ring
  simp_rw [he,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => d.a i j * (w j * f (m j-1/2)))]
  simp_rw [←Finset.sum_mul,d.row,d.col]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem outward (d : Entries E m r) (F : ℝ → ℝ) (hf : Confining F 0)
    (β : ℝ) (hβ : 0 ≤ β) :
    2 * (∑ i, Real.exp (-β*(E i+F (m i))) * m i^2) ≤
      ∑ i, Real.exp (-β*(E i+F (m i))) * (r i+m i) := by
  let w (i : ι) := Real.exp (-β*(E i+F (m i)))
  have hn (i j : ι) : 0 ≤ d.a i j * ((w i-w j)*(m i+1/2)) := by
    by_cases hij : d.a i j = 0
    · rw [hij,zero_mul]
    obtain ⟨he,hm,_⟩ := d.jump i j hij
    have ho := hf (m i)
    simp only [zero_mul,sub_zero] at ho
    apply mul_nonneg (d.nonneg i j)
    dsimp [w]
    rw [he,hm]
    rcases lt_trichotomy (m i+1/2) 0 with h|h|h
    · apply mul_nonneg_of_nonpos_of_nonpos _ h.le
      apply sub_nonpos.mpr
      apply Real.exp_le_exp.mpr
      have ht : F (m i+1) ≤ F (m i) := by nlinarith
      nlinarith
    · rw [h,mul_zero]
    · apply mul_nonneg _ h.le
      apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      have ht : F (m i) ≤ F (m i+1) := by nlinarith
      nlinarith
  have h := flux d w (fun t => t)
  have hsum := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => hn i j))
  rw [←h] at hsum
  apply sub_nonneg.mp
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply le_trans hsum
  apply Finset.sum_le_sum
  intro i _
  dsimp [w]
  exact le_of_eq (by ring)

variable {N : ℕ}

private theorem intensity_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (X Y Q : V →L[ℂ] V) (hxy : X*Y - Y*X = Complex.I • Q) :
    (X - Complex.I • Y) * (X + Complex.I • Y) = X^2 + Y^2 - Q := by
  calc
    _ = X^2 + Y^2 + Complex.I • (X*Y - Y*X) := by
      simp only [mul_add,sub_mul,mul_smul_comm,smul_mul_assoc,smul_sub,smul_smul,
        Complex.I_mul_I,neg_one_smul,pow_two]
      abel
    _ = _ := by rw [hxy,smul_smul,Complex.I_mul_I,neg_one_smul,sub_eq_add_neg]

/-- The intensity $R^\ast R$ is the planar spin squared minus the charge. -/
theorem intensity (N : ℕ) :
    (jx N - Complex.I • transverse N 1 0) * (jx N + Complex.I • transverse N 1 0) =
      planar N - jz N :=
  intensity_eq _ _ _ (spin_algebra N).1

theorem planar_eigen {v : Space N} {t p : ℝ}
    (hm : jz N v = (t:ℂ) • v)
    (hr : ((jx N - Complex.I • transverse N 1 0) *
      (jx N + Complex.I • transverse N 1 0)) v = (p:ℂ) • v) :
    planar N v = ((p+t:ℝ):ℂ) • v := by
  rw [intensity] at hr
  change planar N v - jz N v = _ at hr
  rw [sub_eq_iff_eq_add.mp hr,hm,Complex.ofReal_add,add_smul]

theorem planar_gibbs {K : Op N} (B : OrthonormalBasis ι ℂ (Space N))
    (E m r : ι → ℝ) (hE : ∀ i, K (B i) = (E i:ℂ) • B i)
    (hm : ∀ i, jz N (B i) = (m i:ℂ) • B i)
    (hr : ∀ i, ((jx N - Complex.I • transverse N 1 0) *
      (jx N + Complex.I • transverse N 1 0)) (B i) = (r i:ℂ) • B i)
    (F : ℝ → ℝ) (β : ℝ) :
    gibbs (K + profile N F) (planar N) β =
      (∑ i, Real.exp (-β*(E i+F (m i)))*(r i+m i))/(∑ i, Real.exp (-β*(E i+F (m i)))) := by
  have hp (i : ι) : GuardHilbert.expval (planar N) (B i) = r i+m i :=
    level_expval _ _ _ (B.norm_eq_one i) (planar_eigen (hm i) (hr i))
  rw [gibbs_diagonal _ _ β B (fun i => E i+F (m i)) (profile_eigenbasis B E m hE hm F)]
  simp_rw [hp]

/-- A nondecreasing axial energy gives the static easy-plane inequality
without any lower bound on its curvature. -/
theorem easy_plane {K : Op N} (hK : Rotational K)
    (F : ℝ → ℝ) (hf : Confining F 0) (β : ℝ) (hβ : 0 ≤ β) :
    2 * gibbs (K + profile N F) ((jz N)^2) β ≤
      gibbs (K + profile N F) (planar N) β := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by simp [Space,finrank_euclideanSpace,Config]
  obtain ⟨B,E,m,r,hE,hm,hr,⟨d⟩⟩ := (spin_ladder N).spectrum hd hK.symmetric hK.z
    (hK.x.add_right (commute_scalar hK.y.symm _).symm)
  rw [square_gibbs B E m hE hm F β,planar_gibbs B E m r hE hm hr F β,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (outward d F hf β hβ)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

end Squeezing.QuarticThermal
