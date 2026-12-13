import Kpz.Profile.WaveContactUniform
import Kpz.Profile.ScatterShiftMoment

/-!
# Separating the edge of the charge spectrum

Only the small eigenvalues of the total spin can amplify the shift
near the strip boundary. Splitting the spectrum at seven halves
balances the counting estimate there with the inverse moment on the
rest of the spectrum.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Experiment Finset

namespace Kpz.Profile.Scatter.Ward

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {t : ℝ}

private lemma spectral_split (ht : |t| < 1) {r : ℝ} (hr : 1 ≤ |r|) :
    ((r-t)⁻¹)^2 ≤ (7/5)^2 * (r^2)⁻¹ +
      (if |r| ≤ 7/2 then (1:ℝ) else 0)/(1-|t|)^2 := by
  have hδ := sub_pos.mpr ht
  have hs := shift_distance ht hr
  have hrt := hδ.trans_le hs
  rw [← sq_abs,abs_inv,inv_pow]
  split_ifs with h
  · rw [one_div]
    exact (one_div_le_one_div_of_le (by positivity : 0 < (1-|t|)^2)
      (pow_le_pow_left₀ hδ.le hs 2) |>.trans_eq (one_div _)).trans'
        (by rw [one_div]) |>.trans (le_add_of_nonneg_left (by positivity))
  · rw [zero_div,add_zero,← sq_abs r,← inv_pow,← inv_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hb : 0 < |r| := by linarith
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ hrt hb]
    linarith [abs_sub_abs_le_abs_sub r t]

lemma resolvent_inverse_split {Z M : Matrix ι ι ℂ}
    (hZ : Z.IsHermitian) (hg : AwayFromZero Z)
    (hu : IsUnit Z) (ht : |t| < 1) (hm : M*(Z-(t:ℂ) • 1) = 1) :
    hn M ^ 2 ≤ (7/5)^2 * hn (Ring.inverse Z)^2 +
      (∑ i, if |hZ.eigenvalues i| ≤ 7/2 then (1:ℝ) else 0)/(1-|t|)^2 := by
  have hh : inChargeBasis hZ (Z-(t:ℂ) • 1) =
      diagonal (fun i => ((hZ.eigenvalues i-t:ℝ):ℂ)) := by
    rw [map_sub,map_smul,map_one,inChargeBasis_charge]
    ext i j
    by_cases he : i = j
    · subst j
      simp
    simp [he]
  rw [inverse_hn hZ _ hh hm,inverse_square hZ hu,Finset.mul_sum,
    Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => spectral_split ht ?_
  have hv := hZ.mulVec_eigenvectorBasis i
  have hn := (WithLp.ofLp_eq_zero 2).ne.mpr (hZ.eigenvectorBasis.orthonormal.ne_zero i)
  exact hg _ hn (hZ.eigenvalues i) (by rw [Complex.coe_smul]; exact hv)

open RectangleModule

lemma total_split {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (ht : |t| < 1)
    {M : Matrix ((ι × ι) × Fin d) ((ι × ι) × Fin d) ℂ}
    (hm : M*(R.totalSpin-(t:ℂ) • 1) = 1) :
    normalizedHS M ^ 2 ≤
      392*d*(Real.log (2*(s:ℝ)) + 1/(1-|t|)^2)/(s:ℝ)^2 := by
  obtain ⟨hu,hb⟩ := paired_inverse_uniform R R ha₀ ha hs le_rfl (Nat.le_succ _)
  change normalizedHS (Ring.inverse R.totalSpin)^2 ≤ _ at hb
  have hh := R.total_hermitian ha.le
  have hx := resolvent_inverse_split hh (R.total_gap ha₀ ha) hu ht hm
  have hc := paired_count R R ha hs le_rfl (Nat.le_succ _) hh (J := 7/2) (by norm_num)
  let N := (Fintype.card ((ι × ι) × Fin d):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have ht' := sub_pos.mpr ht
  rw [normalizedHS,div_pow,Real.sq_sqrt (by positivity)] at hb ⊢
  have hb' := (div_le_iff₀ hN).mp hb
  apply (div_le_iff₀ hN).mpr
  refine hx.trans ((add_le_add (mul_le_mul_of_nonneg_left hb' (by positivity : (0:ℝ) ≤ (7/5)^2))
    (div_le_div_of_nonneg_right hc (sq_nonneg (1-|t|)))).trans_eq ?_)
  unfold N
  field_simp
  ring

end Kpz.Profile.Scatter.Ward
