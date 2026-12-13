module

public import Squeezing.GraphEnergySharpParallel

@[expose] public section

/-!
# A Bessel estimate for the disturbance of previously measured modes

One cannot estimate each earlier variance by its worst case and then sum.
Instead we apply the spatial Bessel bound to the vectors of commutators.
This keeps the total disturbance linear in the number of measured modes.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {A : Single}
  {v : ι → Fin N → ℝ} {L : ℝ} {u : Fin N → ℝ} {P : κ → Op N}

theorem Frame.complex (h : Frame v L) (x : Fin N → ℂ) :
    ∑ i, ‖∑ j, (v i j:ℂ) * x j‖^2 ≤ L * ∑ j, ‖x j‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,←sq,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Finset.sum_add_distrib,mul_add]
  exact add_le_add (h.bessel fun j => (x j).re) (h.bessel fun j => (x j).im)

theorem Frame.hilbert (h : Frame v L) (x : Fin N → Space N) :
    ∑ i, ‖∑ j, (v i j:ℂ) • x j‖^2 ≤ L * ∑ j, ‖x j‖^2 := by
  obtain ⟨b,_,_⟩ := eigenbasis (1:Op N) (self_one N)
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun l _ =>
    h.complex fun j => inner ℂ (b l) (x j)
  rw [Finset.sum_comm,←Finset.mul_sum,Finset.sum_comm (f:=fun l j => ‖inner ℂ (b l) (x j)‖^2)] at hs
  simp_rw [←inner_smul_right,←inner_sum,b.sum_sq_norm_inner_right] at hs
  exact hs

theorem spin_sq (ha : Axis A) (i : Fin N) (w : Space N) :
    ‖site A i w‖^2 = (1/4:ℝ) * ‖w‖^2 := by
  rw [←square_form (ha.site_star i),ha.site_square,←eval_one w]
  simp only [expval,smul_apply,inner_smul_right,
    show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]

theorem Localized.commutator (hp : Localized P u) (ha : Axis A) (i : Fin N)
    (w : Space N) :
    ∑ n, ‖site A i (P n w) - P n (site A i w)‖^2 ≤ 4*u i ^ 2 * ‖w‖^2 := by
  let S := site A i
  have hs (n) : inner ℂ (S (P n w)) (P n (S w)) =
      inner ℂ ((P n * S * P n) w) (S w) := (hp.symmetric n _ _).symm
  have he (n) : ‖S (P n w) - P n (S w)‖^2 =
      (1/4:ℝ)*‖P n w‖^2 - 2*(inner ℂ ((P n*S*P n) w) (S w)).re + ‖P n (S w)‖^2 := by
    rw [norm_sub_sq (𝕜:=ℂ),hs,show ‖S (P n w)‖^2 = _ from spin_sq ha i _]
    rfl
  change (∑ n, ‖S (P n w) - P n (S w)‖^2) ≤ _
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    hp.parseval,←Complex.re_sum,←sum_inner,←sum_apply]
  have hh : ‖S - channel P S‖ ≤ 4*u i ^ 2 := by rw [norm_sub_rev]; exact hp.single ha i
  have hu : (inner ℂ ((S-channel P S) w) (S w)).re ≤
      (4*u i ^ 2*‖w‖)*(1/2*‖w‖) := by
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (((S-channel P S).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
        ((S.le_opNorm w).trans (mul_le_mul_of_nonneg_right (ha.site_norm i) (norm_nonneg _)))
        (norm_nonneg _) (by positivity)))
  have hx : (inner ℂ (S w) (S w)).re = ‖S w‖^2 := Ward.norm_square _
  rw [sub_apply,inner_sub_left,Complex.sub_re,hx] at hu
  change (1/4:ℝ)*‖w‖^2 - 2*(inner ℂ (channel P S w) (S w)).re + ‖S w‖^2 ≤ _
  linarith only [hu,show ‖S w‖^2 = _ from spin_sq ha i w]

theorem row_commutation (A : Single) (u : Fin N → ℝ) (B : Op N) (w : Space N) :
    row A u (B w) - B (row A u w) =
      ∑ j, (u j:ℂ) • (site A j (B w) - B (site A j w)) := by
  simp only [row,sum_apply,smul_apply,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]

theorem Frame.commutator (hv : Frame v L) (hl : 0 ≤ L) (hp : Localized P u) (ha : Axis A)
    (w : Space N) :
    (∑ i, ∑ n, ‖row A (v i) (P n w) - P n (row A (v i) w)‖^2) ≤
      L * (4 * (∑ j, u j ^ 2) * ‖w‖^2) := by
  rw [Finset.sum_comm]
  simp_rw [row_commutation]
  refine (Finset.sum_le_sum fun n _ => hv.hilbert
    (fun j => site A j (P n w) - P n (site A j w))).trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ hl
  refine (Finset.sum_le_sum fun j _ => hp.commutator ha j w).trans ?_
  rw [←Finset.sum_mul,←Finset.mul_sum]

end Squeezing.GraphEnergy.Sharp
