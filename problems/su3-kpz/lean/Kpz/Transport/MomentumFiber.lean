import Kpz.Transport.MomentumDuhamel
import Kpz.Transport.MomentumPackets
import Kpz.Transport.ClockConsequences

/-! Physical momentum-to-zero current comparison and the single-clock error. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The finite-volume centered Fourier difference passes to the strong thermodynamic limit. -/
theorem infinite_conj_centered (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(siteConj k (U (d:=d) t)-U t)+(siteConj (-k) (U t)-U t)‖ ≤ 4*Dk k^2*t+16*Dk k^2*t^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let V := fun n : ℕ => UΛ (d:=d) (-(n : ℤ)) (2*n+1) t
  have hV := (swapBond d).tendsto_UΛ t v
  have hC (j : ℝ) : Tendsto (fun n => siteConj j (V n) v) atTop (𝓝 (siteConj j (U t) v)) :=
    ((siteGauge j).continuous.tendsto _).comp ((swapBond d).tendsto_UΛ t (siteGauge (-j) v))
  apply le_of_tendsto (((hC k).sub hV).add ((hC (-k)).sub hV)).norm
  filter_upwards with n
  let B := (siteConj k (V n)-V n)+(siteConj (-k) (V n)-V n)
  exact (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right (finite_conj_centered _ _ k ht) (norm_nonneg v))

/-- The Fourier current correlation has a uniform second difference at zero momentum. -/
theorem current_charFun_second_difference (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(charFun (Ik q k) t + charFun (Ik q (-k)) t)/2 - charFun (Ik q 0) t‖
      ≤ 4*Dk k^2*t+16*Dk k^2*t^2 := by
  let B := (siteConj k (U (d:=d) t)-U t)+(siteConj (-k) (U t)-U t)
  let C := 4*Dk k^2*t+16*Dk k^2*t^2
  let f := fun j => wf (U t) j (xa q) (xa q)
  have hf (j : ℝ) : Tendsto (f j) UF (𝓝 (charFun (Ik q j) t)) := by
    rw [charFun_current_anchor]
    exact tendsto_ulim (bdd_wf _ _ xa_mem xa_mem)
  have h := (((hf k).add (hf (-k))).div_const 2).sub (hf 0)
  apply le_of_tendsto h.norm
  apply UF_le
  filter_upwards [ev_unit] with r hr
  let y := Jz 0 r (xa q)
  have hpair : (f k r+f (-k) r)/2 -f 0 r = ⟪y,B y⟫_ℂ/2 := by
    dsimp only [f]
    rw [wf_siteConj k _ hr.1.le hr.2 xa_mem,wf_siteConj (-k) _ hr.1.le hr.2 xa_mem]
    simp only [wf,B,y,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,inner_add_right,inner_sub_right]
    ring
  have hn : ‖y‖^2 = 2 := by
    dsimp only [y]; rw [norm_Jz _ hr.1.le hr.2 xa_mem,xa,LinearIsometryEquiv.norm_map,norm_xv hH h0 htr,
      Real.sq_sqrt (by norm_num)]
  have HB : ‖B‖ ≤ C := infinite_conj_centered k ht
  have hi := (norm_inner_le_norm (𝕜:=ℂ) y (B y)).trans (mul_le_mul_of_nonneg_left
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right HB (norm_nonneg _))) (norm_nonneg _))
  change ‖(f k r+f (-k) r)/2 -f 0 r‖ ≤ C
  rw [hpair,norm_div]; norm_num
  nlinarith only [hi,congrArg (fun v : ℝ => C*v) hn]

/-- The all-momentum, all-time relaxation error with the explicit cubic and quartic constants. -/
theorem physical_single_clock_error (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k t : ℝ) (ht : 0 ≤ t) :
    |departure q k t-Dk k^2/2*(∑' x : ℤ, (x:ℝ)^2*ct q t x)| ≤
      Dk k^4*((2/3)*t^3+(4/3)*t^4) :=
  departure_clock_error_of_charFun hd hH h0 htr k t ht
    (fun u hu => current_charFun_second_difference hd hH h0 htr k hu.1)

/-- All short-clock conclusions hold with constants uniform over normalized charges. -/
theorem physical_single_clock (hd : 2 ≤ d) :
    ∃ c t₁ : ℝ, 0 < c ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      (∀ k t : ℝ, t₁ ≤ t → Dk k^2*t^3 ≤ c*log t → c*Dk k^2*t*log t ≤ departure q k t) ∧
      (∀ r : ℝ, 0 < r → r ≤ 2/3 → SingleClockRay q c r) := by
  obtain ⟨c,t₁,hc,H⟩ := single_clock_consequences hd
  exact ⟨c,t₁,hc,fun q hH h0 htr => H q hH h0 htr (physical_single_clock_error hd hH h0 htr)⟩

end Kpz.Transport

