import Kpz.Transport.BondTail
noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology ENNReal
namespace Kpz.Transport

open Kpz.Setting Kpz.ZeroMomentum

theorem tendsto_Phi_atTop : Tendsto Phi atTop atTop := tendsto_atTop.mpr fun b => by
  filter_upwards [eventually_ge_atTop (2*(max 0 b)^2)] with L hL
  exact (le_max_right _ _).trans (Phi_ge (le_max_left _ _) hL)

theorem local_split_kernel {d : ℕ} [NeZero d] (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ=q) (hq0 : q ≠ 0) (hq : trace q = 0) (L t : ℝ) :
    bondVariance q t ≤ t^2*(localCurrent hqH hq0 hq (Icc (-exp (-L)) (exp (-L)))).toReal +
      ∫ ω in {ω : ℝ | exp (-L) ≤ |ω|}, kernT t ω ∂localCurrent hqH hq0 hq := by
  let μ := localCurrent hqH hq0 hq
  let s := {ω : ℝ | |ω| < exp (-L)}
  have hm : MeasurableSet s := measurableSet_lt continuous_abs.measurable measurable_const
  have hc : sᶜ = {ω : ℝ | exp (-L) ≤ |ω|} := by ext; simp [s]
  have hi := local_kernel_integrable hqH hq0 hq t
  have hh := integral_add_compl hm hi
  rw [hc] at hh
  have he := cut_kernel_formula hd hqH hq0 hq t
  rw [← he.2, ← he.1,← hh]
  refine add_le_add ?_ le_rfl
  calc _ ≤ ∫ _ in s, t^2 ∂μ := setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hm (fun _ _ => kernT_le _ _)
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact measureReal_mono (μ := localCurrent hqH hq0 hq) (show s ⊆ Icc (-exp (-L)) (exp (-L)) from fun x hx => abs_le.mp (le_of_lt hx))

theorem local_small_lower {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ l B : ℝ, 0 < l ∧ 0 ≤ B ∧ ∀ᶠ L in atTop, ∀ (q : Matrix (Fin d) (Fin d) ℂ) (hqH : qᴴ=q) (hq0 : q ≠ 0) (hq : trace q = 0),
      l*exp (-(4/3)*L-B*Phi L) ≤ ((localCurrent hqH hq0 hq) (Icc (-exp (-L)) (exp (-L)))).toReal := by
  obtain ⟨l,U,B,T,hl,hU,hB,hT,H⟩ := bond_growth_log d hd
  obtain ⟨V,C,hV,hC,R⟩ := local_tail_kernel hd
  let A := 3/2*(C+2*B+1)
  have hA : 0 < A := by dsimp [A]; linarith
  let P := 4/3*A+2*B
  have hP : 0 ≤ P := by dsimp [P]; linarith
  refine ⟨l/2,P,half_pos hl,hP,?_⟩
  obtain ⟨L₀,h₀⟩ := Phi_little_o (inv_pos.mpr hA)
  have hsm : ∀ᶠ L in atTop, 2*V/l ≤ exp (Phi L) := (tendsto_exp_atTop.comp tendsto_Phi_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (max T L₀),hsm] with L hL hR
  intro q hqH hq0 hq
  let τ := L + A*Phi L
  have hLT : T ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := hT.trans hLT
  have hΦ := Phi_nonneg L
  have hLτ : L ≤ τ := by dsimp [τ]; linarith [mul_nonneg hA.le hΦ]
  have hτ2 : τ ≤ 2*L := by
    have hh := mul_le_mul_of_nonneg_left (h₀ L ((le_max_right _ _).trans hL)) hA.le
    rw [← mul_assoc,mul_inv_cancel₀ hA.ne',one_mul] at hh
    dsimp [τ]; linarith
  have hΦτ : Phi τ ≤ 2*Phi L := (Phi_mono (hL0.trans hLτ) hτ2).trans (Phi_two_mul hL0)
  have hlo := (H q hqH hq0 hq τ (hLT.trans hLτ)).1
  have hcore : l*exp ((2/3)*L+(C+1)*Phi L) ≤ bondVariance q (exp τ) := by
    refine le_trans ?_ hlo
    apply mul_le_mul_of_nonneg_left _ hl.le; apply exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hΦτ hB
    dsimp [τ,A]; linarith
  have htail := R q hqH hq0 hq L (exp τ) hL0
  have hh := local_split_kernel hd hqH hq0 hq L (exp τ)
  let m := (localCurrent hqH hq0 hq (Icc (-exp (-L)) (exp (-L)))).toReal
  have hrem : V*exp ((2/3)*L+C*Phi L) ≤ l/2*exp ((2/3)*L+(C+1)*Phi L) := by
    change 2*V/l ≤ exp (Phi L) at hR
    rw [div_le_iff₀ hl] at hR
    rw [show (2/3)*L+(C+1)*Phi L=((2/3)*L+C*Phi L)+Phi L by ring,exp_add ((2/3)*L+C*Phi L) (Phi L)]
    have := mul_le_mul_of_nonneg_left hR (exp_pos ((2/3)*L+C*Phi L)).le
    linarith
  have hm : l/2*exp ((2/3)*L+(C+1)*Phi L) ≤ exp τ ^2*m := by
    change _ ≤ exp τ ^2*m+_ at hh
    linarith
  change _ ≤ m
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos τ))
  refine le_trans (le_of_eq ?_) hm
  dsimp only [τ]
  rw [sq,mul_left_comm (exp _*exp _) (l/2),← exp_add,← exp_add]
  congr 2; dsimp [P,A]; ring

end Kpz.Transport
namespace Kpz.Main

open Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]

theorem bond_current_window (hd : 2 ≤ d) :
    ∃ l C h₀ : ℝ, 0 < l ∧ l ≤ C ∧ 0 < h₀ ∧ ∀ (q : Matrix (Fin d) (Fin d) ℂ) (hqH : qᴴ=q) (hq0 : q ≠ 0)
    (hq : trace q=0) (h : ℝ), 0 < h → h ≤ h₀ →
    l*h^(4/3:ℝ)*exp (-C*Phi (log (1/h))) ≤ (localCurrent hqH hq0 hq (Icc (-h) h)).toReal ∧
    (localCurrent hqH hq0 hq (Icc (-h) h)).toReal ≤ C*h^(4/3:ℝ)*exp (C*Phi (log (1/h))) := by
  obtain ⟨U,B,hU,hB,H⟩ := local_small_upper hd
  obtain ⟨l,A,hl,hA,L⟩ := local_small_lower hd
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp L
  let C := max (max l U) (max A B)
  have hlC : l ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hUC : U ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨l,C,exp (-(max 0 L₀)),hl,hlC,exp_pos _,fun q hqH hq0 hq h hp hh => ?_⟩
  let ℓ := log (1/h)
  have he : exp (-ℓ) = h := by simp [ℓ,one_div,log_inv,exp_log hp]
  have hℓ : max 0 L₀ ≤ ℓ := by rw [← he,exp_le_exp] at hh; linarith
  have hΦ := Phi_nonneg ℓ
  have hpow : h^(4/3:ℝ) = exp (-(4/3)*ℓ) := by rw [← he,← exp_mul]; congr 1; ring
  obtain hh := h₀ ℓ ((le_max_right _ _).trans hℓ) q hqH hq0 hq
  have hh' := H q hqH hq0 hq ℓ ((le_max_left _ _).trans hℓ)
  rw [he] at hh hh'
  rw [hpow]
  change l*exp (-(4/3)*ℓ)*exp (-C*Phi ℓ) ≤ _ ∧ _ ≤ C*exp (-(4/3)*ℓ)*exp (C*Phi ℓ)
  simp only [mul_assoc,← exp_add]
  constructor
  · apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ hl.le; apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hAC hΦ; linarith
  · refine hh'.trans (mul_le_mul hUC (exp_le_exp.mpr ?_) (exp_pos _).le (hU.le.trans hUC))
    have := mul_le_mul_of_nonneg_right hBC hΦ; linarith

theorem bond_current_window_log_limit (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ=q) (hq0 : q ≠ 0)
    (hq : trace q=0) : Tendsto (fun h : ℝ => log ((localCurrent hqH hq0 hq (Icc (-h) h)).toReal)/log h)
      (𝓝[>] 0) (𝓝 (4/3)) := by
  obtain ⟨l,C,h₀,hl,hC,hh₀,H⟩ := bond_current_window hd
  let f := fun t : ℝ => (localCurrent hqH hq0 hq (Icc (-t⁻¹) t⁻¹)).toReal
  have ht : ∀ᶠ t : ℝ in atTop, l*t^(-(4/3):ℝ)*exp (-C*Phi (log t)) ≤ f t ∧
      f t ≤ C*t^(-(4/3):ℝ)*exp (C*Phi (log t)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop h₀⁻¹] with t htp hhi
    have hh := H q hqH hq0 hq t⁻¹ (inv_pos.mpr htp) ((inv_le_comm₀ htp hh₀).mpr hhi)
    simpa [f,one_div,Real.inv_rpow htp.le,Real.rpow_neg htp.le] using hh
  have hh := ((log_power_limit hl ht).neg).comp tendsto_inv_nhdsGT_zero
  simpa [Function.comp_def,f,log_inv,div_neg] using hh
end Kpz.Main
