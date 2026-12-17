import Kpz.ThermalState.Response

/-!
# Passing from a finite Yangian identity to the susceptibility integral

The error bound keeps the four local contributions separate. The
interior two-point sum is compared with the bulk susceptibility. The
other terms measure an end spin against the current, an end spin
against a centred energy times a charge, and the energy outside the
interior against the crossing pairs. No thermodynamic limit of the
ordered charge itself is needed.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean of the susceptibility on the segment from zero to `β`. -/
def meanSusceptibility (χ : ℝ → ℝ) (β : ℝ) := ∫ v in (0:ℝ)..1, χ (v*β)

theorem meanSusceptibility_pos {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hn : ∀ b, 0 ≤ χ b) (h₀ : 0 < χ 0) (β : ℝ) :
    0 < meanSusceptibility χ β := by
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (hχ.comp (continuous_id.mul continuous_const)).continuousOn
  · exact fun x _ => hn _
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa⟩

theorem norm_unit_integral_le {f : ℝ → ℂ} {δ : ℝ}
    (h : ∀ v ∈ Set.Icc (0:ℝ) 1, ‖f v‖ ≤ δ) :
    ‖∫ v in (0:ℝ)..1, f v‖ ≤ δ := by
  have hh : ∀ v ∈ Ι (0:ℝ) 1, ‖f v‖ ≤ δ := by
    rw [Set.uIoc_of_le zero_le_one]
    exact fun v hv => h v ⟨hv.1.le,hv.2⟩
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem norm_stripMoment_le {H A B : Matrix ι ι ℂ} {β δ : ℝ}
    (h : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖strip H β A B u‖ ≤ δ) :
    ‖stripMoment H β A B‖ ≤ δ := by
  apply norm_unit_integral_le
  intro u hu
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (h u hu)

variable {H Q Y h e d : Matrix ι ι ℂ} {σ β a b c w : ℝ} {χ : ℝ → ℝ}

theorem response_error
    (hE : spinDeriv H Y = (σ:ℂ) • e) (hD : spinDeriv h Y = (σ:ℂ) • d)
    (hI : ‖gibbs H β (d*Q) - (χ β:ℂ)‖ ≤ a)
    (hB : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖strip H β e (centered H β h * Q) u‖ ≤ b)
    (hO : ‖connected H β (H-h) (spinDeriv Q Y)‖ ≤ c) :
    ‖response H Q Y β - (σ:ℂ) * (χ β:ℂ)‖ ≤ |σ| * a + |β| * (|σ| * b) + c := by
  rw [response_of_ends H Q Y h β hE hD, sub_right_comm, sub_right_comm (a := (σ:ℂ) * _),
    ← mul_sub]
  refine norm_sub_le_of_le (norm_sub_le_of_le ?_ ?_) hO
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hI (abs_nonneg _)
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_unit_integral_le hB) (abs_nonneg _)) (abs_nonneg _)

/-- A finite-size error estimate for the ordinary product `E(jY)`.
No division by the inverse temperature is needed at the trace. -/
theorem overlap_error [Nonempty ι] (hH : Hᴴ = H)
    (hE : spinDeriv H Y = (σ:ℂ) • e) (hD : spinDeriv h Y = (σ:ℂ) • d)
    (hχ : Continuous χ)
    (hI : ∀ v ∈ Set.Icc (0:ℝ) 1, ‖gibbs H (v*β) (d*Q) - (χ (v*β):ℂ)‖ ≤ a)
    (hB : ∀ v ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      ‖strip H (v*β) e (centered H (v*β) h * Q) u‖ ≤ b)
    (hO : ∀ v ∈ Set.Icc (0:ℝ) 1, ‖connected H (v*β) (H-h) (spinDeriv Q Y)‖ ≤ c)
    (hJ : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖strip H β e (current H Q) u‖ ≤ w) :
    ‖overlap H Q Y β - (σ:ℂ) * meanSusceptibility χ β‖ ≤
      |σ| * a + |β| * (|σ| * b) + c + |β| * (|σ| * w) := by
  have hr : Continuous (fun v : ℝ => response H Q Y (v*β)) :=
    (continuous_response H Q Y hH).comp (continuous_id.mul continuous_const)
  have hs : Continuous (fun v : ℝ => (σ:ℂ) * (χ (v*β) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (hχ.comp (continuous_id.mul continuous_const)))
  rw [overlap_integral H Q Y β hH, hE, stripMoment_smul, sub_right_comm]
  refine norm_sub_le_of_le ?_ ?_
  · rw [meanSusceptibility, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hr.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
    apply norm_unit_integral_le
    intro v hv
    refine (response_error hE hD (hI v hv) (hB v hv) (hO v hv)).trans ?_
    have hb : 0 ≤ b := (norm_nonneg _).trans (hB v hv 0 ⟨le_rfl, zero_le_one⟩)
    rw [abs_mul, abs_of_nonneg hv.1]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg β) hv.2
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_stripMoment_le hJ) (abs_nonneg _)) (abs_nonneg _)



section Sequence

variable {V : ℕ → Type*} [∀ N, Fintype (V N)] [∀ N, DecidableEq (V N)]
  [∀ N, Nonempty (V N)]
  {H Q Y h e d : (N : ℕ) → Matrix (V N) (V N) ℂ}
  {ε : ℕ → ℝ}

theorem tendsto_overlap_of_ends {a b c w : ℕ → ℝ}
    (hH : ∀ N, (H N)ᴴ = H N)
    (hE : ∀ N, spinDeriv (H N) (Y N) = (σ:ℂ) • e N)
    (hD : ∀ N, spinDeriv (h N) (Y N) = (σ:ℂ) • d N)
    (hχ : Continuous χ) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (hI : ∀ᶠ N in atTop, ∀ v ∈ Set.Icc (0:ℝ) 1,
      ‖gibbs (H N) (v*β) (d N * Q N) - (χ (v*β):ℂ)‖ ≤ a N)
    (hB : ∀ᶠ N in atTop, ∀ v ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      ‖strip (H N) (v*β) (e N) (centered (H N) (v*β) (h N) * Q N) u‖ ≤ b N)
    (hO : ∀ᶠ N in atTop, ∀ v ∈ Set.Icc (0:ℝ) 1,
      ‖connected (H N) (v*β) (H N-h N) (spinDeriv (Q N) (Y N))‖ ≤ c N)
    (hJ : ∀ᶠ N in atTop, ∀ u ∈ Set.Icc (0:ℝ) 1,
      ‖strip (H N) β (e N) (current (H N) (Q N)) u‖ ≤ w N) :
    Tendsto (fun N => overlap (H N) (Q N) (Y N) β) atTop
      (𝓝 ((σ:ℂ) * meanSusceptibility χ β)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₁ := ha.const_mul |σ|
  have h₂ := (hb.const_mul |σ|).const_mul |β|
  have h₃ := (hw.const_mul |σ|).const_mul |β|
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun N => |σ| * a N + |β| * (|σ| * b N) + c N + |β| * (|σ| * w N)) ?_ ?_
  · filter_upwards [hI, hB, hO, hJ] with N hi hu ho hj
    exact overlap_error (hH N) (hE N) (hD N) hχ hi hu ho hj
  · simpa only [mul_zero, add_zero] using (((h₁.add h₂).add hc).add h₃)

omit [∀ N, Nonempty (V N)] in
/-- For any Hamiltonian, the limiting response to the cut rotation is
`β` times the static current overlap if imaginary-time correlations with
the derivative of the ordered charge vanish. -/
theorem tendsto_crossing_of_overlap {L : ℂ}
    (hL : Tendsto (fun N => overlap (H N) (Q N) (Y N) β) atTop (𝓝 L))
    (hε : Tendsto ε atTop (𝓝 0))
    (hJ : ∀ᶠ N in atTop, ∀ u ∈ Set.Icc (0:ℝ) 1,
      ‖strip (H N) β (spinDeriv (H N) (Y N)) (current (H N) (Q N)) u‖ ≤ ε N) :
    Tendsto (fun N => gibbs (H N) β (spinDeriv (Q N) (Y N))) atTop (𝓝 ((β:ℂ) * L)) := by
  have hm : Tendsto (fun N => stripMoment (H N) β (spinDeriv (H N) (Y N))
      (current (H N) (Q N))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hJ.mono fun _ h => norm_stripMoment_le h) hε
  simp_rw [← kubo_current, kubo_to_gibbs]
  simpa only [mul_zero, add_zero, overlap] using
    (hL.add (hm.const_mul (Complex.I * (β:ℂ)))).const_mul (β:ℂ)

end Sequence
end Kpz.ThermalState
