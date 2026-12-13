module

public import Quench.Protocol.DetectorEcho

/-!
# Uniform endpoint remainder for detector recovery

The extra pulse has a first-order expansion with remainder of
order three halves minus the moment exponent. This exponent
is attained for both signs of the pulse. The estimate depends
on strength and variation bounds even when the number of
switches varies with the dimension.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

theorem signed_remainder {f g : ℝ → ℂ} {a : ℂ} {K q : ℝ}
    (hk : 0 ≤ K) (hq : 0 ≤ q) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, ‖g t - a‖ ≤ K * |t|^q) (s : ℝ) :
    ‖f s - (f 0 + (s:ℂ)*a)‖ ≤ K * |s|^(q+1) := by
  let F := fun t : ℝ => f t - (t:ℂ)*a
  have hd (t) : HasDerivAt F (g t - a) t := by
    have hh : HasDerivAt (fun u : ℝ => (u:ℂ)*a) a t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.mul_const a
    exact (hf t).sub hh
  have hu (t) (ht : t ∈ uIcc 0 s) : ‖g t - a‖ ≤ K * |s| ^ q := by
    refine (hg t).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) ?_ hq) hk)
    rcases mem_uIcc.mp ht with hh|hh
    · rw [abs_of_nonneg hh.1,abs_of_nonneg (hh.1.trans hh.2)]
      exact hh.2
    rw [abs_of_nonpos hh.2,abs_of_nonpos (hh.1.trans hh.2)]
    exact neg_le_neg hh.1
  have he := (convex_uIcc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hu left_mem_uIcc right_mem_uIcc
  rw [show F s - F 0 = f s - (f 0 + (s:ℂ)*a) by unfold F; push_cast; ring,
    sub_zero,Real.norm_eq_abs,mul_assoc,← Real.rpow_add_one' (abs_nonneg s) (show q+1≠0 by linarith)] at he
  exact he

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {T : H →ₗ[ℂ] H}
    {v : Columns J H} {C b D M : ℝ}

theorem ReadingBound.endpoint (h : ReadingBound ρ T C b) (hv : BoundedState ρ D v)
    (hm : 0 ≤ M) (hf : FreeDisplacement ρ M v) (s : ℝ) :
    ‖detectorEcho ρ h.symmetry v s - (1-I*(s:ℂ)*detector T v)‖ ≤
      endpointScale D C b M * |s|^(3/2-b) := by
  have hq : 0 ≤ (1-2*b)/2 := by linarith [h.threshold]
  have hi (t : ℝ) : ‖-I * insertedReading ρ h.symmetry v t - -I * detector T v‖ ≤
      endpointScale D C b M * |t|^((1-2*b)/2) := by
    rw [← mul_sub,norm_mul,norm_neg,norm_I,one_mul]
    exact h.inserted hv hm hf _
  have he := signed_remainder (endpointScale_nonnegative (hv.nonnegative h.faithful)
      h.nonnegative b M) hq (detectorEcho_deriv ρ h.symmetry v) hi s
  rwa [detectorEcho_zero _ _ hv.1,show (1-2*b)/2+1 = 3/2-b by ring,
    show 1+(s:ℂ)*(-I*detector T v)=1-I*(s:ℂ)*detector T v by ring] at he

variable {κ : Type*} [Fintype κ] {X : κ → H →ₗ[ℂ] H} {K : κ → ℝ}
    {R V P p : ℝ} {n : ℕ} {c : ℕ → κ → ℝ} {σ : Density H}

omit [Fintype J] in
theorem prepared_endpoint (hX : ∀ j, (X j).IsSymmetric) (h : SourceBound ρ X K b)
    (hc : SwitchBound c n R V) (hd : ‖c 0‖ ≤ P) (hg : GibbsShift ρ σ (field X (c 0)) (-1) p)
    (t : ℕ → ℝ) (hT : ReadingBound ρ T C b) (s : ℝ) :
    let y := train ρ hX c t σ.purify n
    let d := drivenCap K b P R V
    ‖detectorEcho ρ hT.symmetry y s - (1-I*(s:ℂ)*detector T y)‖ ≤
      endpointScale d C b (insertionScale K b R d V) * |s|^(3/2-b) := by
  have hv := h.prepared_train hX t hc hd hg n le_rfl
  have hm := h.insertionScale_nonnegative ((norm_nonneg _).trans (hc.strength _ le_rfl))
    (hv.nonnegative h.faithful) ((Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hc.variation)
  exact hT.endpoint hv hm (prepared_displacement hX t h hc hd hg) s

end Quench.Protocol
end
