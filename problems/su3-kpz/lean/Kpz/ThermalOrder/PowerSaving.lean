import Kpz.ThermalOrder.Suppression

/-!
# A power saving without scattering operators

Conserved ordered pairs whose coefficients span all charges bound the current of each charge at low frequencies by a power of the frequency, uniformly in the wave number. The response of the current on the
time scale `T` is then at most a power of `T` smaller than one, and the second moment grows more slowly than the square of the time by a power.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open scoped Topology

namespace Suppressed
variable {X : Spectrum} {δ : ℝ}

theorem mono (h : Suppressed X δ) {δ' : ℝ} (hδ : δ' ≤ δ) : Suppressed X δ' := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun k v hv hv₁ => (h k v hv hv₁).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hv hv₁ hδ) hC)⟩

/-- The response of the current on the time scale `T`. -/
theorem diffusivity (h : Suppressed X δ) (hδ' : δ ≤ 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → X.diffusivity T ≤ C*T^(1-δ/2) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨M,hM,hm⟩ := X.currentBound
  refine ⟨C+M,by positivity,fun T hT => ?_⟩
  have hT₀ : 0 < T := by linarith
  let w := T^(-(1/2):ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos hT₀ _
  have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hw₂ : T*w^2 = 1 := by
    simp only [w]
    rw [← Real.rpow_natCast,← Real.rpow_mul hT₀.le]
    norm_num [Real.rpow_neg_one,hT₀.ne']
  have h₁ : X.diffusivity T ≤ T*X.currentMass 0 w+T/(T^2*w^2)*(X.I 0).real Set.univ := by
    refine Spectrum.split_window 0 (by fun_prop) (fun ω => by positivity) (fun ω => div_le_self hT₀.le (by nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg ω)])) (by positivity) fun ω hω => ?_
    refine div_le_div_of_nonneg_left hT₀.le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left (Spectrum.outside hw hω) (sq_nonneg T)
    linarith
  have h₂ : T/(T^2*w^2) = 1 := by rw [show T^2*w^2 = T*(T*w^2) by ring,hw₂,mul_one,div_self hT₀.ne']
  have h₃ : T*w^δ = T^(1-δ/2) := by
    simp only [w]
    calc _ = T^(1:ℝ)*T^(-(1/2)*δ) := by rw [Real.rpow_one,← Real.rpow_mul hT₀.le]
      _ = _ := by
        rw [← Real.rpow_add hT₀]
        congr 1
        ring
  have h₄ : 1 ≤ T^(1-δ/2) := Real.one_le_rpow hT (by linarith)
  calc _ ≤ T*(C*w^δ)+1*M := by
        rw [h₂] at h₁
        exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (h 0 w hw hw₁) hT₀.le) (mul_le_mul_of_nonneg_left (hm 0) zero_le_one))
    _ = C*T^(1-δ/2)+M*1 := by rw [← h₃]; ring
    _ ≤ C*T^(1-δ/2)+M*T^(1-δ/2) := by gcongr
    _ = _ := by ring

/-- The variance of the integrated current. -/
theorem variance (h : Suppressed X δ) (hδ' : δ ≤ 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k t : ℝ, X.variance k t ≤ C*(1+|t|)^(2-δ/2) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨M,hM,hm⟩ := X.currentBound
  refine ⟨C+4*M,by positivity,fun k t => ?_⟩
  let T := 1+|t|
  have hT : 1 ≤ T := by simp only [T]; linarith [abs_nonneg t]
  have hT₀ : 0 < T := by linarith
  let w := T^(-(1/2):ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos hT₀ _
  have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hw₂ : w^2 = T⁻¹ := by
    simp only [w]
    rw [← Real.rpow_natCast,← Real.rpow_mul hT₀.le]
    norm_num [Real.rpow_neg_one]
  have h₁ := X.variance_window k t hw
  have ht : t^2 ≤ T^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) (by simp only [T]; linarith) 2
  have h₂ : 4/w^2 = 4*T := by rw [hw₂,div_inv_eq_mul]
  have h₃ : T^2*w^δ = T^(2-δ/2) := by
    simp only [w]
    rw [← Real.rpow_mul hT₀.le,← Real.rpow_natCast,← Real.rpow_add hT₀]
    congr 1
    push_cast
    ring
  have h₄ : T ≤ T^(2-δ/2) := by
    calc T = T^(1:ℝ) := (Real.rpow_one T).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  rw [h₂] at h₁
  have h₅ : 0 ≤ C*w^δ := by positivity
  calc _ ≤ T^2*(C*w^δ)+4*T*M := h₁.trans (add_le_add (mul_le_mul ht (h k w hw hw₁) (X.currentMass_nonneg k w) (sq_nonneg T)) (mul_le_mul_of_nonneg_left (hm k) (by positivity)))
    _ = C*T^(2-δ/2)+4*M*T := by rw [← h₃]; ring
    _ ≤ C*T^(2-δ/2)+4*M*T^(2-δ/2) := by gcongr
    _ = _ := by ring

/-- The second moment. -/
theorem second (h : Suppressed X δ) (hδ' : δ ≤ 2) {Y : Correlation} (hf : Y.HasTransform X.S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Y.moment 2 t ≤ C*(1+|t|)^(2-δ/2) := by
  obtain ⟨C,hC,h⟩ := h.variance hδ'
  refine ⟨C,hC,fun t => ?_⟩
  have h₁ : Y.moment 2 t/2 ≤ C*(1+|t|)^(2-δ/2)/2 := by
    refine le_of_tendsto (Y.tendsto_second hf t) ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk₀ : k ≠ 0 := hk
    rw [div_le_iff₀ (by positivity),X.departure_variance]
    have := mul_le_mul (Dk_sq_le k) (h k t) (X.variance_nonneg k t) (sq_nonneg k)
    linarith
  linarith

end Suppressed

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι σ : Type} [Fintype ι] {D : ι → One d}

/-- The conclusion that the transport of a conserved charge is slower than ballistic by a power in the state with the field `ψ`. The spin function in the first line is the limit of the open chains. The weight of the current of the charge
in the frequencies up to `v` is at most of order `v^δ`, uniformly in the wave number, the response of the current on the time scale `T` is at most of order `T^(1-δ)`, and the second moment is at most of
order `(1+|t|)^(2-δ)`. -/
def Slowed (η : Bond d) (β : ℝ) (ψ : One d) (δ : ℝ) (q : One d) : Prop :=
  ∃ (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0), let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
    (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (A.correlation.C t x))) ∧ ∃ C : ℝ, (∀ k v : ℝ, 0 < v → v ≤ 1 → A.spectrum.symm.currentMass k v ≤ C*v^δ) ∧
    (∀ T : ℝ, 1 ≤ T → A.spectrum.symm.diffusivity T ≤ C*T^(1-δ)) ∧ ∀ t : ℝ, polarMoment η β ψ q 2 t ≤ C*(1+|t|)^(2-δ)

/-- A power saving in blocks gives a power saving for the transport. -/
theorem Saved.slowed {δ : ℝ} (hs : Saved η β ψ D δ) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) (hδ : 0 < δ) (hδ' : δ ≤ 1/160) {v : ι → ℝ} (hv : v ≠ 0) : Slowed η β ψ (δ/4) (chargeOf D v) := by
  obtain ⟨hc,ht,hn,hlim⟩ := h.correlation hD hv
  let G := h.field.limit β
  let A := polarCharge η β h.field.conserved h.field.herm (chargeOf D v) hc ht hn
  have hp := G.susceptibility_positive _ ht hn
  have hS : Suppressed A.spectrum.symm (δ/2) := (hs.waved h hδ hδ' v).suppressed hδ.le (by linarith) G hc hp (chargeOf_herm h v)
  obtain ⟨C₁,hC₁,h₁⟩ := hS.mono (show δ/4 ≤ δ/2 by linarith)
  obtain ⟨C₂,hC₂,h₂⟩ := hS.diffusivity (by linarith)
  obtain ⟨C₃,hC₃,h₃⟩ := hS.second (by linarith) A.transform
  rw [show δ/2/2 = δ/4 by ring] at h₂ h₃
  refine ⟨h.field,hc,ht,hn,hlim,C₁+C₂+C₃,fun k v hv hv₁ => (h₁ k v hv hv₁).trans ?_,fun T hT => (h₂ T hT).trans ?_,fun t => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hv.le _)
  · exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
  · rw [polarMoment_eq h.field hc ht hn hlim]
    exact (h₃ t).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))

/-- **A power saving from conserved ordered pairs**, with one exponent for all nonzero combinations of the charges. -/
theorem power_saving {c : σ → ι × ι → ℝ} (ho : Ordered η D c) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) : ∃ δ : ℝ, 0 < δ ∧ ∀ v : ι → ℝ, v ≠ 0 → Slowed η β ψ δ (chargeOf D v) := by
  obtain ⟨δ,hδ,hδ',hs⟩ := ho.saved h hD
  exact ⟨δ/4,by positivity,fun v hv => hs.slowed h hD hδ hδ' hv⟩

variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d}

/-- The power saving for an invariant interaction of spins in a representation of a simple Lie algebra. -/
theorem spin_power_saving (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) (ho : ∀ a, ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (fun p => 𝔤.f a p.1 p.2) Z L R m) (hV : ∃ v, V.act v ≠ 0) (β : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin N → ℝ, V.act v ≠ 0 → Slowed η β 0 δ (V.act v) := by
  obtain ⟨u,hu⟩ := hV
  obtain ⟨δ,hδ,h⟩ := power_saving ⟨ho,structure_span 𝔤⟩ (spin_charges he hi β) (spin_independent hu)
  exact ⟨δ,hδ,fun v hv => h v fun h₀ => hv (by rw [h₀,V.act_zero])⟩

end Kpz.ThermalOrder
