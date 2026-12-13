module

public import Quench.Headline.Energy
public import Quench.Three.Response.Passage
public import Quench.Kubo.Positive
public import Quench.Kubo.Field

/-!
# Equivalence with the normalized Gibbs experiment and its thermodynamic limit
-/

@[expose] public section
noncomputable section

open Filter Topology Matrix Real

namespace Quench.Headline

open Potts
variable {n : ℕ} {β p t : ℝ} {f : Fin 3 → ℝ}

theorem variance (hf : unitSpin f) : FK.spinVariance f = 1 := by
  simpa [FK.spinVariance,Potts.q,pow_two] using hf.2

theorem velocity_eq : velocity = Potts.velocity Potts.Three.Spectral.ell :=
  Potts.Three.speed.symm

theorem curve_eq (κ T : ℝ) :
    curve (2/15) κ T = Thermal.profile (2/15) (κ,T) :=
  (Thermal.profile_integral (by norm_num) (by norm_num) κ T).symm

theorem evolution_eq (n : ℕ) (t : ℝ) : evolution n t = Kubo.unitary (Fin 3) n t := by
  rw [evolution,hamiltonian_eq]
  rfl

/-- Moving the energy origin leaves the normalized state unchanged. -/
theorem state_eq (n : ℕ) (β : ℝ) (B : Matrix (Config n) (Config n) ℝ) :
    gibbsState n β B = (trace (Kubo.prepared β B))⁻¹ • Kubo.prepared β B := by
  let W := NormedSpace.exp ((-β) • (hamiltonian n - B))
  let a := β * (n * Potts.bulkEnergy (Fin 3))
  have hw : Kubo.prepared β B = Real.exp a • W := by
    rw [Kubo.prepared,← Heat.add_identity,← hamiltonian_eq]
    change NormedSpace.exp (β • (_ - hamiltonian n + B)) = _
    unfold a
    rw [← smul_smul β (n * Potts.bulkEnergy (Fin 3)),neg_smul,← smul_neg,← smul_add,neg_sub]
    congr 2
    abel
  rw [hw,Matrix.trace_smul,smul_eq_mul,smul_smul,_root_.mul_inv_rev, mul_assoc,inv_mul_cancel₀
    (Real.exp_pos _).ne',mul_one]
  rfl

theorem signal_eq (n : ℕ) (β t : ℝ) (f : Fin 3 → ℝ)
    (B : Matrix (Config n) (Config n) ℝ) :
    spinSignal n t f (gibbsState n β B) = Kubo.released β t f n B := by
  by_cases hn : n = 0
  · simp [spinSignal,Kubo.released,hn]
  let : NeZero n := ⟨hn⟩
  rw [spinSignal,dite_eq_right hn,evolution_eq,evolution_eq,Kubo.released_eq]
  change Kubo.observe f t (gibbsState n β B) = _
  rw [state_eq,map_smul,smul_eq_mul,div_eq_inv_mul]

theorem observed_eq (n : ℕ) (β p t : ℝ) (f : Fin 3 → ℝ) :
    observedSpin n β p t f = Kubo.release β p t f n := by
  funext h
  rw [observedSpin,gibbs,signal_eq]
  exact Kubo.released_cos β t p f n h

theorem point_eq (n j : ℕ) (β t : ℝ) (f : Fin 3 → ℝ) :
    pointSignal n j β t f = Kubo.localized β t f f n j := by
  funext h
  by_cases hn : n = 0
  · simp [pointSignal,Kubo.localized,hn]
  rw [pointSignal,Kubo.localized,dite_eq_right hn,dite_eq_right hn,signal_eq]
  rfl

theorem response_eq (n : ℕ) (β p t : ℝ) (f : Fin 3 → ℝ) :
    linearResponse n β p t f = deriv (Kubo.release β p t f n) 0 := by
  rw [linearResponse,observed_eq]


theorem allowed_limit (p : ℝ) :
    Tendsto (fun n => allowedMomentum n p) atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, ∃ k : ℤ, allowedMomentum n p * n = 2*π*k := by
  have hv := Three.Magnetic.speed_pos
  let β₀ := (Potts.velocity Three.Spectral.ell)⁻¹
  have hw : Potts.velocity Three.Spectral.ell * β₀ = 1 := mul_inv_cancel₀ hv.ne'
  have hl : Tendsto (fun n : ℕ => (n:ℝ)/(Potts.velocity Three.Spectral.ell * β₀))
      atTop atTop := by simpa only [hw,div_one] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := Three.Magnetic.momentumGrid_limit (L := id) (β := fun _ => β₀) hl
    (tendsto_const_nhds (x := p/(2*π)))
  constructor
  · simpa only [Three.Magnetic.momentumGrid,hw,div_one,mul_one,id_eq,allowedMomentum,
      mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity)] using h
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ⟨_,div_mul_cancel₀ _ (by positivity)⟩

theorem line_eq (hf : unitSpin f) (hβ : 0 < β) (p T : ℝ) :
    lineResponse β p (β*T/(2*π)) f = Kubo.lineResponse β p T f := by
  rw [lineResponse]
  simp only [response_eq]
  obtain ⟨hp,hP⟩ := allowed_limit p
  exact (Kubo.thermodynamic hβ.le hf.1 (N := id) tendsto_id hp hP
    (tendsto_const_nhds (x := T))).limUnder_eq

theorem line_physical (hf : unitSpin f) (hβ : 0 < β) (p t : ℝ) :
    lineResponse β p t f = Kubo.lineResponse β p (2*π*t/β) f := by
  have h := line_eq hf hβ p (2*π*t/β)
  rwa [show β*(2*π*t/β)/(2*π) = t by field_simp] at h

end Quench.Headline
end
