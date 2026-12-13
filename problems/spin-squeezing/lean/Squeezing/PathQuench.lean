module

public import Squeezing.ChainPhase
public import Squeezing.CollectiveTraces
public import Squeezing.Parity

@[expose] public section


/-! End-to-end local quench with physical time, a fully specified nearest-
neighbor Hamiltonian, an on-site product ket and an orthogonal readout. -/
noncomputable section
namespace Squeezing.PathQuench
open Exchange ChainOperators GuardHilbert ProtectedChain CollectiveTraces ChainPhase
open scoped InnerProductSpace BigOperators

theorem ideal_as_phase (n : ℕ) (μ : ℝ) :
    ProtectedChain.ideal n (anisotropy n) (duration n μ) =
      phase n μ • SpinTraces.ideal μ (n+2) := by
  apply PiLp.ext
  intro x
  rw [ideal_amplitude]
  change _ = phase n μ * (OAT.ketPhase μ (SpinBath.bathCharge x) * plusX _ x)
  rw [mul_assoc,z_sum]
  congr 2
  dsimp [OAT.ketPhase]
  push_cast
  ring_nf

/-- The exhibited direction's variance in the exact, autonomous XXZ trajectory. -/
theorem readout (n : ℕ) (hn : 2 ≤ n) :
    ∃ μ : ℝ, 0 ≤ μ ∧ duration n μ ≤
        Real.pi/2 * (OAT.particles n)^16 * Real.sqrt (Real.sqrt (OAT.particles n)) ∧
      OAT.particles n/8 ≤ |expval (jx (n+2)) (actual n (anisotropy n) (duration n μ))| ∧
      OAT.particles n * variance (axis n μ) (actual n (anisotropy n) (duration n μ)) /
        (expval (jx (n+2)) (actual n (anisotropy n) (duration n μ)))^2 ≤
          512/Real.sqrt (OAT.particles n) := by
  have hsize : ProtectedChain.particles n = OAT.particles n := by
    simp [ProtectedChain.particles,OAT.particles]
  have h := Robust.local_squeezing n hn
    (fun μ => actual n (anisotropy n) (duration n μ))
    (fun μ => ProtectedChain.ideal n (anisotropy n) (duration n μ))
    (axis n) (jx (n+2)) (by simpa [OAT.particles] using! jx_norm (n+2))
    (axis_norm n)
    (fun μ => ⟨ideal_norm _ _ _,actual_norm _ _ _⟩)
    (fun μ => by rw [ideal_as_phase,expval_phase _ _ _ (phase_norm n μ),ideal_mean])
    (fun μ _ => by
      rw [ideal_as_phase,variance_phase _ _ _ (phase_norm n μ),
        expval_phase _ _ _ (phase_norm n μ),ideal_witness])
    (fun μ hμ => by simpa only [hsize] using! tuned_trajectory n μ hμ)
  simpa only [duration,hsize] using! h

theorem transverse_z (N : ℕ) : transverse N 0 1 = jz N := by
  ext ψ x
  change (∑ i : Fin N, transverseSite i 0 1) ψ x = (∑ i, z x i) * ψ x
  rw [sum_apply]
  change (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x) (∑ i : Fin N, transverseSite i 0 1 ψ) = _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change z x i * ((1:ℂ) * ψ x + (-(0:ℂ)*Complex.I) * flipUnitary i ψ x) = _
  ring

/-- For every N=n+2≥4, a normalized pure product evolves under a single
nearest-neighbor XXZ Hamiltonian to a state with a transverse normalized
readout and ξ² ≤ 512 / √N. No moment, spectral, dynamical, or Gibbs input. -/
theorem autonomous_path_squeezes (n : ℕ) (hn : 2 ≤ n) :
    Conjecture.IsProduct (plusX (n+2)) ∧ ‖plusX (n+2)‖ = 1 ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.pi/2*(OAT.particles n)^16*
        Real.sqrt (Real.sqrt (OAT.particles n)) ∧
      Conjecture.squeezeWitness (actual n (anisotropy n) t)
        (512/Real.sqrt (OAT.particles n)) := by
  obtain ⟨μ,hμ,ht,hm,hξ⟩ := readout n hn
  let t := duration n μ
  let ψ := actual n (anisotropy n) t
  let N := OAT.particles n
  have hN : 0 < N := by dsimp [N,OAT.particles]; positivity
  have hmpos : 0 < (expval (jx (n+2)) ψ)^2 := by
    rw [←sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le (by positivity : 0 < N/8) hm)
  have hY : expval (Conjecture.jy (n+2)) ψ = 0 := by
    exact congrArg Complex.re (Parity.actual_transverse_mean n _ t 1 0)
  have hZ : expval (jz (n+2)) ψ = 0 := by
    rw [←transverse_z]
    exact congrArg Complex.re (Parity.actual_transverse_mean n _ t 0 1)
  refine ⟨plusX_product _,plusX_norm _,t,by dsimp [t,duration,ProtectedChain.particles]; positivity,ht,?_⟩
  change Conjecture.squeezeWitness ψ _
  simp [Conjecture.squeezeWitness,hY,hZ,hmpos]

  refine ⟨0,unitScale (OAT.gain n (Real.sin μ)),
      -(OAT.gain n (Real.sin μ))*unitScale (OAT.gain n (Real.sin μ)),?_,by simp,?_⟩
  · let g := OAT.gain n (Real.sin μ)
    change 0^2+(unitScale g)^2+(-g*unitScale g)^2=1
    rw [unitScale, mul_pow,neg_sq,inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  · have H := (div_le_iff₀ hmpos).1 hξ
    have hzOp : ((0:ℝ):ℂ) • jx (n+2) = 0 := by
      ext v x
      change ((0:ℝ):ℂ) * (jx (n+2) v x) = 0
      simp
    rw [hzOp,zero_add]
    simpa [axis,OAT.particles,N,ψ,t,neg_mul] using! H

end Squeezing.PathQuench
