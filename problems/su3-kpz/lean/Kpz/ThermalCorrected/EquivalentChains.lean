import Kpz.ThermalCorrected.PhysicalPowers
import Kpz.ThermalRegister.ChargeSpectra

/-!
# Chains that are equivalent by a unitary on each site

If a product of unitary matrices on the sites, which may depend on the site, maps the open chains of one bond to those of another bond, then the correlations of the corresponding conserved
quantities agree. Their transport laws agree as well.
-/

noncomputable section
namespace Kpz.ThermalCurrent
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Setting Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow Kpz.Singlet

section Conjugation
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W H A : Matrix ι ι ℂ}

theorem exp_turned (h : W*Wᴴ = 1) (X : Matrix ι ι ℂ) : NormedSpace.exp (W*X*Wᴴ) = W*NormedSpace.exp X*Wᴴ := by
  have hu : IsUnit W := ⟨⟨W,Wᴴ,h,mul_eq_one_comm.mp h⟩,rfl⟩
  have hi : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv h
  rw [← hi,Matrix.exp_conj _ _ hu]

theorem mul_turned (h : W*Wᴴ = 1) (X Y : Matrix ι ι ℂ) : W*X*Wᴴ*(W*Y*Wᴴ) = W*(X*Y)*Wᴴ := by
  have h' : Wᴴ*W = 1 := mul_eq_one_comm.mp h
  calc _ = W*X*(Wᴴ*W)*Y*Wᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h',Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem trace_turned (h : W*Wᴴ = 1) (X : Matrix ι ι ℂ) : trace (W*X*Wᴴ) = trace X := by
  rw [trace_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp h,Matrix.one_mul]

omit [DecidableEq ι] in
theorem smul_turned {R : Type*} [Monoid R] [DistribMulAction R ℂ] [IsScalarTower R ℂ ℂ] [SMulCommClass R ℂ ℂ] (c : R) (X : Matrix ι ι ℂ) : c•(W*X*Wᴴ) = W*(c•X)*Wᴴ := by
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem weight_turned (h : W*Wᴴ = 1) (β : ℝ) : Kpz.ThermalState.weight (W*H*Wᴴ) β = W*Kpz.ThermalState.weight H β*Wᴴ := by
  have hn : -(W*H*Wᴴ) = W*(-H)*Wᴴ := by rw [Matrix.mul_neg,Matrix.neg_mul]
  rw [Kpz.ThermalState.weight,Kpz.ThermalState.weight,hn,smul_turned,exp_turned h]

/-- The expectation is unchanged if the energy and the observable are turned by the same unitary. -/
theorem gibbs_turned (h : W*Wᴴ = 1) (β : ℝ) : gibbs (W*H*Wᴴ) β (W*A*Wᴴ) = gibbs H β A := by
  rw [gibbs,gibbs,partition,partition,weight_turned h,mul_turned h,trace_turned h,trace_turned h]

theorem evo_turned (h : W*Wᴴ = 1) (t : ℝ) : evo (W*H*Wᴴ) t (W*A*Wᴴ) = W*evo H t A*Wᴴ := by
  have he (t : ℝ) : expI (W*H*Wᴴ) t = W*expI H t*Wᴴ := by
    rw [expI,expI,smul_turned,smul_turned,exp_turned h]
  rw [evo,evo,he,he,mul_turned h,mul_turned h]

end Conjugation

variable {d : ℕ} [NeZero d] {η η' : Bond d} {q q' : One d} {β : ℝ}

theorem correlation_ext {X Y : Correlation} (h : ∀ t x, X.C t x = Y.C t x) : X = Y := by
  cases X
  cases Y
  congr
  exact funext fun t => funext (h t)

/-- The transport laws of a conserved quantity with the same correlations in finite chains as a quantity of another chain. -/
theorem ThreeHalves.transfer (h : ThreeHalves η q β) (hc : η'.Conserves q') (ht : trace q' = 0) (hn : q' ≠ 0) (hq : q'ᴴ = q') (hz : ZeroSpin η' β q')
    (he : ∀ t x, ∀ᶠ n in atTop, finiteSpin η β q t x n = finiteSpin η' β q' t x n) : ThreeHalves η' q' β := by
  obtain ⟨_,⟨_,_,_,k₁,_,k₃⟩,_⟩ := h
  let G := GibbsLimit.canonical η' β
  have hp := G.susceptibility_positive q' ht hn
  let A := G.charge q' hc hp
  have h₁ := G.finiteSpin_limit q' hc hp hq (fun n => hz _ _)
  have h₂ := G.finiteTransfer_limit q' hc hp (open_current hc)
  have hl : Laws A.spectrum.symm A.correlation := by
    refine Charge.laws_of_correlation (correlation_ext fun t x => ?_) k₃
    exact tendsto_nhds_unique (h₁ t x) ((k₁ t x).congr' (he t x))
  refine ⟨by rw [← static_eq G hq hz]; exact hp,⟨hc,ht,hn,h₁,h₂,hl⟩,?_,?_⟩
  · intro p hp hp'
    simp_rw [physicalMoment,fun t x => (h₁ t x).limUnder_eq]
    simpa only [Correlation.moment_eq,Correlation.χ] using hl.spatial p hp hp'
  simp_rw [fun t => (h₂ t).limUnder_eq]
  exact hl.transfer A.dynamics

/-- A unitary for every length that maps the energy and the densities of one chain to those of another chain. -/
structure Equivalent (η η' : Bond d) (q q' : One d) (W : ∀ n, Obs d n) : Prop where
  unitary : ∀ n, W n*(W n)ᴴ = 1
  energy : ∀ n, η'.HZ 0 n = W n*η.HZ 0 n*(W n)ᴴ
  density : ∀ n (x : Fin n), loc x q' = W n*loc x q*(W n)ᴴ

variable {W : ∀ n, Obs d n}

theorem Equivalent.zero (h : Equivalent η η' q q' W) (hz : ZeroSpin η β q) : ZeroSpin η' β q' := fun n i => by
  rw [h.energy,h.density,gibbs_turned (h.unitary n)]
  exact hz n i

theorem Equivalent.field_energy (h : Equivalent η η' q q' W) {ψ ψ' : One d}
    (hf : ∀ n (i : Fin n), W n * loc i ψ * (W n)ᴴ = loc i ψ') (n : ℕ) :
    fieldEnergy η' β ψ' n = W (n+1)*fieldEnergy η β ψ n*(W (n+1))ᴴ := by
  rw [fieldEnergy,fieldEnergy,h.energy,smul_turned,Matrix.mul_sub,Matrix.sub_mul,
    Finset.mul_sum,Finset.sum_mul]
  simp only [hf]

theorem Equivalent.polar_zero (h : Equivalent η η' q q' W) {ψ ψ' : One d}
    (hf : ∀ n (i : Fin n), W n * loc i ψ * (W n)ᴴ = loc i ψ')
    (hz : ∀ n (i : Fin (n+1)), gibbs (fieldEnergy η β ψ n) 1 (loc i q) = 0) (n : ℕ) (i : Fin (n+1)) :
    gibbs (fieldEnergy η' β ψ' n) 1 (loc i q') = 0 := by
  rw [h.field_energy hf,h.density,gibbs_turned (h.unitary _)]
  exact hz n i

theorem Equivalent.polar_spin (h : Equivalent η η' q q' W) {ψ ψ' : One d}
    (hf : ∀ n (i : Fin n), W n * loc i ψ * (W n)ᴴ = loc i ψ')
     (t : ℝ) (x : ℤ) : ∀ᶠ n in atTop, polarSpin η β ψ q t x n = polarSpin η' β ψ' q' t x n := by
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  obtain ⟨j,hj,e₁⟩ := inBox_spin_at q x n hn
  obtain ⟨j',hj',e₂⟩ := inBox_spin_at q' x n hn
  have hjj : j' = j := by
    have := hj'.trans hj.symm
    simp only [offset] at this
    exact Fin.ext (by omega)
  subst hjj
  rw [polarSpin,polarSpin,e₁,e₂,h.field_energy hf,chainH,chainH,h.energy,h.density,h.density,evo_turned (h.unitary _),mul_turned (h.unitary _),gibbs_turned (h.unitary _)]

theorem Equivalent.spin (h : Equivalent η η' q q' W) (t : ℝ) (x : ℤ) : ∀ᶠ n in atTop, finiteSpin η β q t x n = finiteSpin η' β q' t x n := by
  simp only [← polarSpin_zero]
  exact h.polar_spin (fun _ i => by simp [loc_zero]) t x

/-- Equivalent chains have the same transport laws. -/
theorem Equivalent.threeHalves (h : Equivalent η η' q q' W) (hl : ThreeHalves η q β) (hz : ZeroSpin η β q) (hc : η'.Conserves q') (ht : trace q' = 0) (hn : q' ≠ 0) (hq : q'ᴴ = q') :
    ThreeHalves η' q' β := hl.transfer hc ht hn hq (h.zero hz) h.spin

end Kpz.ThermalCurrent
