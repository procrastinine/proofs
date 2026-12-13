module

public import Squeezing.GraphEnergyTorqueChernoffPressure

@[expose] public section

/-!
# Pressure of a commutator source

A unitary rotation by its primitive supplies an admissible comparison
for an exponential tilt by a commutator. When the perturbation is too
large for the local series estimate the linear bound is cheaper.
-/

noncomputable section
namespace Squeezing.GraphEnergy.TorqueChernoff
open ChainOperators GuardHilbert HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity Velocity.Pointer Ward GibbsSymmetry
  TowerIdentity QuarticThermal.Distance
open ProductEnergy (logZ logZ_eq)
open DiagonalPressure (deformed deformed_symm)
open scoped InnerProductSpace
open Finset

variable {N k l : ℕ} {H G X D : Op N} {β x R K L J B M c q : ℝ}


theorem unitary_cap (h : H.toLinearMap.IsSymmetric) (hg : G.toLinearMap.IsSymmetric)
    {U : Op N} (hu : U ∈ unitary (Op N))
    (he : ∀ v, ‖v‖ = 1 → expval G v ≤ -β*expval H (U v)+q) :
    Capped G (logZ H β+q) := by
  obtain ⟨b,E,hb⟩ := eigenbasis H h
  obtain ⟨e,g,hg'⟩ := eigenbasis G hg
  let : NeZero (2^N) := ⟨by positivity⟩
  let B := e.map (Unitary.linearIsometryEquiv ⟨U,hu⟩)
  rw [capped_iff hg hg',Real.exp_add,logZ_eq hb,Real.exp_log (partition_pos _ _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (peierls hb B β) (Real.exp_pos q).le)
  rw [partition,sum_mul]
  apply sum_le_sum
  intro i _
  rw [boltzmann,neg_neg,one_mul,←Real.exp_add,Real.exp_le_exp,
    ←level_expval G _ _ (e.norm_eq_one i) (hg' i)]
  exact he _ (e.norm_eq_one i)

theorem turn_unitary (h : X.toLinearMap.IsSymmetric) (x : ℝ) :
    Velocity.turn X x ∈ unitary (Op N) := by
  have he : Velocity.turn X x = propagator X x := by
    rw [Velocity.turn,expo,propagator,neg_mul,mul_comm Complex.I]
  rw [he]
  exact propagator_unitary h _

theorem torque_norm (w : Nested X H R K) (hr : 0 < R)
    (he : D = Complex.I • comm H X) : ‖D‖ ≤ K*R := by
  have hp := w 1 le_rfl
  rw [iter,iter,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at hp
  rw [he,norm_smul,Complex.norm_I,one_mul]
  change ‖H*X-X*H‖ ≤ K*R
  rw [norm_sub_rev]
  exact hp.trans_eq (by field_simp)

theorem rotation_cap (h : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (he : D = Complex.I • comm H X) (w : Nested X H R K) (hr : 0 < R) (hk : 0 ≤ K)
    (hβ : 0 < β) (hs : 2*K*|x| ≤ β*R) :
    Capped ((-β:ℂ) • H + (x:ℂ) • D) (logZ H β+(2*K^2/β)*x^2) := by
  have hd : D.toLinearMap.IsSymmetric := he.symm ▸ hermitian h hx
  have hg : (((-β:ℂ) • H + (x:ℂ) • D).toLinearMap).IsSymmetric := by
    rw [←Complex.ofReal_neg]
    exact (scalar_symmetric h (-β)).add (scalar_symmetric hd x)
  have ht : 2*K*|x/β| ≤ R := by
    rw [abs_div,abs_of_pos hβ,←mul_div_assoc,div_le_iff₀ hβ,mul_comm R]
    exact hs
  apply unitary_cap h hg (turn_unitary hx (x/β))
  intro v hv
  have hu := turn_energy hx w hr hk ht he v
  rw [hv,one_pow,mul_one] at hu
  have hm := mul_le_mul_of_nonneg_left hu hβ.le
  rw [mul_add,mul_sub,←mul_assoc β (x/β),mul_div_cancel₀ _ hβ.ne'] at hm
  have hp : β*(2*K^2*(x/β)^2) = (2*K^2/β)*x^2 := by field_simp
  rw [hp] at hm
  rw [QuarticThermal.form_add,←Complex.ofReal_neg,CollectiveTraces.expval_rsmul,
    CollectiveTraces.expval_rsmul]
  linarith only [hm]

theorem large_field (h : H.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (hm : 0 ≤ M) (hn : ‖D‖ ≤ M*R) (hx : R ≤ L*|x|) (β : ℝ) :
    mgf H D β x ≤ Real.exp (M*L*x^2) := by
  obtain ⟨b,E,he⟩ := eigenbasis H h
  apply (Real.log_le_iff_le_exp (mgf_pos he hd β x)).mp
  have hu := hn.trans (mul_le_mul_of_nonneg_left hx hm)
  apply ((Velocity.cap he hd β x).trans
    (mul_le_mul_of_nonneg_left hu (abs_nonneg x))).trans_eq
  rw [←sq_abs x]
  ring


end Squeezing.GraphEnergy.TorqueChernoff
