module

public import Squeezing.ProductEnergyMixture
public import Squeezing.ProductEnergySpin

@[expose] public section

/-!
# Replacing angular averaging by a finite family of probes

For a conserved generator Q every mixture along its orbit agrees with
the original state on Q-invariant observables. If the square roots of
the rotated preparations have summable overlaps, it suffices to bound
the discrepancy with a Q-invariant logarithm in a single orientation.
The target logarithm may be any operator commuting with Q.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open Velocity GibbsSymmetry Ward GraphEnergy.Thermal

variable {N : ℕ} {A B Q ρ η : Op N} {D C h : ℝ}
  {ι : Type*} [Fintype ι] {σ L : ι → Op N}

def orbitBound (D C : ℝ) := Real.sqrt (2*(C^2+2+8*Real.sqrt D))

theorem pooled_log (hM : 0 < (Fintype.card ι:ℝ)) (a : ∀ i, Frame (σ i) (L i))
    (b : Frame (pooled σ) B) (hD : ∀ j, ∑ i, mean (half (L i)) (half (L j)) ≤ D)
    (hc : ∀ i, rms (σ i) (L i-A-(Real.log (Fintype.card ι):ℂ) • (1:Op N)) ≤ C) :
    D₂ (pooled σ) B A ≤ orbitBound D C := by
  let f i := L i-B-(Real.log (Fintype.card ι):ℂ) • (1:Op N)
  have hi (i : ι) : rms (σ i) (B-A)^2 ≤ 2*(C^2+rms (σ i) (f i)^2) := by
    let g := L i-A-(Real.log (Fintype.card ι):ℂ) • (1:Op N)
    have he : B-A = g - f i := by unfold g f; abel
    have hu := (prepared_sub (A:=g) (B:=f i) (a i).positive).trans
      (add_le_add_left (hc i) _)
    rw [he]
    exact (pow_le_pow_left₀ prepared_nonneg hu _).trans
      (by nlinarith only [sq_nonneg (C-rms (σ i) (f i))])
  apply Real.le_sqrt_of_sq_le
  rw [D₂,rms_eq b.positive,pooled_mean,inv_mul_le_iff₀ hM]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  have hs (i) : rms (σ i) (B-A)^2 = mean (σ i) (star (B-A)*(B-A)) :=
    rms_eq (a i).positive _
  simp_rw [hs] at hh
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hh
  apply hh.trans
  have hd : ∑ i, rms (σ i) (f i)^2 ≤ Fintype.card ι * (2+8*Real.sqrt D) :=
    pooled_deviation hM a b hD
  linarith only [hd]

def orbit (Q ρ : Op N) (t : ι → ℝ) :=
  pooled (fun i => evolve (propagator Q (t i)) ρ)

theorem orbit_agree (hQ : Q.toLinearMap.IsSymmetric) (ρ : Op N) (t : ι → ℝ)
    (hM : 0 < (Fintype.card ι:ℝ)) : Agree Q ρ (orbit Q ρ t) := by
  intro B hc
  simp only [orbit,pooled_mean,mean_dual,translate_unchanged hQ hc,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hM.ne']

theorem orbit_log (hQ : Q.toLinearMap.IsSymmetric) (a : Frame ρ B)
    (t : ι → ℝ) (hM : 0 < (Fintype.card ι:ℝ)) (ha : Commute Q A)
    (hD : ∀ j, ∑ i, mean (half (evolve (propagator Q (t i)) B))
      (half (evolve (propagator Q (t j)) B)) ≤ D)
    (hc : rms ρ (B-A-(Real.log (Fintype.card ι):ℂ) • (1:Op N)) ≤ C) :
    ∃ R, Nonempty (Frame (orbit Q ρ t) R) ∧ D₂ (orbit Q ρ t) R A ≤ orbitBound D C := by
  let d := fun i => a.transport (propagator_unitary hQ (t i))
  obtain ⟨R,⟨b⟩⟩ := pooled_frame hM d
  refine ⟨R,⟨b⟩,pooled_log hM d b hD ?_⟩
  intro i
  let U := propagator Q (t i)
  have hu : U ∈ unitary (Op N) := propagator_unitary hQ _
  have he : evolve U (B-A-(Real.log (Fintype.card ι):ℂ) • (1:Op N)) =
      evolve U B-A-(Real.log (Fintype.card ι):ℂ) • (1:Op N) := by
    have h₀ : evolve U A = A := conserved hu (propagator_commutes ha _)
    have h₁ : evolve U (1:Op N) = 1 := conserved hu (Commute.one_right _)
    rw [evolve,mul_sub,mul_sub,sub_mul,sub_mul,mul_scalar,scalar_mul,
      ←evolve,←evolve,←evolve,h₀,h₁]
  rw [←he,rms_evolve hu]
  exact hc

def probes (N : ℕ) (h : ℝ) :=
  orbit (jz N) (state N (Real.tanh h) 0) (fun i => -mesh N i)

theorem probe_agree (N : ℕ) (h : ℝ) :
    Agree (jz N) (state N (Real.tanh h) 0) (probes N h) :=
  orbit_agree (GraphCost.axial_symmetric N) _ _ (by
    rw [Fintype.card_fin]
    exact steps_pos N)

theorem probe_log (hN : 0 < N) (hh : 0 < h) (ha : Commute (jz N) A)
    (hc : rms (state N (Real.tanh h) 0)
      (spinLog N h-A-(Real.log (steps N):ℂ) • (1:Op N)) ≤ C) :
    ∃ R, Nonempty (Frame (probes N h) R) ∧ D₂ (probes N h) R A ≤
      orbitBound (overlapBound h) C := by
  refine orbit_log (GraphCost.axial_symmetric N) (GraphEnergy.MeanField.product_frame N h)
    (fun i => -mesh N i) (by rw [Fintype.card_fin]; exact steps_pos N) ha ?_ ?_
  · intro j
    simpa only [orientedLog,turn_eq,spinLog] using overlap_sum hN hh j
  rw [Fintype.card_fin]
  exact hc

end Squeezing.ProductEnergy
