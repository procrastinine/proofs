module

public import Squeezing.CubicTime
public import Squeezing.HybridWitness

@[expose] public section

/-!
# Scalable readout in the physical spin system

The magnet is allowed an arbitrary real exchange on a finite graph, in
addition to the collective easy-plane interaction of strength κ. All bounds
refer to the uninterrupted evolution and the ordinary total spin.
-/
noncomputable section
namespace Squeezing.Polarized
open ChainOperators Exchange GuardHilbert CubicTime OAT
open ThermalQuench HybridMatch HybridProduct

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

/-- Kac-normalized easy-plane interaction and spatial exchange. -/
def magnet (l r : Edge → Fin N) (J : Edge → ℝ) (κ : ℝ) : Op N :=
  HybridQuench.exchange l r J + HybridQuench.xy N κ

theorem plus_product (N : ℕ) : ket (spins N 0) = plusX N := by
  apply PiLp.ext
  intro x
  rw [ket_coord]
  simp [spins,ThermalMatch.prefixSigns,basisPhase,sgn]

theorem energy (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ) (κ : ℝ) :
    expval (magnet l r J κ) (plusX N) = -κ*((N:ℝ)+1)/4 := by
  rw [←plus_product,magnet,energy_eq hN,prefix_energy hN (Nat.zero_le _)]
  have hcut : cut l r J (spins N 0) = 0 := by
    simp [cut,spins,ThermalMatch.prefixSigns]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [hcut]
  push_cast
  field_simp
  ring

def readTime (n : ℕ) (κ : ℝ) : ℝ := particles n * angle n / κ

theorem time_bounds (n : ℕ) (hn : 64 ≤ n+2) {κ : ℝ} (hκ : 0 < κ) :
    scale n / κ ≤ readTime n κ ∧
    readTime n κ ≤ Real.pi/(2*κ) * scale n := by
  obtain ⟨_,_,_,hlo,hhi⟩ := angle_bounds n hn
  refine ⟨div_le_div_of_nonneg_right hlo hκ.le, ?_⟩
  unfold readTime
  apply (div_le_iff₀ hκ).2
  apply hhi.trans
  exact le_of_eq (by field_simp)

/-- Polarization is retained throughout the preparation, including readout. -/
theorem signed_contrast (n : ℕ) (hn : 64 ≤ n+2) (l r : Edge → Fin (n+2)) (J : Edge → ℝ)
    {κ : ℝ} (hκ : 0 < κ) (b : Config (n+2)) {p : ℝ}
    (hb : (∑ i, sgn (b i)) = p * particles n)
    {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ readTime n κ) :
    (particles n)^2/4 * (p^2 * (1 - 1/scale n)) ≤
      (expval (jx (n+2)) (Protection.schrodinger (magnet l r J κ) t (ket b)))^2 := by
  have hp := size_pos n
  have hμ : t*κ/particles n ≤ angle n := by
    rw [div_le_iff₀ hp,mul_comm (angle n)]
    exact (le_div_iff₀ hκ).1 ht
  rw [magnet,(HybridWitness.transfer n l r J κ t _ b rfl).1,aggregate_contrast n _ p b hb]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (contrast_interval n hn (by positivity) hμ) (sq_nonneg _))
    (by positivity)

/-- Any product along the x axis with positive net polarization has the
cube-root clock, uniformly in the spatial arrangement and exchange strengths. -/
theorem signed_squeezing (n : ℕ) (hn : 64 ≤ n+2) (l r : Edge → Fin (n+2)) (J : Edge → ℝ)
    {κ : ℝ} (hκ : 0 < κ) (b : Config (n+2)) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hb : (∑ i, sgn (b i)) = p * particles n) :
    Conjecture.squeezeWitness
      (Protection.schrodinger (magnet l r J κ) (readTime n κ) (ket b))
      (3/(p^4*scale n^2)) := by
  have hP := size_pos n
  have ha : readTime n κ * κ / particles n = angle n := by unfold readTime; field_simp
  apply (HybridWitness.transfer n l r J κ _ _ b ha).2
  apply SignedReadout.witness_of_bound n b _ p _ _ (signed_ratio n hn b hp hp' hb)
  rw [aggregate_contrast n _ p b hb]
  have hc := (readout_estimates n hn).1
  exact mul_pos (by positivity) ((by norm_num : (0:ℝ)<3/4).trans_le hc)

/-- Fully polarized input, with a single readout time for all real graph exchanges. -/
theorem quench (n : ℕ) (hn : 64 ≤ n+2) (l r : Edge → Fin (n+2)) (J : Edge → ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    let ψ t := Protection.schrodinger (magnet l r J κ) t (plusX (n+2))
    scale n / κ ≤ readTime n κ ∧ readTime n κ ≤ Real.pi/(2*κ) * scale n ∧
    (∀ t, 0 ≤ t → t ≤ readTime n κ →
      (particles n)^2/4 * (1-1/scale n) ≤ (expval (jx (n+2)) (ψ t))^2) ∧
    Conjecture.squeezeWitness (ψ (readTime n κ)) (3/scale n^2) := by
  have hb : (∑ i, sgn (spins (n+2) 0 i)) = 1 * particles n := by
    simp [spins,ThermalMatch.prefixSigns,sgn,particles]
  refine ⟨(time_bounds n hn hκ).1,(time_bounds n hn hκ).2,?_,?_⟩
  · intro t h0 ht
    simpa only [plus_product,one_pow,one_mul] using!
      signed_contrast n hn l r J hκ _ hb h0 ht
  · simpa only [plus_product,one_pow,one_mul] using!
      signed_squeezing n hn l r J hκ _ zero_lt_one le_rfl hb

end Squeezing.Polarized
