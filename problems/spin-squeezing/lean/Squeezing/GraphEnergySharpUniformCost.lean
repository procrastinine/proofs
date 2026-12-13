module

public import Squeezing.GraphEnergySharpDirectional
public import Squeezing.GraphEnergySharpEstimate

@[expose] public section

/-!
# The price of measuring the uniform spin

Suppose adding a uniform quadratic term restores a classical upper
estimate. Removing it pays for localizing the mean of the measured spin.
A positive cost for each axial field keeps this part of the entropy
bounded even at the planar transition.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι] {G H σ : Op N}
  {v : ι → Fin N → ℝ} {k l : ι → ℝ} {L D M q : ℝ}
  {a b z E F u R : ℝ} {g : Op N → ℝ}

def fullStiffness (ι : Type) (κ b : ℝ) : Unit ⊕ ι → ℝ :=
  Sum.elim (fun _ => κ) (fun _ => b)

omit [Fintype ι] in
theorem full_bounds (ι : Type) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : 0 ≤ b) (hv : b ≤ 1) (i : Unit ⊕ ι) :
    0 ≤ fullStiffness ι a b i ∧ fullStiffness ι a b i ≤ 1 := by
  rcases i with i|i
  · exact ⟨ha,hu⟩
  exact ⟨hb,hv⟩

theorem full_record (ι : Type) [Fintype ι] (N : ℕ) (hk : 0 < κ) (hb : 0 < b) :
    (∑ i, -Real.log (max (fullStiffness ι κ b i) (N:ℝ)⁻¹)) ≤
      -Real.log κ + (Fintype.card ι:ℝ)*|Real.log b| := by
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  simp only [fullStiffness,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact add_le_add (neg_le_neg (Real.log_le_log hk (le_max_left _ _)))
    (mul_le_mul_of_nonneg_left
      (by linarith only [Real.log_le_log hb (le_max_left b (N:ℝ)⁻¹),
        neg_le_abs (Real.log b)]) (Nat.cast_nonneg _))

def axialMean (σ : Op N) (a z : ℝ) :=
  a * mean σ (row X (flat N ()))^2 + a * mean σ (row Y (flat N ()))^2 +
    z * mean σ (row Z (flat N ()))^2

theorem axial_shift (σ : Op N) (v : ι → Fin N → ℝ) (a z b : ℝ) :
    charge σ X (Sum.elim (flat N) v) (fullStiffness ι a b) +
      charge σ Y (Sum.elim (flat N) v) (fullStiffness ι a b) +
      charge σ Z (Sum.elim (flat N) v) (fullStiffness ι z b) =
      total (fun A => charge σ A (Sum.elim (flat N) v) (stiffness ι b)) + axialMean σ a z := by
  simp only [fullStiffness,stiffness,axialMean,total,charge_append]
  simp only [charge,Fintype.sum_unique,zero_mul]
  ring

def directionalCost (D M L E F b : ℝ) :=
  E + (18 + 3*M + (32*(1+L)+7)*D)*(1+128^2*F) +
    3/2*(128^2*F*|Real.log b|)

theorem Estimate.directional (h : Estimate G g u D 1 R L E F)
    {δ : ℝ} (hc : Stability (fun σ => g σ + axialMean σ a z) u δ q) (hn : 0 < N) (hb : 0 < b) (hu : b ≤ 1)
    (hδ : b*(1+L) ≤ δ) (hD : 1 ≤ D) (hl : 0 ≤ L) (hr : R ≤ D) (hm : 0 ≤ M)
    (ha : 0 < a) (ha' : a ≤ 1) (hz : 0 < z) (hz' : z ≤ 1)
    (hg : G.toLinearMap.IsSymmetric) (hcost : Cost G M) :
    Capped G (q + directionalCost D M L E F b - Real.log a - Real.log z/2) := by
  obtain ⟨ι,_,v,hv,hv0,hf,he⟩ := h
  have hh : Directional G (Sum.elim (flat N) v) (fullStiffness ι a b)
      (fullStiffness ι z b) D (q+E) := by
    intro σ d
    rw [axial_shift]
    change _ ≤ _ + D*fluctuations σ (Sum.elim (flat N) v)
    rw [fluctuations_append]
    linarith only [hc (join_budget hv hn hv0 hb.le hδ) σ d,he σ d,
      mul_le_mul_of_nonneg_right hr (fluctuations_nonneg d (flat N))]
  have hp := hh.capped ((flat_frame hn).append hv) hn
    (full_bounds ι ha.le ha' hb.le hu) (full_bounds ι hz.le hz' hb.le hu)
    hD (by positivity) hg hcost
  intro σ d
  have ht := hp σ d
  rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one] at ht
  unfold directionalCost
  linarith only [ht,full_record ι N ha hb,full_record ι N hz hb,
    mul_le_mul_of_nonneg_right hf (abs_nonneg (Real.log b)),
    mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 18+3*M+(32*(1+L)+7)*D)]

end Squeezing.GraphEnergy.Sharp
