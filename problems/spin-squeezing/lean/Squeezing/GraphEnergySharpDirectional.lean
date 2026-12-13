module

public import Squeezing.GraphEnergySharpPeel

@[expose] public section

/-!
# Separate stiffnesses for planar and axial measurements

Close to the transition only the two planar readings of the
uniform spin are soft. Charging the same price for all three readings
would lose a power of the volume in the partition function.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι] {G H σ : Op N}
  {v : ι → Fin N → ℝ} {k l : ι → ℝ} {L D M q : ℝ}

theorem price_bound (hn : 0 < N) (k : ι → ℝ) :
    recordPrice (precision N k) ≤
      (11/2:ℝ)*Fintype.card ι + (1/2:ℝ)*∑ i, -Real.log (max (k i) (N:ℝ)⁻¹) := by
  have hh (i) : 2+Real.log 4-Real.log (precision N k i)/2 ≤
      11/2+1/2*(-Real.log (max (k i) (N:ℝ)⁻¹)) := by
    have he : 0 < max (k i) (N:ℝ)⁻¹ := lt_max_of_lt_right (by positivity)
    rw [precision,Real.log_div he.ne' (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine (Finset.sum_le_sum fun i _ => hh i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum,mul_comm (Fintype.card ι:ℝ)]

def Directional (G : Op N) (v : ι → Fin N → ℝ) (k l : ι → ℝ) (D q : ℝ) :=
  ∀ σ : Op N, ∀ d : Density σ, d.entropy + mean σ G ≤
    q - (charge σ X v k + charge σ Y v k + charge σ Z v l) +
      D*total (fun A => fluct σ A v)

theorem Directional.trials (h : Directional G v k l D q) (hv : Frame v L) (hn : 0 < N)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1) (hz : ∀ i, 0 ≤ l i ∧ l i ≤ 1)
    (hD : 1 ≤ D) (a b c : ι → ℝ) :
    Capped (G - (D:ℂ) • (losses X v a + losses Y v b) - (D:ℂ) • losses Z v c)
      (q + 3/4*Fintype.card ι - debit (precision N k) a - debit (precision N k) b -
        debit (precision N l) c) := by
  intro σ d
  have hh := h σ d
  simp only [total] at hh
  rw [mean_sub,mean_sub,mean_scale,mean_scale,mean_add]
  linarith only [hh,hv.affine hn hk hD d x_axis a,hv.affine hn hk hD d y_axis b,
    hv.affine hn hz hD d z_axis c]

theorem Directional.capped (h : Directional G v k l D q) (hv : Frame v L) (hn : 0 < N)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hz : ∀ i, 0 ≤ l i ∧ l i ≤ 1) (hD : 1 ≤ D) (hl : 0 ≤ L)
    (hg : G.toLinearMap.IsSymmetric) (hc : Cost G M) :
    Capped G (q + (18 + 3*M + (32*L+7)*D)*Fintype.card ι +
      (∑ i, -Real.log (max (k i) (N:ℝ)⁻¹)) +
      1/2 * ∑ i, -Real.log (max (l i) (N:ℝ)⁻¹)) := by
  let r := (Fintype.card ι:ℝ)
  let a := precision N k
  let q₂ := q + 3/4*r + (M+D*(8*L+8*L+1))*r + recordPrice (precision N l)
  let q₁ := q₂ + (M+(2*D)*(8*L+1))*r + recordPrice a
  have hd : 0 ≤ D := le_trans (by norm_num) hD
  have h₂ (x y : ι → ℝ) :
      Capped (G - ((2*D:ℝ):ℂ) • losses X v x - ((2*D:ℝ):ℂ) • losses Y v y)
        (q₂ - debit a x - debit a y) := by
    have he := peel (H:=losses X v x + losses Y v y)
      (q:=q + 3/4*r - debit a x - debit a y) hv hn hz z_axis hd hg hc
      ((losses_symm x_axis v x).add (losses_symm y_axis v y))
      ((hv.prior hl x_axis x).add (hv.prior hl y_axis y)) (h.trials hv hn hk hz hD x y)
    intro σ d
    have ht := he σ d
    rw [mean_sub,mean_scale,mean_add] at ht
    rw [mean_sub,mean_sub,mean_scale,mean_scale]
    unfold q₂ a r
    linarith only [ht]
  have h₁ (x : ι → ℝ) :
      Capped (G - ((2*(2*D):ℝ):ℂ) • losses X v x) (q₁ - debit a x) := by
    have he := peel (H:=losses X v x) (q:=q₂ - debit a x) hv hn hk y_axis (by positivity : 0 ≤ 2*D) hg hc
      (losses_symm x_axis v x) (hv.prior hl x_axis x) (h₂ x)
    intro σ d
    have ht := he σ d
    unfold q₁ a r
    unfold a at ht
    linarith only [ht]
  have h₀ := peel_last (q:=q₁) hv hn hk x_axis (by positivity : 0 ≤ 2*(2*D)) hg hc h₁
  intro σ d
  have ht := h₀ σ d
  unfold q₁ q₂ a r at ht
  linarith only [ht,price_bound hn k,price_bound hn l,Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

end Squeezing.GraphEnergy.Sharp
