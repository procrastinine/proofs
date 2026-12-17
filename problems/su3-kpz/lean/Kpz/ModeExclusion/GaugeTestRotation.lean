import Kpz.ModeExclusion.GaugeTestEntries

/-!
# Relative rotation has no loss in the number of cells

At fixed lattice momentum each spatial suffix is a phase of modulus
one. Taking the difference between times at a common cut leaves exactly
the chord of the ratio of the two time factors. This controls every
entry of the average over the reference cuts.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

variable (J : JointRows hS q Q κ)
  (a : Index α β j → Fin (d-1)) (l : Index α β j → RowLabel) (b : α → Bool)

def ratioAt (N : ℝ) (w : ℝ × Ω) :=
  conj (side J a l b N false w) * side J a l b N true w

lemma norm_timeDiff (N : ℝ) (i : Fin j) (w : ℝ × Ω) :
    ‖timeDiff J a l b N i w‖ = ‖ratioAt J a l b N w - 1‖ := by
  have ht : ‖side J a l b N false w‖ = 1 := factor_norm _ _ _ _ _ _
  have hc : conj (side J a l b N false w) * side J a l b N false w = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ht]
    simp
  have hs : ‖sheet J a l N i w‖ = 1 := factor_norm _ _ _ _ _ _
  rw [timeDiff_eq,norm_mul,hs,one_mul,ratioAt,← hc,← mul_sub,norm_mul,
    RCLike.norm_conj,ht,one_mul]

lemma turn_cross (N : ℝ) (i k : Fin j) (w : ℝ × Ω) (H : ℝ × Ω → ℂ) :
    cross (timeDiff J a l b N i) (timeDiff J a l b N k) w ≤
      2 * (cutDensity H 1 w + cutDensity H (ratioAt J a l b N) w) := by
  unfold cross cutDensity
  rw [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj,norm_timeDiff,norm_timeDiff,← sq]
  have he := norm_sub_le_norm_sub_add_norm_sub (ratioAt J a l b N w) (H w) 1
  rw [norm_sub_rev _ (H w)] at he
  simp only [Pi.one_apply]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,
    sq_nonneg (‖H w-1‖ - ‖H w-ratioAt J a l b N w‖)]

lemma turn_bound [NeZero j] (g : Geometry l K N) (R : ℝ)
    {H : ℝ × Ω → ℂ} (h₀ : Integrable (cutDensity H 1) (brillouin ⊗ₘ κ))
    (h₁ : Integrable (cutDensity H (ratioAt J a l b N)) (brillouin ⊗ₘ κ)) :
    polarized (turnTest R) (turnTest R) ((cuts β j b).factorTable a l N J) ≤
      R^2 * (2*(cutVariance N κ H 1 + cutVariance N κ H (ratioAt J a l b N))) := by
  let F := (cuts β j b).factorTable a l N J
  let B := 2*(cutVariance N κ H 1 + cutVariance N κ H (ratioAt J a l b N))
  have hb (i k : Fin j) :
      four F (true,false,i) (false,false,i) (true,false,k) (false,false,k) ≤ B := by
    obtain ⟨hi,he⟩ := four_integral J a l b g (true,false,i) (false,false,i)
      (true,false,k) (false,false,k)
    unfold F B cutVariance
    rw [he,←add_div,←mul_div_assoc,← integral_add h₀ h₁,←integral_const_mul]
    exact div_le_div_of_nonneg_right (integral_mono hi ((h₀.add h₁).const_mul 2)
      (fun w => turn_cross J a l b N i k w H)) (sq_nonneg _)
  rw [(across_turn R).expand (across_turn R)]
  calc
    _ ≤ ∑ _ : Fin j, ∑ _ : Fin j, R/j * (R/j) * B :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hb i k) (mul_self_nonneg _)
    _ = R^2 * B := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hj : (j:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
      field_simp [hj]

end Kpz.Profile.Gauge.Chain
