import Kpz.ThermalPressure.RowResolution
import Kpz.ThermalPressure.PhaseSine
import Kpz.ThermalPressure.RowWidth
import Kpz.ThermalPressure.HatSeries

/-!
# Explicit bounds on the terms of the resolution price

The price of the resolution of a frequency is a sum of explicit terms. This
file bounds the sums over the rows of width at most `3M`, the integrals of the
weights, the tails and cells of a band density, and the error of the sine
symbol by simple expressions in the parameters.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

namespace RowSum

variable {d : ℕ} {M A U : ℝ} {J : ℂ} {P W : Family d}

lemma floor_le_three (hM : 0 ≤ M) : (⌊3*M⌋₊ : ℝ) ≤ 3*M := Nat.floor_le (by linarith)

lemma rowSupport_card (hM : 0 ≤ M) : ((rowSupport d M).card : ℝ) ≤ d*(3*M) := by
  rw [rowSupport,Finset.card_product,Finset.card_univ,Fintype.card_fin,Finset.card_range]
  push_cast
  have h₁ : ((d-1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  exact mul_le_mul h₁ (floor_le_three hM) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma bill_le (hA : 0 ≤ A) (hM : 1 ≤ M) :
    bill d M A J 1 ≤ π*A*d*(1 + Real.log (3*M) + 3*‖J‖*M) := by
  set n := ⌊3*M⌋₊ with hn_def
  have hn : (n:ℝ) ≤ 3*M := floor_le_three (by linarith)
  have hsum : ∀ i ∈ rowSupport d M, π * price A J i / width i ^ 1 =
      π*A*(1/((i.2:ℝ)+1) + ‖J‖) := by
    intro i _
    have : (0:ℝ) < i.2+1 := by positivity
    simp only [price,width,pow_one]
    field_simp
  rw [bill,Finset.sum_congr rfl hsum,rowSupport,Finset.sum_product]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hh : ∑ s ∈ Finset.range n, (1/((s:ℝ)+1)) ≤ 1 + Real.log (3*M) := by
    have h₁ := harmonic_le_one_add_log n
    have h₂ : (_root_.harmonic n : ℝ) = ∑ s ∈ Finset.range n, (1/((s:ℝ)+1)) := by
      rw [_root_.harmonic]
      push_cast
      simp [one_div]
    rw [← h₂]
    refine h₁.trans (add_le_add_right ?_ 1)
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (by exact_mod_cast h) hn
  have hd : ((d-1:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  have hJ := norm_nonneg J
  have hl : 0 ≤ 1 + Real.log (3*M) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 3*M by linarith); linarith
  have hπ := Real.pi_pos
  calc ((d-1:ℕ):ℝ) * (π*A*(∑ s ∈ Finset.range n, 1/((s:ℝ)+1) + n*‖J‖))
      ≤ d * (π*A*((1 + Real.log (3*M)) + 3*M*‖J‖)) := by
        apply mul_le_mul hd _ (by positivity) (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add hh (mul_le_mul_of_nonneg_right hn hJ)
    _ = π*A*d*(1 + Real.log (3*M) + 3*‖J‖*M) := by ring

/-- Without a derivative the bill is of second order in the cutoff scale. -/
lemma bill_static (hA : 0 ≤ A) (hM : 1 ≤ M) :
    bill d M A J 0 ≤ 3*M*(π*A*d*(1 + Real.log (3*M) + 3*‖J‖*M)) := by
  have hJ := norm_nonneg J
  have hrow : ∀ i ∈ rowSupport d M, π * price A J i / width i ^ 0 ≤ π*(A*(1+‖J‖*(3*M))) := by
    intro i hi
    rw [pow_zero,div_one]
    unfold price
    have := active_bound hM hi
    gcongr
  have hl : 0 ≤ Real.log (3*M) := Real.log_nonneg (by linarith)
  calc bill d M A J 0 ≤ ∑ i ∈ rowSupport d M, π*(A*(1+‖J‖*(3*M))) := Finset.sum_le_sum hrow
    _ = (rowSupport d M).card * (π*(A*(1+‖J‖*(3*M)))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ d*(3*M)*(π*(A*(1+‖J‖*(3*M)))) :=
        mul_le_mul_of_nonneg_right (rowSupport_card (by linarith)) (by positivity)
    _ = 3*M*(π*A*d*(1 + 3*‖J‖*M)) := by ring
    _ ≤ 3*M*(π*A*d*(1 + Real.log (3*M) + 3*‖J‖*M)) := by gcongr; linarith

/-- The weights of a frequency, integrated against `1+|x|` and summed over the rows. -/
lemma weight_integral_le {r : ℕ} (hS : Shape P W r J A) (hM : 1 ≤ M) :
    ∑ i ∈ rowSupport d M, ∫ x, |g W r i x * (1+|x|)| ≤ d*(3*M)*(π*(A*(1+‖J‖*(3*M)))) := by
  have hc := (Kpz.Profile.Cut.cauchy_kernel (U := 1) one_pos)
  have hrow (i : RowIndex d) (hi : i ∈ rowSupport d M) :
      ∫ x, |g W r i x * (1+|x|)| ≤ π*(A*(1+‖J‖*(3*M))) := by
    have hw := width_pos i
    have hw₁ : 1 ≤ width i := by unfold width; simp
    have hp : 0 ≤ price A J i := price_nonneg hS.nonneg J i
    have hpi : price A J i ≤ A*(1+‖J‖*(3*M)) := by
      unfold price
      have := active_bound hM hi
      have := hS.nonneg
      gcongr
    have hpt (x : ℝ) : |g W r i x * (1+|x|)| ≤ price A J i * (1/(1+|x|)^2) := by
      have hx : 0 ≤ |x| := abs_nonneg x
      have hm := hS.main i x
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1+|x|)]
      have hX : 1 + |x| ≤ width i + |x| := by linarith
      have hX₀ : 0 < width i + |x| := by linarith
      calc |g W r i x| * (1+|x|) ≤ price A J i * width i / (width i+|x|)^(4+r) * (width i+|x|) :=
            mul_le_mul hm hX (by positivity) (by positivity)
        _ = price A J i * (width i / (width i + |x|)) * (1/(width i+|x|)^(2+r)) := by
            rw [show 4 + r = (2 + r) + 1 + 1 by ring,pow_succ,pow_succ]
            field_simp
        _ ≤ price A J i * 1 * (1/(1+|x|)^2) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left
              ((div_le_one hX₀).mpr (by linarith)) hp) _ (by positivity) (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
            calc (1+|x|)^2 ≤ (width i + |x|)^2 := by gcongr
              _ ≤ (width i + |x|)^(2+r) := pow_le_pow_right₀ (by linarith) (by omega)
        _ = _ := by ring
    calc ∫ x, |g W r i x * (1+|x|)|
        ≤ ∫ x, price A J i * (1/(1+|x|)^2) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hc.1.const_mul _)
            (ae_of_all _ hpt)
      _ = price A J i * ∫ x : ℝ, 1/(1+|x|)^2 := integral_const_mul _ _
      _ ≤ A*(1+‖J‖*(3*M)) * (π/1) := mul_le_mul hpi hc.2
            (integral_nonneg fun _ => by positivity) (by have := hS.nonneg; positivity)
      _ = π*(A*(1+‖J‖*(3*M))) := by ring
  have hA := hS.nonneg
  calc ∑ i ∈ rowSupport d M, ∫ x, |g W r i x * (1+|x|)|
      ≤ ∑ i ∈ rowSupport d M, π*(A*(1+‖J‖*(3*M))) := Finset.sum_le_sum hrow
    _ = (rowSupport d M).card * (π*(A*(1+‖J‖*(3*M)))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ d*(3*M)*(π*(A*(1+‖J‖*(3*M)))) :=
        mul_le_mul_of_nonneg_right (rowSupport_card (by linarith)) (by positivity)

variable {b : RowIndex d × ℝ → ℝ} {r : ℕ} {X Δ : ℝ}

lemma _root_.Kpz.ThermalPressure.BandBound.nonneg_const (h : BandBound M U r b) (hM : 0 < M) (i : RowIndex d) : 0 ≤ U := by
  have h₀ := (abs_nonneg (b (i,0))).trans (h.decay (i,0))
  have : 0 < (M + |(0:ℝ)|)^(4+r) := by positivity
  exact (div_nonneg_iff.mp h₀).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr this))

/-- The integral of one row of a band density. -/
lemma band_row_le (h : BandBound M U r b) (hM : 1 ≤ M) (i : RowIndex d) :
    ∫ u, |b (i,u)| ≤ U*π := by
  have hc := Kpz.Profile.Cut.cauchy_kernel (U := M) (by linarith)
  have hU : 0 ≤ U := h.nonneg_const (by linarith) i
  have hpt (u : ℝ) : |b (i,u)| ≤ U * (1/(M+|u|)^2) := by
    have hX : 1 ≤ M + |u| := by have := abs_nonneg u; linarith
    refine (h.decay (i,u)).trans ?_
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hU
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ hX (by omega)
  calc ∫ u, |b (i,u)| ≤ ∫ u, U * (1/(M+|u|)^2) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hc.1.const_mul _)
          (ae_of_all _ hpt)
    _ = U * ∫ u : ℝ, 1/(M+|u|)^2 := integral_const_mul _ _
    _ ≤ U * (π/M) := mul_le_mul_of_nonneg_left hc.2 hU
    _ ≤ U*π := by
        apply mul_le_mul_of_nonneg_left _ hU
        exact div_le_self Real.pi_pos.le hM

/-- The tail of one row of a band density beyond `X`. -/
lemma band_tail_le (h : BandBound M U r b) (hM : 1 ≤ M) (hX : 0 < X) (i : RowIndex d) :
    ∫ u in (Set.Ioc (-X) X)ᶜ, |b (i,u)| ≤ U*π/X^(2+r) := by
  have hc := Kpz.Profile.Cut.cauchy_kernel (U := M) (by linarith)
  have hU : 0 ≤ U := h.nonneg_const (by linarith) i
  have hs : MeasurableSet (Set.Ioc (-X) X)ᶜ := measurableSet_Ioc.compl
  have hpt (u : ℝ) : (Set.Ioc (-X) X)ᶜ.indicator (fun u => |b (i,u)|) u ≤
      U/X^(2+r) * (1/(M+|u|)^2) := by
    by_cases hu : u ∈ (Set.Ioc (-X) X)ᶜ
    · rw [Set.indicator_of_mem hu]
      have hux : X ≤ |u| := by
        simp only [Set.mem_compl_iff,Set.mem_Ioc,not_and_or,not_lt,not_le] at hu
        rcases hu with hu | hu
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hu.le
      have h₁ : 0 < M + |u| := by have := abs_nonneg u; linarith
      refine (h.decay (i,u)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc U = U/X^(2+r) * (1/(M+|u|)^2) * ((M+|u|)^2 * X^(2+r)) := by field_simp
        _ ≤ U/X^(2+r) * (1/(M+|u|)^2) * (M+|u|)^(4+r) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hX' : X^(2+r) ≤ (M+|u|)^(2+r) := by gcongr; linarith
            calc (M+|u|)^2 * X^(2+r) ≤ (M+|u|)^2 * (M+|u|)^(2+r) := by gcongr
              _ = (M+|u|)^(4+r) := by rw [← pow_add]; ring_nf
    · rw [Set.indicator_of_notMem hu]
      positivity
  rw [← integral_indicator hs]
  calc ∫ u, (Set.Ioc (-X) X)ᶜ.indicator (fun u => |b (i,u)|) u
      ≤ ∫ u, U/X^(2+r) * (1/(M+|u|)^2) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => Set.indicator_nonneg
          (fun _ _ => abs_nonneg _) u) (hc.1.const_mul _) (ae_of_all _ hpt)
    _ = U/X^(2+r) * ∫ u : ℝ, 1/(M+|u|)^2 := integral_const_mul _ _
    _ ≤ U/X^(2+r) * (π/M) := mul_le_mul_of_nonneg_left hc.2 (by positivity)
    _ ≤ U/X^(2+r) * π := mul_le_mul_of_nonneg_left (div_le_self Real.pi_pos.le hM) (by positivity)
    _ = U*π/X^(2+r) := by ring

/-- A cell of a band density is at most its length times the bound of the density. -/
lemma cell_le (h : BandBound M U r b) (hM : 1 ≤ M) (hΔ : 0 ≤ Δ) (K k : ℕ) (i : RowIndex d) :
    |SineSymbol.cell b Δ K i k| ≤ U*Δ := by
  have hU : 0 ≤ U := h.nonneg_const (by linarith) i
  have hb (u : ℝ) : ‖b (i,u)‖ ≤ U := by
    rw [Real.norm_eq_abs]
    refine (h.decay (i,u)).trans (div_le_self hU ?_)
    have : 1 ≤ M + |u| := by have := abs_nonneg u; linarith
    exact one_le_pow₀ this
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := Riemann.node Δ K k) (b := Riemann.node Δ K (k+1)) (f := fun u => b (i,u))
    (C := U) (fun u _ => hb u)
  rw [Real.norm_eq_abs] at h₁
  refine h₁.trans_eq ?_
  rw [Riemann.node,Riemann.node]
  push_cast
  rw [show ((k:ℝ)+1-K)*Δ - ((k:ℝ)-K)*Δ = Δ by ring,abs_of_nonneg hΔ]

open SineSymbol in
/-- The error of the sine symbol for a probability law, in terms of the parameters. -/
lemma bound_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ThermalHierarchy.Flows} {B h t τ : ℝ} {K : ℕ}
    (hb : BandBound M U r b) (hM : 1 ≤ M) (hU : 0 ≤ U) (hB : 1 ≤ B) (hh : 0 ≤ h) (hΔ : 0 ≤ Δ)
    (hX : 0 < (K:ℝ)*Δ) (ht : |t| ≤ τ) :
    bound μ c r b M B Δ K h t ≤
      (∑ j ∈ c.support, |c j| * ((j+r:ℕ) * ((1 + PhaseEnergy.jetCost (j+r+1))/2))) * τ * h * B +
      (∑ k ∈ Finset.range (Frequency.order c r + 1), (k:ℝ)) * h * (8*(Real.log B + 4)) +
      d*(3*M) * τ * (U*π) * (1/((K:ℝ)*Δ)^(2+r) + 8*(Real.log B + 4)*Δ) +
      d*(3*M) * (2*K) * (2*τ^2*(U*Δ)^2) := by
  have hμ : μ.real Set.univ = 1 := by simp
  have hτ : 0 ≤ τ := (abs_nonneg t).trans ht
  have hlB := Real.log_nonneg hB
  have hsl : PhaseEnergy.slope μ B = 8*(Real.log B + 4) := by
    rw [PhaseEnergy.slope,hμ]; ring
  have hjc (j : ℕ) : 0 ≤ PhaseEnergy.jetCost j := PhaseEnergy.jetCost_nonneg j
  unfold bound
  rw [hμ,hsl]
  have e₁ : |t| * ∑ j ∈ c.support, |c j| * ((j+r:ℕ) * h * ((1 + PhaseEnergy.jetCost (j+r+1) * B)/2))
      ≤ (∑ j ∈ c.support, |c j| * ((j+r:ℕ) * ((1 + PhaseEnergy.jetCost (j+r+1))/2))) * τ * h * B := by
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := hjc (j+r+1)
    have h₁ : 1 + PhaseEnergy.jetCost (j+r+1) * B ≤ (1 + PhaseEnergy.jetCost (j+r+1)) * B := by
      nlinarith
    have h₂ : (0:ℝ) ≤ (j+r:ℕ) := Nat.cast_nonneg _
    calc |t| * (|c j| * ((j+r:ℕ) * h * ((1 + PhaseEnergy.jetCost (j+r+1) * B)/2)))
        ≤ τ * (|c j| * ((j+r:ℕ) * h * (((1 + PhaseEnergy.jetCost (j+r+1)) * B)/2))) := by
          apply mul_le_mul ht _ (by positivity) hτ
          gcongr
      _ = _ := by ring
  have e₂ : ∑ k ∈ Finset.range (Frequency.order c r + 1), (k:ℝ) * h * (8*(Real.log B + 4)) =
      (∑ k ∈ Finset.range (Frequency.order c r + 1), (k:ℝ)) * h * (8*(Real.log B + 4)) := by
    rw [Finset.sum_mul,Finset.sum_mul]
  have e₃ : |t| * ∑ i ∈ rowSupport d M, (1 * (∫ u in (Set.Ioc (-((K:ℝ)*Δ)) ((K:ℝ)*Δ))ᶜ, |b (i,u)|) +
      8*(Real.log B + 4) * Δ * ∫ u, |b (i,u)|) ≤
      d*(3*M) * τ * (U*π) * (1/((K:ℝ)*Δ)^(2+r) + 8*(Real.log B + 4)*Δ) := by
    have hrow : ∀ i ∈ rowSupport d M, 1 * (∫ u in (Set.Ioc (-((K:ℝ)*Δ)) ((K:ℝ)*Δ))ᶜ, |b (i,u)|) +
        8*(Real.log B + 4) * Δ * ∫ u, |b (i,u)| ≤
        (U*π) * (1/((K:ℝ)*Δ)^(2+r) + 8*(Real.log B + 4)*Δ) := by
      intro i _
      have h₁ := band_tail_le hb hM hX i
      have h₂ := band_row_le hb hM i
      have h₃ : 8*(Real.log B + 4) * Δ * ∫ u, |b (i,u)| ≤ 8*(Real.log B + 4) * Δ * (U*π) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      calc _ ≤ U*π/((K:ℝ)*Δ)^(2+r) + 8*(Real.log B + 4) * Δ * (U*π) := by
            rw [one_mul]; exact add_le_add h₁ h₃
        _ = _ := by ring
    have hs := Finset.sum_le_sum hrow
    rw [Finset.sum_const,nsmul_eq_mul] at hs
    have hn : 0 ≤ (U*π) * (1/((K:ℝ)*Δ)^(2+r) + 8*(Real.log B + 4)*Δ) := by positivity
    calc _ ≤ τ * (((rowSupport d M).card:ℝ) * ((U*π) * (1/((K:ℝ)*Δ)^(2+r) + 8*(Real.log B + 4)*Δ))) :=
          mul_le_mul ht hs (Finset.sum_nonneg fun i _ => by
            have := integral_nonneg (μ := (volume : Measure ℝ)) (fun u => abs_nonneg (b (i,u)))
            have := setIntegral_nonneg (μ := volume) (s := (Set.Ioc (-((K:ℝ)*Δ)) ((K:ℝ)*Δ))ᶜ)
              measurableSet_Ioc.compl (fun u _ => abs_nonneg (b (i,u)))
            positivity) hτ
      _ ≤ τ * (d*(3*M) * ((U*π) * (1/((K:ℝ)*Δ)^(2+r) + 8*(Real.log B + 4)*Δ))) := by
          gcongr; exact rowSupport_card (by linarith)
      _ = _ := by ring
  have e₄ : 1 * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2 ≤
      d*(3*M) * (2*K) * (2*τ^2*(U*Δ)^2) := by
    rw [one_mul]
    have hcell : ∀ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2 ≤
        (2*K) * (2*τ^2*(U*Δ)^2) := by
      intro i _
      have : ∀ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2 ≤ 2*τ^2*(U*Δ)^2 := by
        intro k _
        have hc := cell_le hb hM hΔ K k i
        have : (t * cell b Δ K i k)^2 ≤ (τ*(U*Δ))^2 := by
          rw [← sq_abs, abs_mul]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul ht hc (abs_nonneg _) hτ) 2
        nlinarith
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast; ring
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_assoc (d*(3*M) : ℝ)]
    exact mul_le_mul_of_nonneg_right (rowSupport_card (by linarith)) (by positivity)
  rw [e₂] at *
  linarith [e₁,e₃,e₄]

open ThermalHierarchy PhaseEnergy in
/-- The price of the resolution for a measure of mass at most one, in terms of bounds for the
bill of the rows and for the second moment. -/
lemma price_le_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ.real Set.univ ≤ 1) {site : RowIndex d} {c : Flows}
    {A E K D T B L δ ε Bl Mp : ℝ} {m r : ℕ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K) (hT : 1/2 ≤ T) (hT₁ : T < 1)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hbill : bill d M A J r ≤ Bl) (h₂ : momentPrice μ d r c M B U ≤ Mp) :
    resolutionPrice μ site c M A E K D T B L U δ ε J r m ≤
      δ + Mp/(δ*2^m) +
      m*(π^2/4*(d*(3*M)*(E*((1-T)*(π + 16*(Real.log B + 4)*(-Real.log (1-T))))) +
        (loss T L + K + 11)*D^2*Bl +
        |c 0| * ((π^3/24)*D^2*width site^4) + ε)) := by
  have hμ₀ : 0 ≤ μ.real Set.univ := measureReal_nonneg
  have hlB := Real.log_nonneg hB
  have hlT : 0 ≤ -Real.log (1-T) := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have hT₀ : 0 < 1 - T := by linarith
  have hπ := Real.pi_pos
  unfold resolutionPrice
  have h₁ : μ.real Set.univ * δ ≤ δ := by nlinarith
  have h₃ : (budget μ site c M A E K D T B L J r : ℝ) ≤
      d*(3*M)*(E*((1-T)*(π + 16*(Real.log B + 4)*(-Real.log (1-T))))) +
        (loss T L + K + 11)*D^2*Bl +
        |c 0| * ((π^3/24)*D^2*width site^4) := by
    unfold budget
    have hmc : momentCost μ T B ≤ π + 16*(Real.log B + 4)*(-Real.log (1-T)) := by
      unfold momentCost PhaseEnergy.slope
      have hs : 8*((Real.log B + 2)*μ.real Set.univ + 2) ≤ 8*(Real.log B + 4) := by nlinarith
      have hT0 : 0 < T := by linarith
      have : 8*((Real.log B + 2)*μ.real Set.univ + 2) * (-Real.log (1-T)) / T ≤
          16*(Real.log B + 4)*(-Real.log (1-T)) := by
        rw [div_le_iff₀ hT0]
        have h1 : 8*((Real.log B + 2)*μ.real Set.univ + 2) ≤ 16*(Real.log B + 4)*T := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hlT]
      nlinarith
    have hmc₀ : 0 ≤ momentCost μ T B := by
      unfold momentCost PhaseEnergy.slope
      have hT0 : 0 < T := by linarith
      positivity
    have hl := loss_nonneg hT hT₁ hL
    have hcard := rowSupport_card (d := d) (by linarith : 0 ≤ M)
    apply add_le_add (add_le_add _ _) le_rfl
    · rw [mul_assoc E]
      apply mul_le_mul hcard _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hE
      exact mul_le_mul_of_nonneg_left hmc hT₀.le
    · apply mul_le_mul_of_nonneg_left hbill (by positivity)
  have h₄ : 0 ≤ (budget μ site c M A E K D T B L J r : ℝ) + ε := by
    unfold budget
    have hl := loss_nonneg hT hT₁ hL
    have hmc₀ : 0 ≤ momentCost μ T B := by
      unfold momentCost PhaseEnergy.slope
      have hT0 : 0 < T := by linarith
      positivity
    have := bill_nonneg d M hA J r
    positivity
  have h₅ : (m:ℝ)*(π^2/4*(budget μ site c M A E K D T B L J r + ε)) ≤
      m*(π^2/4*(d*(3*M)*(E*((1-T)*(π + 16*(Real.log B + 4)*(-Real.log (1-T))))) +
        (loss T L + K + 11)*D^2*Bl +
        |c 0| * ((π^3/24)*D^2*width site^4) + ε)) := by
    gcongr
  have h₆ : momentPrice μ d r c M B U / (δ*2^m) ≤ Mp/(δ*2^m) :=
    div_le_div_of_nonneg_right h₂ (by positivity)
  linarith

open ThermalHierarchy PhaseEnergy in
/-- The price of the resolution of the time frequency for a measure of mass at most one. -/
lemma price_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ.real Set.univ ≤ 1) {site : RowIndex d} {c : Flows}
    {A E K D T B L δ ε : ℝ} {m : ℕ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K) (hT : 1/2 ≤ T) (hT₁ : T < 1)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ) (hε : 0 ≤ ε) :
    resolutionPrice μ site c M A E K D T B L U δ ε J 1 m ≤
      δ + (2*((c.support.card:ℝ) * ∑ j ∈ c.support, (c j)^2 * (jetCost (j+1) * B)) +
          2*((3*d*π)*U)^2)/(δ*2^m) +
      m*(π^2/4*(d*(3*M)*(E*((1-T)*(π + 16*(Real.log B + 4)*(-Real.log (1-T))))) +
        (loss T L + K + 11)*D^2*(π*A*d*(1 + Real.log (3*M) + 3*‖J‖*M)) +
        |c 0| * ((π^3/24)*D^2*width site^4) + ε)) := by
  have hμ₀ : 0 ≤ μ.real Set.univ := measureReal_nonneg
  have h₂ : momentPrice μ d 1 c M B U ≤ 2*((c.support.card:ℝ) * ∑ j ∈ c.support,
      (c j)^2 * (jetCost (j+1) * B)) + 2*((3*d*π)*U)^2 := by
    unfold momentPrice frequencyCost
    have hcol : ∀ j ∈ c.support, (c j)^2 * columnCost μ B (j+1) = (c j)^2 * (jetCost (j+1) * B) := by
      intro j _
      simp [columnCost]
    rw [Finset.sum_congr rfl hcol]
    have hM3 : 1 ≤ M^(2+1) := one_le_pow₀ hM
    have : μ.real Set.univ * (2 * ((3*d*π)*U / M^(2+1))^2) ≤ 2*((3*d*π)*U)^2 := by
      have h₃ : ((3*d*π)*U / M^(2+1))^2 ≤ ((3*d*π)*U)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_self (by positivity) hM3
      nlinarith
    linarith
  exact price_le_of hμ hM hA hE hK hT hT₁ hB hL hδ hε (bill_le (d := d) (J := J) hA hM) h₂

open ThermalHierarchy PhaseEnergy in
/-- The price of the resolution of the static frequency for a measure of mass at most one. -/
lemma price_static {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ.real Set.univ ≤ 1) {site : RowIndex d} {A E K D T B L δ ε : ℝ} {m : ℕ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K) (hT : 1/2 ≤ T) (hT₁ : T < 1)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ) (hε : 0 ≤ ε) :
    resolutionPrice μ site (Finsupp.single 0 1) M A E K D T B L U δ ε J 0 m ≤
      δ + (2*π^2 + 2*((3*d*π)*U)^2)/(δ*2^m) +
      m*(π^2/4*(d*(3*M)*(E*((1-T)*(π + 16*(Real.log B + 4)*(-Real.log (1-T))))) +
        (loss T L + K + 11)*D^2*(3*M*(π*A*d*(1 + Real.log (3*M) + 3*‖J‖*M))) +
        |(Finsupp.single 0 1 : Flows) 0| * ((π^3/24)*D^2*width site^4) + ε)) := by
  have hμ₀ : 0 ≤ μ.real Set.univ := measureReal_nonneg
  have h₂ : momentPrice μ d 0 (Finsupp.single 0 1) M B U ≤ 2*π^2 + 2*((3*d*π)*U)^2 := by
    unfold momentPrice frequencyCost
    rw [Finsupp.support_single _ one_ne_zero]
    simp only [Finset.card_singleton,Finset.sum_singleton,Finsupp.single_eq_same,columnCost]
    have hM3 : 1 ≤ M^(2+0) := one_le_pow₀ hM
    have h₃ : ((3*d*π)*U / M^(2+0))^2 ≤ ((3*d*π)*U)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_self (by positivity) hM3
    have h₄ : μ.real Set.univ * (2 * ((3*d*π)*U / M^(2+0))^2) ≤ 2*((3*d*π)*U)^2 := by nlinarith
    have h₅ : μ.real Set.univ * π^2 ≤ π^2 := by nlinarith [sq_nonneg π]
    simp only [Nat.cast_one,one_mul,one_pow,add_zero,if_true] at *
    linarith
  exact price_le_of hμ hM hA hE hK hT hT₁ hB hL hδ hε (bill_static (d := d) (J := J) hA hM) h₂

/-- The logarithm of a product is at most the sum of the logarithms, shifted by one. -/
lemma log_one_add_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + x*y) ≤ Real.log (1+x) + Real.log (1+y) := by
  rw [← Real.log_mul (by linarith) (by linarith)]
  exact Real.log_le_log (by positivity) (by nlinarith)

lemma log_one_add_pow_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    Real.log (1 + x^n) ≤ n * Real.log (1+x) := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  have := pow_add_pow_le zero_le_one hx hn
  rwa [one_pow] at this

lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have := Real.add_one_le_exp x
  rw [Real.log_le_iff_le_exp (by linarith)]
  linarith

/-- The Fourier coefficients of a hat of half width at most one. -/
lemma hatCoeff_le {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (n : ℤ) : |hatCoeff h n| ≤ 1/h := by
  have hπ := Real.pi_gt_three
  unfold hatCoeff
  split_ifs with hn
  · rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) hh]
    nlinarith
  · have hn' : (1:ℝ) ≤ (n:ℝ)^2 := by
      have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      have h₂ : 1 ≤ |(n:ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      nlinarith [sq_abs (n:ℝ)]
    have hc := Real.neg_one_le_cos (n*h)
    have hc' := Real.cos_le_one (n*h)
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)),div_le_div_iff₀ (by positivity) hh]
    nlinarith [mul_le_mul_of_nonneg_left hn' (by positivity : (0:ℝ) ≤ π*h)]

open ThermalHierarchy in
/-- The weights of the word of a frequency at unit time. -/
lemma weight_le {c : Flows} {r : ℕ} {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (k : ℕ) :
    |Frequency.weight c r h 1 k| ≤
      (∑ j ∈ c.support, |c j|) * 2^(Frequency.order c r) * (1/h)^(Frequency.order c r) := by
  unfold Frequency.weight
  rw [one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjo := Frequency.le_order (c := c) (r := r) hj
  rw [abs_mul,abs_mul,abs_inv,abs_of_pos (pow_pos hh _)]
  have hco : |Frequency.coeff (j+r) k| ≤ 2^(Frequency.order c r) := by
    unfold Frequency.coeff
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    calc ((j+r).choose k : ℝ) ≤ 2^(j+r) := by exact_mod_cast Nat.choose_le_two_pow _ _
      _ ≤ 2^(Frequency.order c r) := pow_le_pow_right₀ (by norm_num) hjo
  have hhp : (h^(j+r))⁻¹ ≤ (1/h)^(Frequency.order c r) := by
    rw [← one_div,← one_div_pow]
    exact pow_le_pow_right₀ (by rw [le_div_iff₀ hh]; linarith) hjo
  calc |c j| * ((h^(j+r))⁻¹ * |Frequency.coeff (j+r) k|)
      ≤ |c j| * ((1/h)^(Frequency.order c r) * 2^(Frequency.order c r)) := by
        gcongr
    _ = _ := by ring

open ThermalHierarchy SineSymbol in
/-- The number of factors of the word of a frequency, for times of modulus at most `τ`. -/
lemma wordBound_le {c : Flows} {r : ℕ} {h τ : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hτ : 0 ≤ τ) :
    (wordBound c r h τ : ℝ) ≤ 2*(Frequency.order c r + 1)*
      (τ*((∑ j ∈ c.support, |c j|) * 2^(Frequency.order c r) * (1/h)^(Frequency.order c r)) + 1) := by
  unfold wordBound
  push_cast
  have hk : ∀ k ∈ Finset.range (Frequency.order c r + 1),
      ((⌊τ * |Frequency.weight c r h 1 k|⌋₊:ℝ) + 1) * 2 ≤
      2*(τ*((∑ j ∈ c.support, |c j|) * 2^(Frequency.order c r) * (1/h)^(Frequency.order c r)) + 1) := by
    intro k _
    have h₂ := Nat.floor_le (mul_nonneg hτ (abs_nonneg (Frequency.weight c r h 1 k)))
    have h₃ := mul_le_mul_of_nonneg_left (weight_le (c := c) (r := r) hh h₁ k) hτ
    nlinarith
  refine (Finset.sum_le_sum hk).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast; ring

end RowSum

end Kpz.ThermalPressure
