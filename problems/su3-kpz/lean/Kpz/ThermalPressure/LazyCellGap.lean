import Kpz.ThermalPressure.LazyCellPeriod

/-!
# The uniform grouped gap beyond a fixed radius
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton


def threshold (m : ℕ) : ℝ := 1 + 7552*(m:ℝ)^6

def cost (m : ℕ) : ℝ := 2 * (36 * ((m:ℝ)+1) + (m:ℝ)^2 + 472 * (m:ℝ)^6)

lemma cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity

lemma threshold_one (m : ℕ) : 1 ≤ threshold m :=
  le_add_of_nonneg_right (by positivity)

lemma absorb {x e q v K : ℝ} (hm : 1 ≤ (m:ℝ)) (hk : threshold m ≤ K)
    (hx : 0 ≤ x) (he : 0 ≤ e) (hs : v ≤ 36*K*(((m:ℝ)+1)*e))
    (hq : q^2 ≤ 472*(e+(4/K)*x)*x)
    (hr : (m:ℝ)*x ≤ v + (m:ℝ)^2*((m:ℝ)*q+e)) : x ≤ cost m * K * e := by
  have hK := (threshold_one _).trans hk
  have hpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have ha : (m:ℝ)^6*(472*(4/K)) ≤ 1/4 := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hpos (by norm_num)]
    unfold threshold at hk
    linarith
  have hb := mul_le_mul_of_nonneg_left hq (pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 6)
  have hd : (m:ℝ)^3*q ≤ x/2 + 472*(m:ℝ)^6*e := by
    rcases hx.eq_or_lt with hz|hp
    · have hz' : q = 0 := by rw [← hz] at hq; nlinarith
      rw [hz',mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right ha (sq_nonneg x),
      sq_nonneg ((m:ℝ)^3*q-x/2)]
  have hw : x ≤ (m:ℝ)*x := le_mul_of_one_le_left hx hm
  unfold cost
  linarith only [hw,hr,hs,hd,
    mul_le_mul_of_nonneg_right hK (show 0 ≤ ((m:ℝ)^2+472*(m:ℝ)^6)*e by positivity)]

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {K : ℝ}
  {V : PairM α (Fin d)}

/-- Uniform gap on odd powers. An individual singleton may nearly
reverse a component. The gate identities imply a near return in two steps,
and the odd grouping rules this out as a slow mode. -/
theorem large_gap [NeZero m] (hm : 2 ≤ m) (ho : Odd m) (hk : threshold m ≤ K)
    (hR : ∀ i, Commute R.R (auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)))
    (hg : AdjointGap R A (36*K)) (h : Shape R.R V)
    (hb : ∀ F : Module.End ℂ (Matrix α α ℂ),
      (∀ i X, F (adM (A i) X) = adM (A i) (F X)) →
      ∀ X ∈ Submodule.span ℂ (Set.range A),
        hn (adM V (auxHom α (Fin d) (F X))) ≤ Real.sqrt d * ((4/K)*hn (F X))) :
    AdjointGap (cellGate R m) A (cost m * K) := by
  intro F hF X hX
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one ((threshold_one _).trans hk)
  have hcov (j : ℕ) (i : Fin N) (Y : Matrix α α ℂ) :
      ((C R ^ j)*F) (adM (A i) Y) = adM (A i) (((C R ^ j)*F) Y) := by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hF,power_covariant hR]
  have hb' (j : ℕ) : hn (adM V (auxHom α (Fin d) ((C R ^ j) (F X)))) ≤
      Real.sqrt d * ((4/K)*hn (F X)) := by
    apply (hb _ (hcov j) X hX).trans
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Real.sqrt_nonneg _)
    simpa only [pow_zero] using! decreasing R (F X) (Nat.zero_le j)
  have hr := (sum_distance R m (F X)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (one_return R m (F X) ho) (sq_nonneg _)))
  have hd := absorb (by exact_mod_cast (by omega : 1 ≤ m)) hk (hn_nonneg _) size_nonneg
    (sum_gap m hR hg (by positivity) F hF hX) (repeat_two hm (by positivity) h hb') hr
  rw [size_factor,normalizedHS,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hd (Real.sqrt_nonneg _)


end OddCell

end Kpz.ThermalPressure.HalfLine
