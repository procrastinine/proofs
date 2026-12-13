module

public import Squeezing.WardSupport
public import Squeezing.WardThird

@[expose] public section

/-!
# Iterated commutator estimates at bounded interaction strength

The observable A is a sum of single-site terms. Iterating support
bounds three times keeps the first correction to the bare third
moment linear in the volume and quadratic in the field.
-/

noncomputable section
namespace Squeezing.Ward
open TowerIdentity ChainOperators

variable {N k : ℕ} {A H B C D : Op N} {J b c d : ℝ}

def localityFactor (k : ℕ) : ℝ :=
  16*((k:ℝ)+1)*(2*k+1)*(3*k+1)

theorem localityFactor_nonneg (k : ℕ) : 0 ≤ localityFactor k := by
  unfold localityFactor
  positivity

theorem Interaction.double (ha : Interaction A 1 1) (hb : Interaction B k b) :
    ‖comm A (comm B A)‖ ≤ 4*((k:ℝ)+1)*b*N := by
  have := hb.positive
  have ht := ha.step _ (k+1) zero_le_one (id_test N (1+(k+1)))
  have hs := hb.step _ 1 (by positivity) ht
  refine (ha.total _ (by positivity) hs).trans_eq ?_
  push_cast
  ring

theorem Interaction.mixed (ha : Interaction A 1 1) (hb : Interaction B k b)
    (hc : Interaction C k c) (hd : Interaction D k d) :
    ‖comm A (comm B (comm C (comm D A)))‖ ≤ localityFactor k*b*c*d*N := by
  have hb₀ := hb.positive
  have hc₀ := hc.positive
  have hd₀ := hd.positive
  have ha' := ha.step _ (k+(k+(k+1))) zero_le_one (id_test N (1+(k+(k+(k+1)))))
  have hb' := hb.step _ (k+(k+1)) (by positivity) ha'
  have hc' := hc.step _ (k+1) (by positivity) hb'
  have hd' := hd.step _ 1 (by positivity) hc'
  refine (ha.total _ (by positivity) hd').trans_eq ?_
  unfold localityFactor
  push_cast
  ring

theorem ad_sum (B C D : Op N) : ad (B+C) D = ad B D + ad C D := by
  change (B+C)*D-D*(B+C) = B*D-D*B+(C*D-D*C)
  rw [mul_add,add_mul]
  abel

theorem third_difference (H B A : Op N) :
    third (H+B) A - third B A =
      comm A (comm H (comm (H+B) (comm (H+B) A))) +
      comm A (comm B (comm H (comm (H+B) A))) +
      comm A (comm B (comm B (comm H A))) := by
  change ad A (ad (H+B) (ad (H+B) (ad (H+B) A))) - ad A (ad B (ad B (ad B A))) =
    ad A (ad H (ad (H+B) (ad (H+B) A))) + ad A (ad B (ad H (ad (H+B) A))) +
      ad A (ad B (ad B (ad H A)))
  simp only [ad_sum,map_add]
  abel

/-- Each of the three terms in the difference contains at least one H.
The estimates for B and H+B can have a common upper bound. -/
theorem Interaction.third_difference (ha : Interaction A 1 1) (hh : Interaction H k J)
    (hb : Interaction B k b) (hg : Interaction (H+B) k b) :
    ‖third (H+B) A - third B A‖ ≤ 3*localityFactor k*J*N*b^2 := by
  rw [Ward.third_difference]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [ha.mixed hh hg hg,ha.mixed hb hh hg,ha.mixed hb hb hh]

end Squeezing.Ward
