import Kpz.ThermalRegister.CurrentFourier

/-!
# Summability of the block estimates

The marked width has an exponential moment. A sufficiently small
fixed value of the ratio of width parameter to rapidity therefore
works for every power of the block length, including a factor from
the displacement of the marked bond.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder


theorem exponential_moments (B : Law) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ≤ a, ∀ k : ℕ,
      Summable (fun m => B.mark m * (Mark.width m:ℝ)^k * Real.exp (Mark.width m * x)) := by
  obtain ⟨D,r,hD,hr,hr',hg⟩ := B.raw_geometric
  have hp : 0 < Real.log r⁻¹ := Real.log_pos (one_lt_inv₀ hr |>.mpr hr')
  refine ⟨Real.log r⁻¹/2, by positivity, fun x hx k => ?_⟩
  have hl : r * Real.exp x < 1 := by
    have hx' : Real.exp x < r⁻¹ := (Real.exp_lt_exp.mpr (show x < Real.log r⁻¹ by
      linarith)).trans_eq (Real.exp_log (by positivity))
    exact (mul_lt_mul_of_pos_left hx' hr).trans_eq (mul_inv_cancel₀ hr.ne')
  have hs : Summable (fun m => B.c * D *
      ((r*Real.exp x)^(Mark.width m) * (Mark.width m:ℝ)^k)) := by
    have h := (width_moment (by positivity) hl k).mul_left (B.c * D)
    exact Summable.sum _ h h
  refine hs.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (B.mark_pos m).le
    (by positivity)) (Real.exp_pos _).le) fun m => ?_
  dsimp only [Law.mark]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg m) B.cpos.le)
      (by positivity : 0 ≤ (Mark.width m:ℝ)^k)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,Real.exp_nat_mul]
  ring

def budget (d n : ℕ) (C K t : ℝ) :=
  (1+n:ℝ) * envelope d n C K t + (n:ℝ)^2 * (Fintype.card (Index d):ℝ) * firstSize C K

lemma first_nonneg (hk : 0 ≤ K) (C : ℝ) : 0 ≤ firstSize C K := by
  unfold firstSize firstError
  positivity

lemma budget_nonneg (d n : ℕ) (hc : 0 ≤ C) (hk : 0 ≤ K) (t : ℝ) : 0 ≤ budget d n C K t := by
  have := envelope_nonneg d n hc hk t
  have := first_nonneg hk C
  unfold budget
  positivity

theorem budget_summable (B : Law) (d r : ℕ) (hc : 0 ≤ C) (K : ℝ) :
    ∃ T : ℝ, 0 < T ∧ Summable (fun m => B.mark m * budget d (r*Mark.width m) C K T) := by
  obtain ⟨a,ha,hm⟩ := exponential_moments B
  have hb := base_nonneg d hc
  let T := a / ((r:ℝ) * base d C + 1)
  have ht : 0 < T := by unfold T; positivity
  have he : (r:ℝ) * base d C * T ≤ a := calc
    _ ≤ ((r:ℝ) * base d C + 1) * T := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) ht.le
    _ = a := mul_div_cancel₀ a (by positivity : (r:ℝ) * base d C + 1 ≠ 0)
  let D := (Fintype.card (Index d):ℝ)^2 * secondSize C K
  specialize hm ((r:ℝ) * base d C * T) he
  refine ⟨T,ht,((((hm 2).mul_right ((r:ℝ)^2 * D)).add ((hm 3).mul_right ((r:ℝ)^3 * D * (1+base d C)))).add
    ((hm 4).mul_right ((r:ℝ)^4 * D * base d C))).add
      ((B.mark_moment 2).mul_right ((r:ℝ)^2 * (Fintype.card (Index d):ℝ) * firstSize C K)) |>.congr ?_⟩
  intro m
  dsimp only [D,budget,envelope,factor]
  rw [Nat.cast_mul,show (Mark.width m:ℝ) * (r * base d C * T) = (r:ℝ) * Mark.width m * base d C * T by ring]
  ring

lemma envelope_mono {T : ℝ} (d n : ℕ) (hc : 0 ≤ C) (hk : 0 ≤ K) (ht : t ≤ T) :
    envelope d n C K t ≤ envelope d n C K T := by
  have := base_nonneg d hc
  have := size_nonneg hc hk
  unfold envelope factor
  gcongr

lemma budget_le {T : ℝ} (d n : ℕ) (hc : 0 ≤ C) (hk : 0 ≤ K) (ht : t ≤ T) :
    envelope d n C K t ≤ budget d n C K T := by
  have := envelope_nonneg d n hc hk T
  have := first_nonneg hk C
  refine (envelope_mono d n hc hk ht).trans ?_
  rw [budget,add_mul,one_mul]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma phase_le {T : ℝ} (d n : ℕ) (hc : 0 ≤ C) (hk : 0 ≤ K) (ht : t ≤ T) :
    (n:ℝ)*envelope d n C K t + (n:ℝ)^2 * (Fintype.card (Index d):ℝ) * firstSize C K ≤
      budget d n C K T := by
  have := envelope_nonneg d n hc hk T
  rw [budget]
  exact add_le_add (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (envelope_mono d n hc hk ht) (envelope_nonneg d n hc hk _) (by positivity)) le_rfl

end Kpz.ThermalRegister.Response

