import Kpz.ThermalTransport.Squares

/-!
# From scattering in short blocks to a free-interval norm

We exclude compositions containing a long block by their length
moment. On every other composition the prescribed block estimate
applies. Only the first logarithmically many sweeps use that estimate.
The exact train bound controls all remaining sweeps together.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n N x s p l J : ℕ} [NeZero d] {η : Bond d} {β z K a b δ C θ : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d} {q : One d}

theorem free_short_estimate (S : Scale (Z η β)) (hz : 1 < z)
    (hK : ∑ js ∈ pieces n, (law η β S).conditioned n js * lengthCost z js ≤ K)
    (hδ : 0 ≤ δ) (ht : K ≤ z^l * δ^2) (ha : 0 ≤ a) (X : Obs d n)
    (hs : ∀ js : List ℕ, span js 0 = n → (∀ j ∈ js, j+1 ≤ l) →
      sqrt (moment X ((chain η β js).atLength n)) ≤ a) :
    freeNorm η β X ≤ a + δ * ‖X‖ := by
  let L := law η β S
  let D := ‖X‖^2 / z^l
  have h₁ := zero_lt_one.trans hz
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he (js : List ℕ) (hj : js ∈ pieces n) :
      moment X ((chain η β js).atLength n) ≤ a^2 + lengthCost z js * D := by
    by_cases h : ∀ j ∈ js, j+1 ≤ l
    · exact ((sqrt_le_iff.mp (hs js ((mem_pieces _ _).mp hj) h)).2).trans
        (le_add_of_nonneg_right (mul_nonneg (lengthCost_nonneg h₁.le _) hD))
    push Not at h
    obtain ⟨j,hj',h⟩ := h
    obtain ⟨hp,hn⟩ := segment_state (chain η β js) (chain_length_of_mem _ _ hj)
    refine (moment_le _ hp hn).trans (le_add_of_nonneg_of_le (sq_nonneg _) ?_)
    exact le_trans (le_of_eq (mul_div_cancel₀ (‖X‖^2) (pow_pos h₁ l).ne').symm)
      (mul_le_mul_of_nonneg_right (lengthCost_large hz.le hj' h.le) hD)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← moment_free,free_pieces η β S,map_sum]
  calc
    _ ≤ ∑ js ∈ pieces n, L.conditioned n js * (a^2 + lengthCost z js * D) := by
      refine Finset.sum_le_sum fun js hj => ?_
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (he js hj) (L.conditioned_pos n js).le
    _ = a^2 + (∑ js ∈ pieces n, L.conditioned n js * lengthCost z js)*D := by
      simp only [mul_add,← mul_assoc,sum_add_distrib,← Finset.sum_mul,L.conditioned_mass,one_mul]
    _ ≤ a^2 + (z^l*δ^2)*D := by gcongr; exact hK.trans ht
    _ = a^2 + (δ*‖X‖)^2 := by unfold D; field_simp
    _ ≤ _ := by nlinarith [mul_nonneg ha (mul_nonneg hδ (norm_nonneg X))]

/-- Only the short initial part, of length N, enters the size condition
involving the square root of the number of sites. -/
theorem interior_power (S : Scale (Z η β)) (T : Train η R)
    (h : InsideBound η β q R s C θ p) {r : ℕ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hN : 1 ≤ N) (hJ : 3 ≤ J)
    (hs : C * ((1+J+l+N:ℕ):ℝ)^p * sqrt (r+1) ≤ s) (hx : x+2 ≤ r+1)
    (hz : 1 < z)
    (hK : ∑ js ∈ pieces (r+1), (law η β S).conditioned (r+1) js * lengthCost z js ≤ K)
    (hδ : 0 ≤ δ) (ht : K ≤ z^l * δ^2) (hNn : N ≤ n) (hb : (n:ℝ)*T.B ≤ b) :
    freeNorm η β ((R.pow n).TcU (padL d 0 (r+1) x 2 (η.jcur2 q))) ≤
      exp (trainRate η (β/2) * b) *
        (C * (θ^N + ((r:ℝ)+1)^2 / 2^J) + δ * ‖η.jcur2 q‖) := by
  let X := padL d 0 (r+1) x 2 (η.jcur2 q)
  have h₁ := h N J l (r+1) x hN hJ (by simpa using hs)
  have h₂ := free_short_estimate S hz hK hδ ht
    (show 0 ≤ C * (θ^N + ((r:ℝ)+1)^2 / 2^J) by positivity) ((R.TcU^[N]) X)
    (fun js hj hl => by
      rw [moment_eq]; unfold X
      simpa only [Nat.cast_add,Nat.cast_one] using h₁ js hj hl hx)
  have h₃ : ‖(R.TcU^[N]) X‖ ≤ ‖η.jcur2 q‖ := by
    rw [← Gate.TcU_pow]
    exact (sweep_op _ _).trans (Experiment.norm_padL_le hx _ _)
  have hb' : ((n-N:ℕ):ℝ)*T.B ≤ b :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n N)
      (T.local_term 0 false).nonneg).trans hb
  rw [Gate.TcU_pow,← Nat.sub_add_cancel hNn, Function.iterate_add_apply]
  exact (T.stack_le β _ hb').trans (mul_le_mul_of_nonneg_left
    (h₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left h₃ hδ) _)) (exp_pos _).le)

end Kpz.ThermalTransport
