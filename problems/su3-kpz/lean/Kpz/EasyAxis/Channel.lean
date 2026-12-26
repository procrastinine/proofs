import Kpz.EasyAxis.Lax

/-!
# The one-site channel of the XXZ rows

On diagonal operators `f(S^z)` the channel of the gate `R_θ` is a nearest-neighbour average,

`(Nf)_k = f_k + (u_k (f_{k+1} - f_k) + u'_k (f_{k-1} - f_k))/(2W)`,

with `u_k = sinh(η(k+1)) sinh(η(s-k))` and `u'_k = u_{k-1}`. The overlaps of the row with the charge
and with the current are

`⟨q, b(f)⟩ = Σ_{k<s} u_k (f_{k+1} - f_k)/(2W(s+1))`, `⟨j, b(f)⟩ = -2 sinh η (sin 2θ/W) ⟨q, b(f)⟩`.
-/

noncomputable section

open Matrix Finset Kpz.Lax
open scoped Kronecker ComplexConjugate

namespace Kpz.EasyAxis

open Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Setting

/-- The channel on sequences. -/
def step (η : ℝ) (s : ℕ) (W : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  f k + (up η s k * (f (k + 1) - f k) + down η s k * (f (k - 1) - f k)) / (2 * W)

/-- The overlap `Σ_{k<s} u_k (f_{k+1} - f_k)/(2W(s+1))` with the charge. -/
def overlap (η : ℝ) (s : ℕ) (W : ℝ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range s, up η s k * (f (k + 1) - f k)) / (2 * W * (s + 1))

variable {η : ℝ} (s : ℕ)

/-- `R_θ` commutes with `S^z ⊗ 1 + 1 ⊗ σ^z/2` (xxz:lem:lax (iii)). -/
theorem gate_comm (hη : 0 < η) (θ : ℝ) :
    Commute (gate s hη θ).R
      (auxHom (Fin (s + 1)) (Fin 2) (dia s fun k => (pos s k : ℂ))
        + siteHom (Fin (s + 1)) (Fin 2) charge) :=
  (laxOp_comm s (point η θ)).smul_left _

lemma eq_blk_of_ent {α : Type} {Z : Matrix (α × Fin 2) (α × Fin 2) ℂ} {A D : Matrix α α ℂ}
    (h₀ : ent Z 0 0 = A) (h₁ : ent Z 1 1 = D) : Z = blk A (ent Z 0 1) (ent Z 1 0) D := by
  rw [← h₀, ← h₁]
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;> rfl

/-- The diagonal blocks of `R^*(f(S^z) ⊗ 1)R`. -/
theorem conj_dia (hη : 0 < η) (θ : ℝ) (f : ℕ → ℝ) : ∃ X Y,
    (gateR η s θ)ᴴ * auxHom (Fin (s + 1)) (Fin 2) (dia s fun k => (f k : ℂ)) * gateR η s θ
      = blk (dia s fun k => ((f k + up η s k * (f (k + 1) - f k) / weight η s θ : ℝ) : ℂ)) X Y
        (dia s fun k => ((f k + down η s k * (f (k - 1) - f k) / weight η s θ : ℝ) : ℂ)) := by
  have hW := weight_pos s hη θ
  obtain ⟨u, hu⟩ : ∃ u, u = (((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hn := norm_const s hη θ
  rw [← hu] at hn
  have hWc : ((weight η s θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hn' : u * u = ((weight η s θ : ℝ) : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left hn
  have hw := weight_eq (η := η) s θ
  refine ⟨_, _, eq_blk_of_ent ?_ ?_⟩
  all_goals rw [gateR_conjTranspose]
  all_goals
    unfold gateR laxOp
    rw [blk_aux, ← hu, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, blk_mul, blk_mul,
      blk_smul, blk_smul]
    simp only [Matrix.mul_zero, add_zero, zero_add, ent_blk₀₀, ent_blk₁₁]
  · rw [dia_mul, dia_mul, lower_dia_raise (fun k hk => amp_sq s hη.le hk) (up_top η s), dia_add,
      dia_smul, dia_smul]
    refine dia_congr fun k _ => ?_
    have h1 : shEntry η s 1 (η - point η θ) k * shEntry η s 1 (point η θ) k
        = ((weight η s θ : ℝ) : ℂ) - (up η s k : ℂ) := by
      unfold shEntry
      rw [sinh_mul_sinh, up_eq, ← hw,
        show ((η : ℂ) - point η θ + ((1 : ℝ) : ℂ) * η * (k - s / 2)
          + (point η θ + ((1 : ℝ) : ℂ) * η * (k - s / 2))) / 2
          = η * (k - s / 2 + 1 / 2) by push_cast; ring,
        show ((η : ℂ) - point η θ + ((1 : ℝ) : ℂ) * η * (k - s / 2)
          - (point η θ + ((1 : ℝ) : ℂ) * η * (k - s / 2))) / 2
          = -(point η θ - η / 2) by ring, Complex.sinh_neg]
      push_cast; ring
    push_cast
    field_simp
    linear_combination (weight η s θ : ℂ) * u * u * f k * h1
      + (((weight η s θ : ℝ) : ℂ) * f k - up η s k * f k + up η s k * f (k + 1)) * hn
  · rw [dia_mul, dia_mul, raise_dia_lower (down_zero η s)
      (fun k hk => by rw [down_succ, amp_sq s hη.le hk.le]), dia_add, dia_smul, dia_smul]
    refine dia_congr fun k _ => ?_
    have h1 : shEntry η s (-1) (η - point η θ) k * shEntry η s (-1) (point η θ) k
        = ((weight η s θ : ℝ) : ℂ) - (down η s k : ℂ) := by
      unfold shEntry
      rw [sinh_mul_sinh, down_eq, ← hw,
        show ((η : ℂ) - point η θ + ((-1 : ℝ) : ℂ) * η * (k - s / 2)
          + (point η θ + ((-1 : ℝ) : ℂ) * η * (k - s / 2))) / 2
          = -(η * (k - s / 2 - 1 / 2)) by push_cast; ring,
        show ((η : ℂ) - point η θ + ((-1 : ℝ) : ℂ) * η * (k - s / 2)
          - (point η θ + ((-1 : ℝ) : ℂ) * η * (k - s / 2))) / 2
          = -(point η θ - η / 2) by ring, Complex.sinh_neg, Complex.sinh_neg]
      push_cast; ring
    push_cast
    field_simp
    linear_combination (weight η s θ : ℂ) * u * u * f k * h1
      + (((weight η s θ : ℝ) : ℂ) * f k - down η s k * f k + down η s k * f (k - 1)) * hn

/-- **The one-site channel** (xxz:lem:channel). -/
theorem channel_dia (hη : 0 < η) (θ : ℝ) (f : ℕ → ℝ) :
    (gate s hη θ).channel (dia s fun k => (f k : ℂ))
      = dia s fun k => (step η s (weight η s θ) f k : ℂ) := by
  have hW : ((weight η s θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos s hη θ).ne'
  obtain ⟨X, Y, h⟩ := conj_dia s hη θ f
  unfold Gate.channel Gate.Phi
  simp only [map_one, Matrix.one_mul, Matrix.mul_one]
  change ptrS ((gateR η s θ)ᴴ * _ * gateR η s θ) = _
  rw [h, ptrS_blk, dia_add, dia_smul]
  refine dia_congr fun k _ => ?_
  unfold step
  push_cast
  field_simp
  ring

/-- `τ_site(R_θ (f(S^z) ⊗ 1) R_θ^*)` is given by the same channel (xxz:lem:channel). -/
theorem channel_adjoint (hη : 0 < η) (θ : ℝ) (f : ℕ → ℝ) :
    ptrS (gateR η s θ * auxHom (Fin (s + 1)) (Fin 2) (dia s fun k => (f k : ℂ)) * (gateR η s θ)ᴴ)
      = dia s fun k => (step η s (weight η s θ) f k : ℂ) := by
  have h := channel_dia s hη (-θ) f
  unfold Gate.channel Gate.Phi at h
  simp only [map_one, Matrix.one_mul, Matrix.mul_one] at h
  change ptrS ((gateR η s (-θ))ᴴ * _ * gateR η s (-θ)) = _ at h
  rw [gateR_adjoint, neg_neg, show weight η s (-θ) = weight η s θ by
    unfold weight; rw [Real.sin_neg, neg_sq]] at h
  rw [gateR_adjoint]; exact h

/-- `τ_site(R_θ (1 ⊗ q) R_θ^*) = ((1 - N) f₁)(S^z)` with `f₁(m) = m` (xxz:lem:channel). -/
theorem charge_site_trace (hη : 0 < η) (θ : ℝ) :
    ptrS (gateR η s θ * siteHom (Fin (s + 1)) (Fin 2) charge * (gateR η s θ)ᴴ)
      = dia s fun k => ((pos s k - step η s (weight η s θ) (pos s) k : ℝ) : ℂ) := by
  have h1 : gateR η s θ * total s * (gateR η s θ)ᴴ = total s := by
    have h2 : Commute (gateR η s θ) (total s) := gate_comm s hη θ
    have h3 : gateR η s θ * (gateR η s θ)ᴴ = 1 := (gate s hη θ).unit_right
    rw [h2.eq, Matrix.mul_assoc, h3, Matrix.mul_one]
  unfold total at h1
  rw [Matrix.mul_add, Matrix.add_mul] at h1
  have h4 := congrArg ptrS (eq_sub_of_add_eq' h1)
  have h5 : ∀ X Y : Matrix (Fin (s + 1) × Fin 2) (Fin (s + 1) × Fin 2) ℂ,
      ptrS (X - Y) = ptrS X - ptrS Y := fun X Y => by
    ext i j; simp [ptrS, Finset.sum_sub_distrib, mul_sub]
  rw [h5, channel_adjoint s hη] at h4
  rw [h4, ← total, total_eq, ptrS_blk, dia_add, dia_smul, dia_sub]
  refine dia_congr fun k _ => ?_
  push_cast; ring

/-- The channel fixes the constants; its matrix is stochastic (xxz:lem:channel). -/
lemma step_const (W c : ℝ) (k : ℕ) : step η s W (fun _ => c) k = c := by unfold step; ring

/-- The channel is a combination with nonnegative weights, and the weight of `f_k` is positive
unless `sin θ = 0`. -/
lemma step_weights (hη : 0 < η) (θ : ℝ) (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ s) :
    step η s (weight η s θ) f k
      = up η s k / (2 * weight η s θ) * f (k + 1) + down η s k / (2 * weight η s θ) * f (k - 1)
        + (Real.sinh (η * (k - s / 2 + 1 / 2)) ^ 2 + Real.sinh (η * (k - s / 2 - 1 / 2)) ^ 2
          + 2 * Real.sin θ ^ 2) / (2 * weight η s θ) * f k ∧
    0 ≤ up η s k / (2 * weight η s θ) ∧ 0 ≤ down η s k / (2 * weight η s θ) ∧
    0 < (Real.sinh (η * (k - s / 2 + 1 / 2)) ^ 2 + Real.sinh (η * (k - s / 2 - 1 / 2)) ^ 2
      + 2 * Real.sin θ ^ 2) / (2 * weight η s θ) := by
  have hW := weight_pos s hη θ
  refine ⟨?_, div_nonneg (up_nonneg s hη.le hk) (by positivity), div_nonneg ?_ (by positivity),
    div_pos ?_ (by positivity)⟩
  · have h1 := up_eq η s k
    have h2 := down_eq η s k
    have h3 : Real.sinh (η * (k - s / 2 + 1 / 2)) ^ 2 + Real.sinh (η * (k - s / 2 - 1 / 2)) ^ 2
        + 2 * Real.sin θ ^ 2 = 2 * weight η s θ - up η s k - down η s k := by
      rw [h1, h2]; unfold weight; ring
    rw [h3]; unfold step
    field_simp
    ring
  · rcases k with _ | k
    · rw [down_zero]
    · rw [down_succ]; exact up_nonneg s hη.le (by omega)
  · -- the two arguments are not both zero
    have h1 : 0 < Real.sinh (η * (k - s / 2 + 1 / 2)) ^ 2
        + Real.sinh (η * (k - s / 2 - 1 / 2)) ^ 2 := by
      by_contra h
      have h2 := sq_nonneg (Real.sinh (η * (k - s / 2 + 1 / 2)))
      have h3 := sq_nonneg (Real.sinh (η * (k - s / 2 - 1 / 2)))
      have h4 : Real.sinh (η * (k - s / 2 + 1 / 2)) ^ 2 = 0 := by linarith
      have h5 : Real.sinh (η * (k - s / 2 - 1 / 2)) ^ 2 = 0 := by linarith
      have h6 := Real.sinh_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
      have h7 := Real.sinh_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
      nlinarith
    positivity

/-- `∂_θ N_θ = (sin 2θ/W)(1 - N_θ)` (xxz:lem:channel). -/
theorem hasDerivAt_step (hη : 0 < η) (θ : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    HasDerivAt (fun θ => step η s (weight η s θ) f k)
      (Real.sin (2 * θ) / weight η s θ * (f k - step η s (weight η s θ) f k)) θ := by
  have hW := weight_pos s hη θ
  have h1 : HasDerivAt (fun θ => weight η s θ) (Real.sin (2 * θ)) θ := by
    have h := ((Real.hasDerivAt_sin θ).pow 2).const_add (width η s ^ 2)
    refine h.congr_deriv ?_
    rw [Real.sin_two_mul]; push_cast; ring
  have h2 := ((h1.const_mul 2).inv (by positivity)).const_mul
    (up η s k * (f (k + 1) - f k) + down η s k * (f (k - 1) - f k))
  have h3 := h2.const_add (f k)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · unfold step; field_simp; ring
  · simp only [step, div_eq_mul_inv]; rfl

lemma channel_iterate_dia (hη : 0 < η) (θ : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (gate s hη θ).channel^[n] (dia s fun k => (f k : ℂ))
      = dia s fun k => ((step η s (weight η s θ))^[n] f k : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, channel_dia, Function.iterate_succ_apply']

/-- Summation by parts on the auxiliary chain. -/
lemma sum_by_parts (g f : ℕ → ℝ) :
    ∑ k ∈ range (s + 1), g k * (up η s k * (f (k + 1) - f k) + down η s k * (f (k - 1) - f k))
      = -∑ k ∈ range s, up η s k * ((g (k + 1) - g k) * (f (k + 1) - f k)) := by
  have h1 : ∑ k ∈ range (s + 1), g k * (up η s k * (f (k + 1) - f k))
      = ∑ k ∈ range s, g k * (up η s k * (f (k + 1) - f k)) := by
    rw [sum_range_succ, up_top]; ring
  have h2 : ∑ k ∈ range (s + 1), g k * (down η s k * (f (k - 1) - f k))
      = ∑ k ∈ range s, g (k + 1) * (up η s k * (f k - f (k + 1))) := by
    rw [sum_range_succ', down_zero]
    simp only [down_succ, Nat.add_sub_cancel]
    ring
  simp only [mul_add, sum_add_distrib]
  rw [h1, h2, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by ring

lemma sum_up_sub_down (f : ℕ → ℝ) :
    ∑ k ∈ range (s + 1), (up η s k * (f (k + 1) - f k) - down η s k * (f (k - 1) - f k))
      = 2 * ∑ k ∈ range s, up η s k * (f (k + 1) - f k) := by
  have h1 : ∑ k ∈ range (s + 1), up η s k * (f (k + 1) - f k)
      = ∑ k ∈ range s, up η s k * (f (k + 1) - f k) := by
    rw [sum_range_succ, up_top]; ring
  have h2 : ∑ k ∈ range (s + 1), down η s k * (f (k - 1) - f k)
      = ∑ k ∈ range s, up η s k * (f k - f (k + 1)) := by
    rw [sum_range_succ', down_zero]
    simp only [down_succ, Nat.add_sub_cancel]
    ring
  rw [sum_sub_distrib, h1, h2, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma tauA_dia (g : ℕ → ℂ) :
    Gate.tauA (dia s g) = ((s : ℂ) + 1)⁻¹ * ∑ k ∈ range (s + 1), g k := by
  unfold Gate.tauA; rw [trace_dia, Fintype.card_fin]; push_cast; rfl

/-- The overlap of the row with the charge (xxz:lem:charge-row (ii)). -/
theorem charge_overlap (hη : 0 < η) (θ : ℝ) (f : ℕ → ℝ) :
    (((2 : ℕ) : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) charge)ᴴ
        * (gate s hη θ).Tb (dia s fun k => (f k : ℂ)) 1)
      = ((overlap η s (weight η s θ) f : ℝ) : ℂ) := by
  have hW : ((weight η s θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos s hη θ).ne'
  have hs : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  obtain ⟨X, Y, h⟩ := conj_dia s hη θ f
  have hq : chargeᴴ = charge := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [charge]
  rw [Gate.tauA_Phi_eq, hq]
  unfold Gate.Phi
  rw [map_one, Matrix.mul_one]
  change Gate.tauA (ptrS (_ * ((gateR η s θ)ᴴ * _ * gateR η s θ))) = _
  rw [h, charge, blk_site, blk_mul]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.one_mul]
  rw [ptrS_blk, dia_smul, dia_smul, dia_add, dia_smul, tauA_dia]
  have h1 := sum_up_sub_down (η := η) s f
  have h2 : ∀ k, (2 : ℂ)⁻¹ * (1 / 2 * ((f k + up η s k * (f (k + 1) - f k) / weight η s θ : ℝ) : ℂ)
      + -(1 / 2) * ((f k + down η s k * (f (k - 1) - f k) / weight η s θ : ℝ) : ℂ))
      = (((up η s k * (f (k + 1) - f k) - down η s k * (f (k - 1) - f k))
        / (4 * weight η s θ) : ℝ) : ℂ) := fun k => by push_cast; field_simp; ring
  simp only [h2]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, h1]
  unfold overlap
  push_cast
  field_simp
  ring

/-- The overlap of the row with the current (xxz:lem:charge-row (iii)). -/
theorem current_overlap (hη : 0 < η) (θ : ℝ) (f : ℕ → ℝ) :
    (((2 : ℕ) : ℂ) ^ 2)⁻¹ * trace (((bond η).jcur2 charge)ᴴ
        * (gate s hη θ).Tb (dia s fun k => (f k : ℂ)) 1)
      = ((-(2 * Real.sinh η * Real.sin (2 * θ) / weight η s θ) : ℝ) : ℂ)
        * ((overlap η s (weight η s θ) f : ℝ) : ℂ) := by
  have hW : ((weight η s θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos s hη θ).ne'
  have hq : chargeᴴ = charge := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [charge]
  rw [Gate.current_pairing _ _ (drift s hη θ) hq, ← charge_overlap s hη θ f, Gate.tauA_Phi_eq, hq]
  unfold Gate.Phi
  rw [map_one, Matrix.mul_one]
  change _ * Gate.tauA (ptrS (_ * ((gateD η s θ)ᴴ * _ * gateR η s θ + (gateR η s θ)ᴴ * _ * gateD η s θ)))
    = _ * Gate.tauA (ptrS (_ * ((gateR η s θ)ᴴ * _ * gateR η s θ)))
  obtain ⟨M, hM⟩ : ∃ M, M = auxHom (Fin (s + 1)) (Fin 2) (dia s fun k => (f k : ℂ)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ((-(Real.sin (2 * θ) / (2 * weight η s θ)) : ℝ) : ℂ) := ⟨_, rfl⟩
  have e1 : (gateD η s θ)ᴴ * M * gateR η s θ + (gateR η s θ)ᴴ * M * gateD η s θ
      = (u * u * Complex.I) • (laxOp η s (η - point η θ) * M * laxDeriv η s (point η θ)
          - laxDeriv η s (η - point η θ) * M * laxOp η s (point η θ))
        + (2 * c) • ((gateR η s θ)ᴴ * M * gateR η s θ) := by
    rw [gateD_conjTranspose, gateD, ← hc, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [gateR_conjTranspose, gateR, ← hu]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  have e2 : ∃ X Y, laxOp η s (η - point η θ) * M * laxDeriv η s (point η θ)
          - laxDeriv η s (η - point η θ) * M * laxOp η s (point η θ)
      = blk (dia s fun k => Complex.sinh (η - 2 * point η θ) * f k) X Y
        (dia s fun k => Complex.sinh (η - 2 * point η θ) * f k) := by
    refine ⟨_, _, eq_blk_of_ent ?_ ?_⟩
    all_goals
      rw [hM]
      unfold laxOp laxDeriv
      rw [blk_aux]
      simp only [blk_mul, sub_eq_add_neg, blk_neg, blk_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ent_blk₀₀, ent_blk₁₁]
      rw [← sub_eq_add_neg]
      simp only [dia_mul, dia_sub]
      refine dia_congr fun k _ => ?_
    · have h : Complex.sinh (η - 2 * point η θ)
          = shEntry η s 1 (η - point η θ) k * chEntry η s 1 (point η θ) k
            - chEntry η s 1 (η - point η θ) k * shEntry η s 1 (point η θ) k := by
        unfold shEntry chEntry
        rw [← Complex.sinh_sub]; congr 1; ring
      simp only [sub_eq_add_neg] at h ⊢
      rw [h]; ring
    · have h : Complex.sinh (η - 2 * point η θ)
          = shEntry η s (-1) (η - point η θ) k * chEntry η s (-1) (point η θ) k
            - chEntry η s (-1) (η - point η θ) k * shEntry η s (-1) (point η θ) k := by
        unfold shEntry chEntry
        rw [← Complex.sinh_sub]; congr 1; ring
      simp only [sub_eq_add_neg] at h ⊢
      rw [h]; ring
  obtain ⟨X, Y, e2⟩ := e2
  have e3 : Gate.tauA (ptrS (siteHom (Fin (s + 1)) (Fin 2) charge
      * (laxOp η s (η - point η θ) * M * laxDeriv η s (point η θ)
          - laxDeriv η s (η - point η θ) * M * laxOp η s (point η θ)))) = 0 := by
    rw [e2, charge, blk_site, blk_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.one_mul]
    rw [ptrS_blk, dia_smul, dia_smul, dia_add, dia_smul, tauA_dia]
    rw [Finset.sum_eq_zero fun k _ => by ring, mul_zero]
  have e4 : ∀ (a b : ℂ) (Z Z' : Matrix (Fin (s + 1) × Fin 2) (Fin (s + 1) × Fin 2) ℂ),
      Gate.tauA (ptrS (siteHom (Fin (s + 1)) (Fin 2) charge * (a • Z + b • Z')))
        = a * Gate.tauA (ptrS (siteHom (Fin (s + 1)) (Fin 2) charge * Z))
          + b * Gate.tauA (ptrS (siteHom (Fin (s + 1)) (Fin 2) charge * Z')) := fun a b Z Z' => by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    unfold Gate.tauA
    simp only [trace_ptrS, trace_add, trace_smul, smul_eq_mul]
    ring
  rw [← hM, e1, e4, e3, hc]
  push_cast
  field_simp
  ring

end Kpz.EasyAxis
