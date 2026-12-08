import Kpz.Rows.Finite.Lift
import Kpz.Rows.Finite.Chain
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# prop:absorption

* `secChain` — the sector chain `p_kl` as an absorbing `Chain t` (tridiagonal: `secChain_tri`)
  (lem:sector-chain (i)–(ii): `pkl_row`, `pkl_tri`, `pkl01`).
* `wt d j = (2j+d-1)/(j^2(j+d-1)^2)`, proportional to `h_j ((j-1)!/(j+d-1)!)^2`; `wt_db`: the chain
  is reversible on the positive levels (lem:sector-chain(ii)).
* `hitm_le` — the expected hitting time of `0` from `t` is at most
  `12 d^2 (d+1)(d-1)^2 L_t`, `L_t = (t+1)^2 log(2+t)` (from lem:sector-chain(iii)).
* `absorb_conjL` — **prop:absorption**: conjugating `Z` by the zero-rapidity gates of sites
  `l1 ++ l2` where `Z` is trivial on the sites of `l2` (the `b = |l2|` fresh sites, processed
  last), the auxiliary-traceless part `W - V.ptr W` of the result `W` has
  `‖W - V.ptr W‖^2 ≤ 2 exp(-(log 2) b/(C_d L_t)) ‖Z‖^2`, `C_d = 24 d^2(d+1)(d-1)^2 + 1`.
* `absorb_Tc` — the form used by cor:localize-step: for `Y ∈ Alg_I` trivial on the sites `j < b`
  of `Cfg d r`, `‖Y‖^2 - ‖𝒯_I Y‖^2 ≤ 2 exp(-(log 2) b/(C_d L_t)) ‖Y‖^2`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Matrix Kpz.Lax

namespace Kpz.Rows.Finite

open Kpz.CurrentBound

variable {d t : ℕ}

/-- The sector chain of lem:sector-chain as a `Chain`. -/
def secChain (hd : 2 ≤ d) : Chain t where
  p := pkl d t
  nonneg := pkl_nonneg
  row := fun _ hj => pkl_row hd hj
  absorb := fun l hl => by
    rcases Nat.lt_or_ge l 2 with h | h
    · rw [show l = 1 by omega]; exact pkl01 hd
    · exact pkl_tri hd (Or.inr (by omega))

lemma secChain_p (hd : 2 ≤ d) : (secChain (t := t) hd).p = pkl d t := rfl

lemma secChain_tri (hd : 2 ≤ d) {j l : ℕ} (h : l + 2 ≤ j ∨ j + 2 ≤ l) :
    (secChain (t := t) hd).p j l = 0 := pkl_tri hd h

/-! ### Reversibility weights -/

/-- `w_j = (2j+d-1)/(j^2 (j+d-1)^2)`. -/
def wt (d j : ℕ) : ℝ := (2 * (j : ℝ) + d - 1) / ((j : ℝ) ^ 2 * ((j : ℝ) + d - 1) ^ 2)

lemma wt_pos (hd : 2 ≤ d) {j : ℕ} (hj : 1 ≤ j) : 0 < wt d j := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (0 : ℝ) < 2 * j + d - 1 := by linarith
  have h2 : (0 : ℝ) < (j : ℝ) + d - 1 := by linarith
  have h3 : (0 : ℝ) < j := by linarith
  unfold wt
  positivity

/-- `w_j h_{j+1} j^2 = w_{j+1} h_j (j+d)^2`. -/
lemma wt_hR (hd : 2 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hjt : j + 1 ≤ t) :
    wt d j * hR d t (j + 1) * (j : ℝ) ^ 2 = wt d (j + 1) * hR d t j * ((j : ℝ) + d) ^ 2 := by
  have h1 := hR_closed hd (t := t) (j := j) (by omega)
  have h2 := hR_closed hd (t := t) (j := j + 1) hjt
  have hs := congrArg (fun n : ℕ => (n : ℝ)) (choose_step hd (j := j + 1) (by omega))
  simp only [Nat.cast_mul] at hs
  rw [show j + 1 + d - 3 = j + d - 2 by omega, show j + 1 + d - 2 = j + d - 1 by omega,
    Nat.cast_sub (by omega : 1 ≤ j + d)] at hs
  rw [show j + 1 + d - 2 = j + d - 1 by omega] at h2
  set E := (((j + d - 2).choose (d - 2) : ℕ) : ℝ)
  set E1 := (((j + d - 1).choose (d - 2) : ℕ) : ℝ)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hdm : (d : ℝ) - 1 ≠ 0 := by linarith
  have hj0 : (j : ℝ) + 1 ≠ 0 := by linarith
  have hjd : (j : ℝ) + d - 1 ≠ 0 := by linarith
  have hjd' : (j : ℝ) + d ≠ 0 := by linarith
  have hjz : (j : ℝ) ≠ 0 := by linarith
  push_cast at hs
  have hE1 : E1 = E * ((j : ℝ) + d - 1) / ((j : ℝ) + 1) := by
    rw [eq_div_iff hj0]; linear_combination hs.symm
  have hRj : hR d t j = (2 * (j : ℝ) + d - 1) * E ^ 2 / ((d : ℝ) - 1) := by
    rw [eq_div_iff hdm, mul_comm]; exact h1
  have hRj1 : hR d t (j + 1) = (2 * ((j : ℝ) + 1) + d - 1) * E1 ^ 2 / ((d : ℝ) - 1) := by
    rw [eq_div_iff hdm, mul_comm, h2]; push_cast; ring
  rw [hRj, hRj1, hE1]
  unfold wt
  push_cast
  have hjd2 : (j : ℝ) + 1 + d - 1 = (j : ℝ) + d := by ring
  rw [hjd2]
  field_simp <;> ring

/-- **lem:sector-chain(ii)**: reversibility `w_j p_{j,j+1} = w_{j+1} p_{j+1,j}`. -/
theorem wt_db (hd : 2 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hjt : j < t) :
    wt d j * pkl d t j (j + 1) = wt d (j + 1) * pkl d t (j + 1) j := by
  have hdb := pkl_db hd (t := t) (j := j) (by omega)
  have hw := wt_hR hd (t := t) hj1 (by omega)
  have hRj := hR_pos hd (t := t) (k := j) (by omega)
  have hjd : (0 : ℝ) < (j : ℝ) + d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpos : 0 < hR d t j * ((j : ℝ) + d) ^ 2 := by positivity
  apply mul_right_cancel₀ hpos.ne'
  calc wt d j * pkl d t j (j + 1) * (hR d t j * ((j : ℝ) + d) ^ 2)
      = wt d j * (hR d t j * pkl d t j (j + 1) * ((j : ℝ) + d) ^ 2) := by ring
    _ = wt d j * (hR d t (j + 1) * pkl d t (j + 1) j * (j : ℝ) ^ 2) := by rw [hdb]
    _ = (wt d j * hR d t (j + 1) * (j : ℝ) ^ 2) * pkl d t (j + 1) j := by ring
    _ = (wt d (j + 1) * hR d t j * ((j : ℝ) + d) ^ 2) * pkl d t (j + 1) j := by rw [hw]
    _ = wt d (j + 1) * pkl d t (j + 1) j * (hR d t j * ((j : ℝ) + d) ^ 2) := by ring

/-! ### The hitting time -/

lemma tele (f : ℕ → ℝ) (i : ℕ) :
    ∀ t, i ≤ t + 1 → ∑ l ∈ Icc i t, (f l - f (l + 1)) = f i - f (t + 1)
  | 0, h => by
      rcases Nat.lt_or_ge i 1 with hi | hi
      · rw [show i = 0 by omega]; simp
      · rw [show i = 1 by omega, Finset.Icc_eq_empty (by omega)]; simp
  | t + 1, h => by
      rcases Nat.lt_or_ge i (t + 2) with hi | hi
      · rw [Finset.sum_Icc_succ_top (by omega), tele f i t (by omega)]; ring
      · rw [show i = t + 2 by omega, Finset.Icc_eq_empty (by omega)]; simp

lemma wt_le (hd : 2 ≤ d) {l : ℕ} (hl : 1 ≤ l) :
    wt d l ≤ 2 * ((d : ℝ) + 1) * (1 / (l : ℝ) ^ 2 - 1 / ((l + 1 : ℕ) : ℝ) ^ 2) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have h4 : (0 : ℝ) < (l : ℝ) + d - 1 := by linarith
  have e : 1 / (l : ℝ) ^ 2 - 1 / ((l + 1 : ℕ) : ℝ) ^ 2
      = (2 * (l : ℝ) + 1) / ((l : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2) := by
    push_cast; field_simp <;> ring
  rw [e]
  unfold wt
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 2 * (l : ℝ) + d - 1 ≤ 2 * ((d : ℝ) + 1) * (2 * l + 1) := by nlinarith
  have h2 : ((l : ℝ) + 1) ^ 2 ≤ ((l : ℝ) + d - 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  calc (2 * (l : ℝ) + d - 1) * ((l : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2)
      = (l : ℝ) ^ 2 * ((2 * (l : ℝ) + d - 1) * ((l : ℝ) + 1) ^ 2) := by ring
    _ ≤ (l : ℝ) ^ 2 * (2 * ((d : ℝ) + 1) * (2 * l + 1) * ((l : ℝ) + d - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = 2 * ((d : ℝ) + 1) * (2 * (l : ℝ) + 1) * ((l : ℝ) ^ 2 * ((l : ℝ) + d - 1) ^ 2) := by ring

lemma wt_sum_le (hd : 2 ≤ d) {i : ℕ} (hi : 1 ≤ i) (t : ℕ) :
    ∑ l ∈ Icc i t, wt d l ≤ 2 * ((d : ℝ) + 1) / (i : ℝ) ^ 2 := by
  have hd' : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  by_cases hit : i ≤ t + 1
  · calc ∑ l ∈ Icc i t, wt d l
        ≤ ∑ l ∈ Icc i t, 2 * ((d : ℝ) + 1) * (1 / (l : ℝ) ^ 2 - 1 / ((l + 1 : ℕ) : ℝ) ^ 2) :=
          sum_le_sum fun l hl => wt_le hd (le_trans hi (mem_Icc.mp hl).1)
      _ = 2 * ((d : ℝ) + 1) * (1 / (i : ℝ) ^ 2 - 1 / ((t + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← mul_sum, tele (fun l : ℕ => 1 / (l : ℝ) ^ 2) i t hit]
      _ ≤ 2 * ((d : ℝ) + 1) / (i : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ 1 / ((t + 1 : ℕ) : ℝ) ^ 2 := by positivity
          rw [mul_sub, mul_one_div]
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1)) this]
  · rw [Finset.Icc_eq_empty (by omega), sum_empty]
    positivity

/-- `Δ_i ≤ 24 d^2 (d+1)(d-1)^2 W_0^2 / (i t (t-i+1))`. -/
lemma hitΔ_le (hd : 2 ≤ d) {i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ t) :
    (secChain (t := t) hd).hitΔ (wt d) i
      ≤ 24 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * W0 t ^ 2
        / ((i : ℝ) * t * ((t : ℝ) - i + 1)) := by
  unfold Chain.hitΔ
  rw [secChain_p]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hit' : (i : ℝ) ≤ t := by exact_mod_cast hit
  have hi0 : (0 : ℝ) < i := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have htm : (0 : ℝ) < (t : ℝ) - i + 1 := by linarith
  have hdm : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have h2i : (0 : ℝ) < 2 * (i : ℝ) + d - 1 := by linarith
  have hid : (0 : ℝ) < (i : ℝ) + d - 1 := by linarith
  have hW := W0_pos t
  set pl := (i : ℝ) ^ 2 * t * ((t : ℝ) - i + 1) / (12 * d * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2) with hpl
  have hlow : pl ≤ pkl d t i (i - 1) := pkl_lower hd hi1 hit
  have hplpos : 0 < pl := by rw [hpl]; positivity
  have hw := wt_pos hd hi1
  have hS := wt_sum_le hd hi1 t
  calc (∑ l ∈ Icc i t, wt d l) / (wt d i * pkl d t i (i - 1))
      ≤ (2 * ((d : ℝ) + 1) / (i : ℝ) ^ 2) / (wt d i * pkl d t i (i - 1)) :=
        div_le_div_of_nonneg_right hS (mul_nonneg hw.le (pkl_nonneg _ _))
    _ ≤ (2 * ((d : ℝ) + 1) / (i : ℝ) ^ 2) / (wt d i * pl) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hw hplpos)
          (mul_le_mul_of_nonneg_left hlow hw.le)
    _ = 24 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2 * ((i : ℝ) + d - 1) ^ 2
          / ((2 * (i : ℝ) + d - 1) * (i : ℝ) ^ 2 * t * ((t : ℝ) - i + 1)) := by
        rw [hpl]; unfold wt; field_simp <;> ring
    _ ≤ 24 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * W0 t ^ 2
          / ((i : ℝ) * t * ((t : ℝ) - i + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have k1 : (i : ℝ) + d - 1 ≤ d * i := by nlinarith
        have k2 : (i : ℝ) + d - 1 ≤ 2 * i + d - 1 := by linarith
        have key : ((i : ℝ) + d - 1) ^ 2 ≤ d * i * (2 * i + d - 1) := by
          rw [sq]; exact mul_le_mul k1 k2 hid.le (by positivity)
        have hc : 0 ≤ 24 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2
            * ((i : ℝ) * t * ((t : ℝ) - i + 1)) := by positivity
        calc 24 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2 * ((i : ℝ) + d - 1) ^ 2
              * ((i : ℝ) * t * ((t : ℝ) - i + 1))
            = (24 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2
              * ((i : ℝ) * t * ((t : ℝ) - i + 1))) * ((i : ℝ) + d - 1) ^ 2 := by ring
          _ ≤ (24 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2
              * ((i : ℝ) * t * ((t : ℝ) - i + 1))) * (d * i * (2 * i + d - 1)) :=
            mul_le_mul_of_nonneg_left key hc
          _ = 24 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * W0 t ^ 2
              * ((2 * (i : ℝ) + d - 1) * (i : ℝ) ^ 2 * t * ((t : ℝ) - i + 1)) := by ring

/-- `Σ_{i=1}^t 1/(i t (t-i+1)) = 2 H_t/(t(t+1)) ≤ 2(1 + log t)/(t(t+1))`. -/
lemma sum_inv_le (ht : 1 ≤ t) :
    ∑ i ∈ Icc 1 t, 1 / ((i : ℝ) * t * ((t : ℝ) - i + 1))
      ≤ 2 * (1 + Real.log t) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hrefl : ∑ i ∈ Icc 1 t, 1 / ((t : ℝ) - i + 1) = ∑ i ∈ Icc 1 t, 1 / (i : ℝ) := by
    have h := Finset.sum_Ico_reflect (fun n : ℕ => 1 / (n : ℝ)) 1 (show t + 1 ≤ (t + 1) + 1 by omega)
    rw [show t + 1 + 1 - (t + 1) = 1 by omega, show t + 1 + 1 - 1 = t + 1 by omega,
      Finset.Ico_add_one_right_eq_Icc] at h
    rw [← h]
    refine sum_congr rfl fun i hi => ?_
    have := (mem_Icc.mp hi).2
    show 1 / ((t : ℝ) - i + 1) = 1 / ((t + 1 - i : ℕ) : ℝ)
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hH : ∑ i ∈ Icc 1 t, 1 / (i : ℝ) ≤ 1 + Real.log t := by
    have := harmonic_le_one_add_log t
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have hsplit : ∀ i ∈ Icc 1 t, 1 / ((i : ℝ) * t * ((t : ℝ) - i + 1))
      = (1 / ((t : ℝ) * ((t : ℝ) + 1))) * (1 / (i : ℝ) + 1 / ((t : ℝ) - i + 1)) := by
    intro i hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have hit : (i : ℝ) ≤ t := by exact_mod_cast (mem_Icc.mp hi).2
    have h1 : (t : ℝ) - i + 1 ≠ 0 := by linarith
    have h2 : (i : ℝ) ≠ 0 := by linarith
    field_simp <;> ring
  rw [sum_congr rfl hsplit, ← mul_sum, sum_add_distrib, hrefl]
  calc 1 / ((t : ℝ) * ((t : ℝ) + 1)) * (∑ i ∈ Icc 1 t, 1 / (i : ℝ) + ∑ i ∈ Icc 1 t, 1 / (i : ℝ))
      = 2 * (∑ i ∈ Icc 1 t, 1 / (i : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1)) := by ring
    _ ≤ 2 * (1 + Real.log t) / ((t : ℝ) * ((t : ℝ) + 1)) := by gcongr

/-- `L_t = (t+1)² log(2+t)` (prop:absorption). -/
def _root_.Kpz.Rows.Lsec (t : ℕ) : ℝ := ((t : ℝ) + 1) ^ 2 * Real.log (2 + t)

lemma one_lt_log_two_add (ht : 1 ≤ t) : 1 < Real.log (2 + t) := by
  have h3 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by have := Real.exp_one_lt_d9; linarith)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  exact h3.trans_le (Real.log_le_log (by norm_num) (by linarith))

lemma _root_.Kpz.Rows.one_le_Lsec (ht : 1 ≤ t) : 1 ≤ Lsec t := by
  have h := one_lt_log_two_add ht
  have ht' : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  unfold Lsec
  nlinarith

/-- **The hitting-time bound**: `max_j m_j = m_t ≤ 12 d^2(d+1)(d-1)^2 L_t`. -/
theorem hitm_le (hd : 2 ≤ d) (ht : 1 ≤ t) :
    (secChain (t := t) hd).hitm (wt d) t ≤ 12 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * Lsec t := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hdm : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set C' := (d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 with hC'
  have hC0 : 0 ≤ C' := by rw [hC']; positivity
  unfold Chain.hitm
  have hlog := one_lt_log_two_add ht
  have hlog2 : 1 + Real.log t ≤ 2 * Real.log (2 + t) := by
    have : Real.log t ≤ Real.log (2 + t) := Real.log_le_log ht0 (by linarith)
    linarith
  have hlt0 : 0 ≤ 1 + Real.log t := by
    have := Real.log_nonneg ht'
    linarith
  calc ∑ i ∈ Icc 1 t, (secChain (t := t) hd).hitΔ (wt d) i
      ≤ ∑ i ∈ Icc 1 t, 24 * C' * W0 t ^ 2 * (1 / ((i : ℝ) * t * ((t : ℝ) - i + 1))) :=
        sum_le_sum fun i hi => by
          rw [mul_one_div]
          exact hitΔ_le hd (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    _ = 24 * C' * W0 t ^ 2 * ∑ i ∈ Icc 1 t, 1 / ((i : ℝ) * t * ((t : ℝ) - i + 1)) := by
        rw [mul_sum]
    _ ≤ 24 * C' * W0 t ^ 2 * (2 * (1 + Real.log t) / ((t : ℝ) * ((t : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (sum_inv_le ht) (by positivity)
    _ = 3 * C' * ((t : ℝ) + 1) ^ 2 * (((t : ℝ) + 1) * (1 + Real.log t)) / t := by
        unfold W0; field_simp <;> ring
    _ ≤ 12 * C' * Lsec t := by
        rw [div_le_iff₀ ht0]
        have h1 : ((t : ℝ) + 1) * (1 + Real.log t) ≤ (2 * t) * (2 * Real.log (2 + t)) :=
          mul_le_mul (by linarith) hlog2 hlt0 (by positivity)
        unfold Lsec
        calc 3 * C' * ((t : ℝ) + 1) ^ 2 * (((t : ℝ) + 1) * (1 + Real.log t))
            ≤ 3 * C' * ((t : ℝ) + 1) ^ 2 * ((2 * t) * (2 * Real.log (2 + t))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 12 * C' * (((t : ℝ) + 1) ^ 2 * Real.log (2 + t)) * t := by ring

/-! ### prop:absorption -/

/-- `C_d = 24 d^2 (d+1)(d-1)^2 + 1`. -/
def Cab (d : ℕ) : ℝ := 24 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) + 1

lemma Cab_pos : 0 < Cab d := by
  unfold Cab; positivity

/-- `2 m_t + 1 ≤ C_d L_t`. -/
lemma two_hitm_le (hd : 2 ≤ d) (ht : 1 ≤ t) :
    2 * (secChain (t := t) hd).hitm (wt d) t + 1 ≤ Cab d * Lsec t := by
  have h := hitm_le hd ht
  have hL := one_le_Lsec ht
  unfold Cab
  have hC : 0 ≤ (d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    positivity
  nlinarith

variable {r : ℕ} [NeZero d]

/-- **prop:absorption**: let `Z` act on `Aux_t ⊗ (ℂ^d)^{⊗r}` trivially on the sites of
`l2`, and conjugate it by the zero-rapidity gates of the sites `l1 ++ l2` (head first; the
`b = |l2|` fresh sites last). Then the part of the result `W` orthogonal to `1_Aux ⊗ (⋯)` obeys
`‖W - τ_A(W)‖^2 = ‖Z‖^2 - ‖τ_A(W)‖^2 ≤ 2 exp(-(log 2) b/(C_d L_t)) ‖Z‖^2`. -/
theorem absorb_conjL (hd : 2 ≤ d) (ht : 1 ≤ t) (l1 l2 : List (Fin r))
    (hnd : (l1 ++ l2).Nodup) (Z : Matrix (Big d t r) (Big d t r) ℂ)
    (hZ : ∀ j ∈ l2, ((Fc d t r).U j).Comm Z) :
    hn Z ^ 2 - hn ((Fc d t r).V.ptr ((Fc d t r).conjL (l1 ++ l2) Z)) ^ 2
      ≤ 2 * Real.exp (-(Real.log 2) * l2.length / (Cab d * Lsec t)) * hn Z ^ 2 := by
  obtain ⟨-, hnd2, hdisj⟩ := List.nodup_append.mp hnd
  set Z0 := (Fc d t r).conjL l1 Z with hZ0def
  have hZ0 : ∀ j ∈ l2, ((Fc d t r).U j).Comm Z0 := fun j hj =>
    comm_conjL _ l1 (fun h => hdisj j h j hj rfl) (hZ j hj)
  set C := secChain (t := t) hd
  set π : ℕ → ℕ → ℝ := fun b => (stepP d t)^[b] (secW Z0) with hπdef
  have hπ : ∀ b l, 0 ≤ π b l := by
    intro b
    induction b with
    | zero => exact secW_nonneg Z0
    | succ b ih =>
      intro l
      simp only [hπdef, Function.iterate_succ_apply']
      exact sum_nonneg fun k _ => mul_nonneg (ih k) (pkl_nonneg _ _)
  have hstep : ∀ b, ∀ l ≤ t, π (b + 1) l = ∑ j ∈ range (t + 1), π b j * C.p j l := by
    intro b l _
    simp only [hπdef, Function.iterate_succ_apply']
    rfl
  have hw : ∀ j, 1 ≤ j → j ≤ t → 0 < wt d j := fun j hj _ => wt_pos hd hj
  have hdb : ∀ j, 1 ≤ j → j < t → wt d j * C.p j (j + 1) = wt d (j + 1) * C.p (j + 1) j :=
    fun j hj1 hjt => wt_db hd hj1 hjt
  have hdn : ∀ j, 1 ≤ j → j ≤ t → 0 < C.p j (j - 1) := by
    intro j hj1 hjt
    refine lt_of_lt_of_le ?_ (pkl_lower hd hj1 hjt)
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have : (0 : ℝ) < (t : ℝ) - j + 1 := by
      have : (j : ℝ) ≤ t := by exact_mod_cast hjt
      linarith
    have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have := W0_pos t
    positivity
  have hmain := C.chain_absorb (fun _ _ h => secChain_tri hd h) (wt d) hw hdb hdn π hπ hstep l2.length
  -- identify the two masses
  set W := (Fc d t r).conjL (l1 ++ l2) Z with hWdef
  have hW : W = (Fc d t r).conjL l2 Z0 := conjL_append _ l1 l2 Z
  have hπb : π l2.length = secW W := by
    rw [hW]; exact (secW_conjL hd l2 Z0 hnd2 hZ0).symm
  have hnW : hn W = hn Z := by rw [hWdef, hn_conjL]
  have hnZ0 : hn Z0 = hn Z := by rw [hZ0def, hn_conjL]
  have hmb : Chain.mass (π l2.length) t
      = hn Z ^ 2 - hn ((Fc d t r).V.ptr W) ^ 2 := by
    rw [hπb, ← hnW, secW_sum hd W, Chain.sum_range_split, secW_zero hd]
    unfold Chain.mass; ring
  have hm0 : Chain.mass (π 0) t ≤ hn Z ^ 2 := by
    rw [← hnZ0, secW_sum hd Z0, Chain.sum_range_split]
    unfold Chain.mass
    have := secW_nonneg Z0 0
    simp only [hπdef, Function.iterate_zero, id]
    linarith
  rw [hmb] at hmain
  have hexp : Real.exp (-(Real.log 2) * l2.length / (2 * C.hitm (wt d) t + 1))
      ≤ Real.exp (-(Real.log 2) * l2.length / (Cab d * Lsec t)) := by
    apply Real.exp_le_exp.mpr
    have hM : 0 ≤ C.hitm (wt d) t := C.hitm_nonneg (wt d) hw hdn t le_rfl
    have h2 := two_hitm_le hd ht
    have hl : 0 ≤ Real.log 2 * l2.length := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hl (by positivity) h2
  calc hn Z ^ 2 - hn ((Fc d t r).V.ptr W) ^ 2
      ≤ 2 * Real.exp (-(Real.log 2) * l2.length / (2 * C.hitm (wt d) t + 1)) * Chain.mass (π 0) t :=
        hmain
    _ ≤ 2 * Real.exp (-(Real.log 2) * l2.length / (Cab d * Lsec t)) * hn Z ^ 2 := by
        have h0 : 0 ≤ Chain.mass (π 0) t := sum_nonneg fun l _ => hπ 0 l
        gcongr

/-- prop:absorption in the orthogonal-part form: `‖W - τ_A(W)‖^2 ≤ 2 e^{-(log 2) b/(C_d L_t)} ‖Z‖^2`. -/
theorem absorb_conjL' (hd : 2 ≤ d) (ht : 1 ≤ t) (l1 l2 : List (Fin r))
    (hnd : (l1 ++ l2).Nodup) (Z : Matrix (Big d t r) (Big d t r) ℂ)
    (hZ : ∀ j ∈ l2, ((Fc d t r).U j).Comm Z) :
    hn ((Fc d t r).conjL (l1 ++ l2) Z - (Fc d t r).V.ptr ((Fc d t r).conjL (l1 ++ l2) Z)) ^ 2
      ≤ 2 * Real.exp (-(Real.log 2) * l2.length / (Cab d * Lsec t)) * hn Z ^ 2 := by
  have h := absorb_conjL hd ht l1 l2 hnd Z hZ
  have hp := hn_sq_ptr (Fc d t r).V (Fc d t r).hV ((Fc d t r).conjL (l1 ++ l2) Z)
  rw [hn_conjL] at hp
  linarith

lemma mem_drop_lI {b : ℕ} (hb : b ≤ r) {j : Fin r} (hj : j ∈ (lI r).drop (r - b)) :
    (j : ℕ) < b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
  have hi' : i < b := by
    rw [List.length_drop, length_lI] at hi; omega
  rw [List.getElem_drop]
  unfold lI
  rw [List.getElem_reverse, List.getElem_finRange]
  simp only [List.length_finRange, Fin.coe_cast]
  omega

/-- **prop:absorption** for the finite-volume channel (the form used in cor:localize-step):
if `Y` acts trivially on the sites `j < b` of `Cfg d r` (the fresh sites, whose gates act
last), then `‖Y‖^2 - ‖𝒯_I Y‖^2 ≤ 2 exp(-(log 2) b/(C_d L_t)) ‖Y‖^2`. -/
theorem absorb_Tc (hd : 2 ≤ d) (ht : 1 ≤ t) {b : ℕ} (hb : b ≤ r)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) (hY : ∀ j : Fin r, (j : ℕ) < b → (siteMU j).Comm Y) :
    hn Y ^ 2 - hn (Tc (s := t) univ Y) ^ 2
      ≤ 2 * Real.exp (-(Real.log 2) * b / (Cab d * Lsec t)) * hn Y ^ 2 := by
  set l1 := (lI r).take (r - b)
  set l2 := (lI r).drop (r - b)
  have happ : l1 ++ l2 = lI r := List.take_append_drop _ _
  have hlen : l2.length = b := by rw [List.length_drop, length_lI]; omega
  have hZ : ∀ j ∈ l2, ((Fc d t r).U j).Comm (siteHom (SymIdx d t) (Cfg d r) Y) := by
    intro j hj a c
    rw [UE_Fc, ← map_mul, ← map_mul, hY j (mem_drop_lI hb hj) a c]
  have h := absorb_conjL hd ht l1 l2 (happ ▸ lI_nodup r) _ hZ
  rw [happ, hlen] at h
  have hT : (Fc d t r).V.ptr ((Fc d t r).conjL (lI r) (siteHom (SymIdx d t) (Cfg d r) Y))
      = siteHom (SymIdx d t) (Cfg d r) (Tc (s := t) univ Y) := by
    rw [← chan_site, Frame.chan_apply]
    congr 2
    simp
  rw [hT, hn_sq_siteHom, hn_sq_siteHom] at h
  have hc : (0 : ℝ) < Fintype.card (SymIdx d t) := by exact_mod_cast Fintype.card_pos
  have h' : (Fintype.card (SymIdx d t) : ℝ) * (hn Y ^ 2 - hn (Tc (s := t) univ Y) ^ 2)
      ≤ (Fintype.card (SymIdx d t) : ℝ)
        * (2 * Real.exp (-(Real.log 2) * b / (Cab d * Lsec t)) * hn Y ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h' hc

end Kpz.Rows.Finite
