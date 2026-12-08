import Kpz.Singlet.HeightOpen
import Kpz.Singlet.Volume

/-! The rate in lem:height (iii).

On the open Temperley–Lieb chain of `2n` sites, the second moment of the charge transferred
between the cut `n + r` at time `0` and the cut `n` at time `t` is
`cutVar q n r t = E_{p_t}[(F(x'_n) - F(x_{n+r}))²]`. The chain of `2n` sites sits in the middle of
the chain of `2n + 2` sites (`Kpz.Singlet.emb`), where it becomes the same quantity for the
dynamics without the two extreme bonds; the charge left of the cut changes only through the bond at
the cut, so by the Lieb–Robinson comparison (`Kpz.Singlet.window_compare`) the square roots of
`cutVar` at `n` and `n + 1` differ by `O(√χ |t| e^{40 d |t|} 4^{-n})`. Summing these steps and
passing to the limit with `Kpz.Singlet.tendsto_pairAvg_cut_sq` gives the rate of lem:height (iii):

  `|(χ h_t(r))^{1/2} - (E_{p_t}[(F(x'_n) - F(x_{n+r}))²])^{1/2}| ≤ (64/3) d √χ |t| e^{40 d |t|} 4^{-n}`

for `|r| ≤ n - 1`. -/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

variable {d : ℕ}

/-- `E_{p_t}[(F(x'_n) - F(x_{n+r}))²]` on the open chain of `2n` sites. -/
def cutVar (q : Fin d → ℝ) (n : ℕ) (r : ℤ) (t : ℝ) : ℝ :=
  pairAvg (d := d) (L := 2 * n) t
    (fun w w' => (altSum q (stk w' n) - altSum q (stk w ((n : ℤ) + r).toNat)) ^ 2)

theorem cutVar_eq_hs (q : Fin d → ℝ) {n : ℕ} {r : ℤ} (hr : r.natAbs ≤ n) (t : ℝ) :
    cutVar q n r t = hs (evo (tlH d (2 * n)) t (stagCharge q n) -
      stagCharge q ((n : ℤ) + r).toNat) / (d : ℝ) ^ (2 * n) := by
  rw [stagCharge_eq_diagonal q (show n ≤ 2 * n by omega),
    stagCharge_eq_diagonal q (show ((n : ℤ) + r).toNat ≤ 2 * n by omega)]
  exact pairAvg_sq_sub_diagonal t _ _

/-- The chain of `2n` sites in the middle of the chain of `2n + 2` sites: `cutVar` is the same
quantity for the dynamics of the embedded Hamiltonian. -/
theorem cutVar_eq_emb (q : Fin d → ℝ) {n : ℕ} {r : ℤ} (hr : r.natAbs + 1 ≤ n) (t : ℝ) :
    cutVar q n r t = hs (evo (emb (tlH d (2 * n)) : Op d (2 * n + 2)) t (stagCharge q (n + 1)) -
      stagCharge q (((n + 1 : ℕ) : ℤ) + r).toNat) / (d : ℝ) ^ (2 * n + 2) := by
  set c := ((n : ℤ) + r).toNat with hc
  have hc' : (((n + 1 : ℕ) : ℤ) + r).toNat = c + 1 := by omega
  have hcL : c ≤ 2 * n := by omega
  have hF : Commute (emb (tlH d (2 * n)) : Op d (2 * n + 2)) (firstCharge q) := by
    unfold tlH
    rw [emb_sum]
    refine Commute.sum_left _ _ _ fun l hl => ?_
    by_cases h : l + 1 < 2 * n
    · rw [emb_bond h]; exact bond_commute_firstCharge q (by omega)
    · rw [bond_of_ge (by omega), emb_zero]; exact Commute.zero_left _
  have e : evo (emb (tlH d (2 * n)) : Op d (2 * n + 2)) t (stagCharge q (n + 1)) -
      stagCharge q (c + 1) = -emb (evo (tlH d (2 * n)) t (stagCharge q n) - stagCharge q c) := by
    rw [stagCharge_succ q (show n ≤ 2 * n by omega), stagCharge_succ q hcL, evo_sub,
      evo_of_commute hF, emb_sub, emb_evo]
    abel
  rw [cutVar_eq_hs q (by omega) t, hc', e, hs_neg, hs_emb, pow_add, ← hc]
  by_cases h0 : (d : ℝ) = 0
  · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      div_zero, zero_mul]
    rw [zero_pow (by omega), div_zero]
  · field_simp

/-- In the chain of `2n + 2` sites, the full dynamics and the dynamics of the embedded chain of
`2n` sites move the charge left of the cut `n + 1` by nearly the same amount. -/
theorem norm_evo_tlH_sub_emb_le (q : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖evo (tlH d (2 * n + 2)) t (stagCharge q (n + 1)) -
        evo (emb (tlH d (2 * n)) : Op d (2 * n + 2)) t (stagCharge q (n + 1))‖ ≤
      16 * d * √(chi q * (d : ℝ) ^ (2 * n + 2)) * Real.exp (40 * d * |t|) * |t| / 4 ^ n := by
  have hK : 0 ≤ 2 * d * √(chi q * (d : ℝ) ^ (2 * n + 2)) := by positivity
  have hE : 1 ≤ Real.exp (40 * d * |t|) := Real.one_le_exp (by positivity)
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- `n = 1`: the crude bound `2‖current‖ |t|`
    obtain rfl : n = 1 := by omega
    set Q : Op d 4 := stagCharge q 2 with hQ
    have hW : (emb (tlH d 2) : Op d (2 * 1 + 2)) = win 1 1 0 := emb_tlH rfl (by omega)
    have hH : (tlH d (2 * 1 + 2)) = (win 0 2 4 : Op d 4) := (win_eq_tlH (by omega) (by omega)).symm
    rw [hW, hH]
    have j1 := win_mul_stagCharge_sub (L := 4) q (j := 0) (a := 0) (b := 2) (r := 4) (by omega)
      ⟨by omega, by omega⟩
    have j2 := win_mul_stagCharge_sub (L := 4) q (j := 0) (a := 1) (b := 1) (r := 0) (by omega)
      ⟨by omega, by omega⟩
    have hcur := norm_current_le (L := 4) q (j := 0) (by omega)
    have hb := norm_evo_sub_evo_le (j1.trans j2.symm) (C := 2 * (2 * d * √(chi q * (d : ℝ) ^ 4)))
      (t := t) fun s _ => by
        rw [j1]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_evo (win_conjTranspose _ _ _), norm_evo (win_conjTranspose _ _ _)]
        linarith
    refine hb.trans ?_
    rw [show 2 * 1 + 2 = 4 by rfl]
    have : 2 * (2 * d * √(chi q * (d : ℝ) ^ 4)) * |t| ≤
        2 * (2 * d * √(chi q * (d : ℝ) ^ 4)) * |t| * Real.exp (40 * d * |t|) :=
      le_mul_of_one_le_right (by positivity) hE
    have e : 16 * (d : ℝ) * √(chi q * (d : ℝ) ^ 4) * Real.exp (40 * d * |t|) * |t| / 4 ^ 1 =
        2 * (2 * d * √(chi q * (d : ℝ) ^ 4)) * |t| * Real.exp (40 * d * |t|) := by ring
    rw [e]; exact this
  · -- `n ≥ 2`: the Lieb–Robinson comparison
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hW : (emb (tlH d (2 * (m + 2))) : Op d (2 * (m + 2) + 2)) = win (m + 1) (m + 3) m :=
      emb_tlH rfl (by omega)
    rw [hW]
    have hc := window_compare (L := 2 * (m + 2) + 2) q (j := m + 1) (r := m) (by omega) (by omega) t
    refine hc.trans ?_
    have e : 16 * (d : ℝ) * √(chi q * (d : ℝ) ^ (2 * (m + 2) + 2)) * Real.exp (40 * d * |t|) *
        |t| / 4 ^ (m + 2) = 2 * (2 * d * √(chi q * (d : ℝ) ^ (2 * (m + 2) + 2)) *
          Real.exp (40 * d * |t|) / 4 ^ (m + 1) * |t|) := by
      rw [pow_succ 4 (m + 1)]; field_simp; ring
    rw [e]
    have h0 : 0 ≤ 2 * d * √(chi q * (d : ℝ) ^ (2 * (m + 2) + 2)) * Real.exp (40 * d * |t|) /
        4 ^ (m + 1) * |t| := by positivity
    linarith

/-- **One step in the volume**: the square roots of `cutVar` at `n` and `n + 1` differ by
`16 d √χ |t| e^{40 d |t|} 4^{-n}`. -/
theorem abs_sqrt_cutVar_succ_sub_le (q : Fin d → ℝ) {n : ℕ} {r : ℤ} (hr : r.natAbs + 1 ≤ n)
    (t : ℝ) :
    |√(cutVar q (n + 1) r t) - √(cutVar q n r t)| ≤
      16 * d * √(chi q) * Real.exp (40 * d * |t|) * |t| / 4 ^ n := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hD : ∀ m, (2 * m + 2 : ℕ) ≠ 0 → IsEmpty (Config 0 (2 * m + 2)) := fun m _ =>
      ⟨fun w => (w ⟨0, by omega⟩).elim0⟩
    have h1 : cutVar (d := 0) q (n + 1) r t = 0 := by
      have := hD n (by omega)
      unfold cutVar pairAvg
      simp
    have h2 : cutVar (d := 0) q n r t = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      subst hm
      have := hD m (by omega)
      unfold cutVar pairAvg
      rw [show 2 * (m + 1) = 2 * m + 2 by ring]
      simp
    rw [h1, h2]; simp
  set L := 2 * n + 2 with hL
  have hD : (0 : ℝ) < (d : ℝ) ^ L := by positivity
  set Q : Op d L := stagCharge q (n + 1) with hQ
  set c := (((n + 1 : ℕ) : ℤ) + r).toNat with hc
  set X : Op d L := evo (tlH d L) t Q - stagCharge q c with hX
  set Y : Op d L := evo (emb (tlH d (2 * n)) : Op d L) t Q - stagCharge q c with hY
  have e1 : cutVar q (n + 1) r t = hs X / (d : ℝ) ^ L := by
    rw [cutVar_eq_hs q (by omega) t, show 2 * (n + 1) = L by omega]
  have e2 : cutVar q n r t = hs Y / (d : ℝ) ^ L := cutVar_eq_emb q hr t
  have hsq : ∀ A : Op d L, √(hs A / (d : ℝ) ^ L) = ‖A‖ / √((d : ℝ) ^ L) := by
    intro A
    rw [Real.sqrt_div (hs_nonneg A), frobenius_eq_sqrt]
  have hXY : X - Y = evo (tlH d L) t Q - evo (emb (tlH d (2 * n)) : Op d L) t Q := by
    rw [hX, hY]; abel
  have hc' := norm_evo_tlH_sub_emb_le q (show 1 ≤ n by omega) t
  rw [← hXY] at hc'
  rw [e1, e2, hsq, hsq, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.2 hD)]
  refine ((abs_norm_sub_norm_le X Y).trans hc').trans (le_of_eq ?_)
  rw [Real.sqrt_mul (chi_nonneg q)]
  ring

/-- The steps summed: `|√cutVar(N) - √cutVar(n)| ≤ (64/3) d √χ |t| e^{40 d |t|} 4^{-n}` for
`N ≥ n`. -/
theorem abs_sqrt_cutVar_sub_le (q : Fin d → ℝ) {n : ℕ} {r : ℤ} (hr : r.natAbs + 1 ≤ n) (t : ℝ)
    (N : ℕ) (hN : n ≤ N) :
    |√(cutVar q N r t) - √(cutVar q n r t)| ≤
      64 / 3 * d * √(chi q) * Real.exp (40 * d * |t|) * |t| / 4 ^ n := by
  set K := 16 * d * √(chi q) * Real.exp (40 * d * |t|) * |t| with hK
  have hK0 : 0 ≤ K := by positivity
  -- by induction on `N`: the partial sums of the geometric series
  have key : ∀ k : ℕ, |√(cutVar q (n + k) r t) - √(cutVar q n r t)| ≤
      K * (4 / 3) * (1 - (1 / 4 : ℝ) ^ k) / 4 ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := abs_sqrt_cutVar_succ_sub_le q (n := n + k) (r := r) (by omega) t
      rw [← hK] at hs
      have htri : |√(cutVar q (n + (k + 1)) r t) - √(cutVar q n r t)| ≤
          |√(cutVar q (n + k + 1) r t) - √(cutVar q (n + k) r t)| +
            |√(cutVar q (n + k) r t) - √(cutVar q n r t)| := by
        rw [show n + (k + 1) = n + k + 1 by ring]; exact abs_sub_le _ _ _
      refine htri.trans ((add_le_add hs ih).trans (le_of_eq ?_))
      rw [_root_.one_div_pow, _root_.one_div_pow, pow_add, pow_succ]
      field_simp
      ring
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  refine (key k).trans ?_
  have h1 : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
  have h2 : K * (4 / 3) * (1 - (1 / 4 : ℝ) ^ k) ≤ K * (4 / 3) := by nlinarith
  have e : 64 / 3 * (d : ℝ) * √(chi q) * Real.exp (40 * d * |t|) * |t| = K * (4 / 3) := by
    rw [hK]; ring
  rw [e]
  exact div_le_div_of_nonneg_right h2 (by positivity)

/-- **lem:height (iii)** for the singlet-projector chain. Let `J` be unitary, `X ≠ 0` Hermitian
with `Xᵀ J = -J X`, `W` a unitary with `W* X W = diag(q)`, and on the open Temperley–Lieb chain
of `2n` sites let `(w, w')` have the two-measurement law `p_t` and `F(x_l) = Σ_{y ≤ l} (-1)^y q_y`.
For `n ≥ 1`, `|r| ≤ n - 1` and every real `t`,

  `|(χ h_t(r))^{1/2} - (E_{p_t}[(F(x'_n) - F(x_{n+r}))²])^{1/2}| ≤ (64/3) d √χ |t| e^{40 d |t|} 4^{-n}`,

with `χ = Σ_a q_a² / d` and `h_t` the height function of the infinite singlet-projector chain. -/
theorem abs_sqrt_height_sub_le {J X W : Matrix (Fin d) (Fin d) ℂ} {q : Fin d → ℝ} [NeZero d]
    (hJ : J ∈ unitaryGroup (Fin d) ℂ) (hW1 : Wᴴ * W = 1) (hXh : Xᴴ = X) (hX0 : X ≠ 0)
    (hX : Xᵀ * J = -(J * X)) (hD : Wᴴ * X * W = diagonal fun a => (q a : ℂ)) (t : ℝ) {n : ℕ}
    {r : ℤ} (hr : r.natAbs + 1 ≤ n) :
    |√(susceptibility X * height (sBond J) X t r) -
        √(pairAvg (d := d) (L := 2 * n) t
          (fun w w' => (altSum q (stk w' n) - altSum q (stk w ((n : ℤ) + r).toNat)) ^ 2))| ≤
      64 / 3 * d * √(chi q) * Real.exp (40 * d * |t|) * |t| / 4 ^ n := by
  have hlim := (Real.continuous_sqrt.tendsto _).comp
    (tendsto_pairAvg_cut_sq hJ hW1 hXh hX0 hX hD t r)
  have hlim' : Tendsto (fun N : ℕ => |√(cutVar q N r t) - √(cutVar q n r t)|) atTop
      (𝓝 (|√(susceptibility X * height (sBond J) X t r) -
        √(cutVar q n r t)|)) :=
    ((hlim.sub_const _).abs).congr fun N => rfl
  exact le_of_tendsto hlim' (eventually_atTop.2 ⟨n, fun N hN => abs_sqrt_cutVar_sub_le q hr t N hN⟩)

end Kpz.Singlet
