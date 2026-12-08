import Kpz.Singlet.Walk
import Kpz.Singlet.Recolour
import Kpz.TraceState.Local

/-! lem:twist (i): twists at one or two bonds of the open chain.

On the open chain of `L` sites (manuscript sites `1, …, N`), the bond `e_j` between the sites `j`
and `j + 1` is `bond (j - 1)` (0-indexed sites), and `R_j = |x_j|` is the diagonal operator
`dep w j`. The step `ς_j = R_j - R_{j-1}` is `stepS j`, the twisted bond is
`Δ_j(θ) = e^{-iθς_j} e_j e^{iθς_j} - e_j` (`twistD j θ`). Conjugating `H_N` by
`e^{i(θR_j + θ'R_{j'})}` changes only the bonds `e_j` and `e_{j'}` (`conj_tlH_two`), and the
characteristic function of the transferred depths under `p_t` is a trace (`pairE_twist_two`). -/

noncomputable section
open Matrix Finset

namespace Kpz.Singlet

variable {d L : ℕ}

/-- The diagonal unitary `e^{if}`. -/
def dexp (f : Config d L → ℝ) : Op d L :=
  diagonal fun w => Complex.exp (Complex.I * f w)

theorem dexp_mul_dexp_neg (f : Config d L → ℝ) : dexp f * dexp (fun w => -f w) = 1 := by
  unfold dexp
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext w
  rw [← Complex.exp_add]
  push_cast
  simp

theorem dexp_neg_mul_dexp (f : Config d L → ℝ) : dexp (fun w => -f w) * dexp f = 1 := by
  have := dexp_mul_dexp_neg (fun w => -f w)
  simpa only [neg_neg] using this

theorem conj_dexp_apply (f : Config d L → ℝ) (B : Op d L) (w w' : Config d L) :
    (dexp (fun w => -f w) * B * dexp f) w w' =
      Complex.exp (Complex.I * (f w' - f w)) * B w w' := by
  unfold dexp
  rw [mul_diagonal, diagonal_mul]
  push_cast
  rw [mul_comm (Complex.exp _) (B w w'), mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  ring

/-- `ς_j = R_j - R_{j-1}`. -/
def stepS (j : ℕ) (w : Config d L) : ℝ := (dep w j : ℝ) - dep w (j - 1)

/-- `Δ_j(θ) = e^{-iθς_j} e_j e^{iθς_j} - e_j`, with `e_j = bond (j - 1)`. -/
def twistD (j : ℕ) (θ : ℝ) : Op d L :=
  dexp (fun w => -(θ * stepS j w)) * bond (j - 1) * dexp (fun w => θ * stepS j w) - bond (j - 1)

/-- A bond `e_{l+1}` connects only words with the same `R_m`, `m ≠ l + 1`. -/
theorem dep_eq_of_bond_ne_zero {l m : ℕ} (hm : m ≠ l + 1) {w w' : Config d L}
    (h : (bond l : Op d L) w w' ≠ 0) : dep w m = dep w' m := by
  have hc := bond_commute_diagonal_stk (d := d) (L := L) (fun s => (s.length : ℂ)) hm
  have e := congrFun (congrFun hc.eq w) w'
  rw [mul_diagonal, diagonal_mul] at e
  have : ((stk w' m).length : ℂ) = (stk w m).length := by
    have := mul_left_cancel₀ h (e.trans (mul_comm _ _))
    exact this
  unfold dep
  exact_mod_cast this.symm

/-- **lem:twist (i)**, the Hamiltonian: for distinct `1 ≤ j, j' ≤ L`,
`e^{-i(θR_j + θ'R_{j'})} H_N e^{i(θR_j + θ'R_{j'})} = H_N + Δ_j(θ) + Δ_{j'}(θ')`. -/
theorem conj_tlH_two {j j' : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (hj' : 1 ≤ j') (hjL' : j' ≤ L)
    (hjj : j ≠ j') (θ θ' : ℝ) :
    dexp (fun w => -(θ * dep w j + θ' * dep w j')) * tlH d L *
        dexp (fun w : Config d L => θ * dep w j + θ' * dep w j') =
      tlH d L + twistD j θ + twistD j' θ' := by
  ext w w'
  rw [conj_dexp_apply, Matrix.add_apply, Matrix.add_apply]
  unfold twistD
  rw [Matrix.sub_apply, Matrix.sub_apply, conj_dexp_apply, conj_dexp_apply]
  unfold tlH
  rw [Matrix.sum_apply, Finset.mul_sum]
  have key : ∀ l ∈ range L,
      Complex.exp (Complex.I * (((θ * dep w' j + θ' * dep w' j' : ℝ) : ℂ) -
        ((θ * dep w j + θ' * dep w j' : ℝ) : ℂ))) * (bond l : Op d L) w w' =
      (bond l : Op d L) w w' +
      (if l = j - 1 then Complex.exp (Complex.I * (((θ * stepS j w' : ℝ) : ℂ) -
        ((θ * stepS j w : ℝ) : ℂ))) * (bond (j - 1) : Op d L) w w' -
          (bond (j - 1) : Op d L) w w' else 0) +
      (if l = j' - 1 then Complex.exp (Complex.I * (((θ' * stepS j' w' : ℝ) : ℂ) -
        ((θ' * stepS j' w : ℝ) : ℂ))) * (bond (j' - 1) : Op d L) w w' -
          (bond (j' - 1) : Op d L) w w' else 0) := by
    intro l _
    by_cases h0 : (bond l : Op d L) w w' = 0
    · have z1 : (if l = j - 1 then Complex.exp (Complex.I * (((θ * stepS j w' : ℝ) : ℂ) -
          ((θ * stepS j w : ℝ) : ℂ))) * (bond (j - 1) : Op d L) w w' -
            (bond (j - 1) : Op d L) w w' else 0) = 0 := by
        split_ifs with h
        · subst h; rw [h0, mul_zero, sub_zero]
        · rfl
      have z2 : (if l = j' - 1 then Complex.exp (Complex.I * (((θ' * stepS j' w' : ℝ) : ℂ) -
          ((θ' * stepS j' w : ℝ) : ℂ))) * (bond (j' - 1) : Op d L) w w' -
            (bond (j' - 1) : Op d L) w w' else 0) = 0 := by
        split_ifs with h
        · subst h; rw [h0, mul_zero, sub_zero]
        · rfl
      rw [z1, z2, h0, mul_zero, add_zero, add_zero]
    by_cases h1 : l = j - 1
    · subst h1
      have h2 : j - 1 ≠ j' - 1 := by omega
      rw [ite_eq_left rfl, ite_eq_right h2, add_zero, add_sub_cancel]
      have a1 := dep_eq_of_bond_ne_zero (m := j') (by omega) h0
      have a2 := dep_eq_of_bond_ne_zero (m := j - 1) (by omega) h0
      have e : (θ * dep w' j + θ' * dep w' j' : ℝ) - (θ * dep w j + θ' * dep w j') =
          θ * stepS j w' - θ * stepS j w := by
        unfold stepS; rw [a1, a2]; ring
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, e]
    by_cases h2 : l = j' - 1
    · subst h2
      rw [ite_eq_right h1, ite_eq_left rfl, add_zero, add_sub_cancel]
      have a1 := dep_eq_of_bond_ne_zero (m := j) (by omega) h0
      have a2 := dep_eq_of_bond_ne_zero (m := j' - 1) (by omega) h0
      have e : (θ * dep w' j + θ' * dep w' j' : ℝ) - (θ * dep w j + θ' * dep w j') =
          θ' * stepS j' w' - θ' * stepS j' w := by
        unfold stepS; rw [a1, a2]; ring
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, e]
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
      have a1 := dep_eq_of_bond_ne_zero (m := j) (by omega) h0
      have a2 := dep_eq_of_bond_ne_zero (m := j') (by omega) h0
      have e : (θ * dep w' j + θ' * dep w' j' : ℝ) = θ * dep w j + θ' * dep w j' := by
        rw [a1, a2]
      rw [e, sub_self, mul_zero, Complex.exp_zero, one_mul]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (range L) (j - 1), Finset.sum_ite_eq' (range L) (j' - 1),
    ite_eq_left (mem_range.2 (by omega)), ite_eq_left (mem_range.2 (by omega))]

/-- **lem:twist (i)**, one cut: `e^{-iθR_j} H_N e^{iθR_j} = H_N + Δ_j(θ)`. -/
theorem conj_tlH_one {j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (θ : ℝ) :
    dexp (fun w => -(θ * dep w j)) * tlH d L * dexp (fun w : Config d L => θ * dep w j) =
      tlH d L + twistD j θ := by
  ext w w'
  rw [conj_dexp_apply, Matrix.add_apply]
  unfold twistD
  rw [Matrix.sub_apply, conj_dexp_apply]
  unfold tlH
  rw [Matrix.sum_apply, Finset.mul_sum]
  have key : ∀ l ∈ range L,
      Complex.exp (Complex.I * (((θ * dep w' j : ℝ) : ℂ) - ((θ * dep w j : ℝ) : ℂ))) *
        (bond l : Op d L) w w' =
      (bond l : Op d L) w w' +
      (if l = j - 1 then Complex.exp (Complex.I * (((θ * stepS j w' : ℝ) : ℂ) -
        ((θ * stepS j w : ℝ) : ℂ))) * (bond (j - 1) : Op d L) w w' -
          (bond (j - 1) : Op d L) w w' else 0) := by
    intro l _
    by_cases h0 : (bond l : Op d L) w w' = 0
    · have z1 : (if l = j - 1 then Complex.exp (Complex.I * (((θ * stepS j w' : ℝ) : ℂ) -
          ((θ * stepS j w : ℝ) : ℂ))) * (bond (j - 1) : Op d L) w w' -
            (bond (j - 1) : Op d L) w w' else 0) = 0 := by
        split_ifs with h
        · subst h; rw [h0, mul_zero, sub_zero]
        · rfl
      rw [z1, h0, mul_zero, add_zero]
    by_cases h1 : l = j - 1
    · subst h1
      rw [ite_eq_left rfl, add_sub_cancel]
      have a2 := dep_eq_of_bond_ne_zero (m := j - 1) (by omega) h0
      have e : (θ * dep w' j : ℝ) - θ * dep w j = θ * stepS j w' - θ * stepS j w := by
        unfold stepS; rw [a2]; ring
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, e]
    · rw [ite_eq_right h1, add_zero]
      have a1 := dep_eq_of_bond_ne_zero (m := j) (by omega) h0
      rw [a1, sub_self, mul_zero, Complex.exp_zero, one_mul]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (range L) (j - 1), ite_eq_left (mem_range.2 (by omega))]

/-- Conjugating the propagator by a diagonal unitary. -/
theorem conj_expI (f : Config d L → ℝ) (H : Op d L) (t : ℝ) :
    expI (dexp (fun w => -f w) * H * dexp f) t = dexp (fun w => -f w) * expI H t * dexp f := by
  let U : (Op d L)ˣ := ⟨dexp (fun w => -f w), dexp f, dexp_neg_mul_dexp f, dexp_mul_dexp_neg f⟩
  have e : t • (Complex.I • (dexp (fun w => -f w) * H * dexp f)) =
      (U : Op d L) * (t • (Complex.I • H)) * ((U⁻¹ : (Op d L)ˣ) : Op d L) := by
    simp only [U, Units.inv_mk, Matrix.mul_smul, Matrix.smul_mul]
  unfold expI
  rw [e, Matrix.exp_units_conj]
  rfl

/-- The characteristic function of `f(w') - f(w)` under `p_t` as a trace:
`E_{p_t} e^{i(f(w') - f(w))} = τ(e^{it e^{-if} H e^{if}} e^{-itH})`. -/
theorem pairE_eq_tau (f : Config d L → ℝ) {H : Op d L} (hH : Hᴴ = H) (t : ℝ) :
    (∑ w, ∑ w', (tw H t w w' : ℂ) * Complex.exp (Complex.I * (f w' - f w))) / (d : ℂ) ^ L =
      TraceState.tau (expI (dexp (fun w => -f w) * H * dexp f) t * expI H (-t)) := by
  unfold TraceState.tau
  congr 1
  rw [conj_expI, ← expI_conjTranspose hH, trace]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [conjTranspose_apply, conj_dexp_apply, tw, Complex.ofReal_pow, ← Complex.mul_conj',
    Complex.star_def]
  ring

/-- **lem:twist (i)**, the two-cut formula: for distinct `1 ≤ j, j' ≤ L`,
`E_{p_t} e^{i(θ𝔑_j + θ'𝔑_{j'})} = τ(e^{it(H_N + Δ_j(θ) + Δ_{j'}(θ'))} e^{-itH_N})`. -/
theorem pairE_twist_two {j j' : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (hj' : 1 ≤ j') (hjL' : j' ≤ L)
    (hjj : j ≠ j') (θ θ' t : ℝ) :
    (∑ w, ∑ w', (tw (tlH d L) t w w' : ℂ) * Complex.exp (Complex.I *
        (θ * ((dep w' j : ℝ) - dep w j) + θ' * ((dep w' j' : ℝ) - dep w j')))) / (d : ℂ) ^ L =
      TraceState.tau (expI (tlH d L + twistD j θ + twistD j' θ') t * expI (tlH d L) (-t)) := by
  rw [← conj_tlH_two hj hjL hj' hjL' hjj θ θ', ← pairE_eq_tau _ tlH_conjTranspose t]
  refine congrArg (fun z => z / (d : ℂ) ^ L) ?_
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  apply congrArg (fun z => (tw (tlH d L) t w w' : ℂ) * Complex.exp (Complex.I * z))
  push_cast
  ring

/-- **lem:twist (i)**, one cut: `E_{p_t} e^{iθ𝔑_j} = τ(e^{it(H_N + Δ_j(θ))} e^{-itH_N})`. -/
theorem pairE_twist_one {j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (θ t : ℝ) :
    (∑ w, ∑ w', (tw (tlH d L) t w w' : ℂ) *
        Complex.exp (Complex.I * (θ * ((dep w' j : ℝ) - dep w j)))) / (d : ℂ) ^ L =
      TraceState.tau (expI (tlH d L + twistD j θ) t * expI (tlH d L) (-t)) := by
  rw [← conj_tlH_one hj hjL θ, ← pairE_eq_tau _ tlH_conjTranspose t]
  refine congrArg (fun z => z / (d : ℂ) ^ L) ?_
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  apply congrArg (fun z => (tw (tlH d L) t w w' : ℂ) * Complex.exp (Complex.I * z))
  push_cast
  ring

end Kpz.Singlet
