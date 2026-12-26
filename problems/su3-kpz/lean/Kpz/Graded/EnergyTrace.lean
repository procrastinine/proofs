import Kpz.Graded.EnergyGradient
import Kpz.Graded.Transport

/-!
# The two endpoint traces of the graded energy current

Tracing out one end of the energy current leaves the current of the
relative population on the other two sites, divided by the site dimension.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound

namespace Kpz.Graded

variable {d : ℕ} [NeZero d] (odd : Fin d → Prop) [DecidablePred odd]

def paritySite : Matrix (Fin d) (Fin d) ℂ := diagonal fun a => sg odd a a

lemma swap_expansion : (bond odd).h = ∑ a, ∑ b, sg odd a b • tp2 (eu a b) (eu b a) := by
  ext w v
  rw [show (bond odd).h = Kpz.LaxFamily.toCfg (swapM odd) by rfl, Kpz.LaxFamily.toCfg_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, tp2, ← tpv_update_one, tpv_mul,
    tpv, Fin.prod_univ_two]
  simp only [Function.update, ↓reduceDIte, Fin.isValue,
    smul_eq_mul]
  rw [Finset.sum_eq_single (w 0), Finset.sum_eq_single (w 1)]
  · simp [swapM, eu_apply]; split_ifs <;> simp_all
  · intro b _ hb
    simp [eu_apply, hb]
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [eu_apply, ha]
  · simp

private lemma placed_expansion {L i : ℕ} (h : i+2 ≤ L) :
    placed odd L i = ∑ a, ∑ b, sg odd a b •
      ((siteMU (⟨i, by omega⟩ : Fin L)).E a b * (siteMU (⟨i+1, by omega⟩ : Fin L)).E b a) := by
  rw [placed, swap_expansion]
  simp only [map_sum, map_smul, padL_tp2 h, siteMU_E]

omit [NeZero d] in
private lemma parity_sum {L : ℕ} (j : Fin L) :
    ∑ a, sg odd a a • (siteMU j).E a a = loc j (paritySite odd) := by
  rw [loc_eq_sum, paritySite]
  simp [diagonal_apply]

lemma placed_ptr_left {L i : ℕ} (h : i+2 ≤ L) :
    (siteMU (⟨i, by omega⟩ : Fin L)).ptr (placed odd L i) =
      (d : ℂ)⁻¹ • loc ⟨i+1, by omega⟩ (paritySite odd) := by
  rw [placed_expansion odd h, ← parity_sum, Finset.smul_sum]
  have hc := siteMU_commutes (d := d)
    (show (⟨i+1, by omega⟩ : Fin L) ≠ ⟨i, by omega⟩ by simp)
  simp only [MU.ptr_sum, MU.ptr_smul, MU.ptr_mul_right _ (hc _ _), MU.ptr_E, Fintype.card_fin]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, smul_mul_assoc, one_mul, smul_comm]
  · intro b _ hba
    rw [ite_eq_right hba.symm, zero_mul, smul_zero]
  · simp

lemma placed_ptr_right {L i : ℕ} (h : i+2 ≤ L) :
    (siteMU (⟨i+1, by omega⟩ : Fin L)).ptr (placed odd L i) =
      (d : ℂ)⁻¹ • loc ⟨i, by omega⟩ (paritySite odd) := by
  rw [placed_expansion odd h, ← parity_sum, Finset.smul_sum]
  have hc := siteMU_commutes (d := d)
    (show (⟨i, by omega⟩ : Fin L) ≠ ⟨i+1, by omega⟩ by simp)
  simp only [MU.ptr_sum, MU.ptr_smul, MU.ptr_mul_left _ (hc _ _), MU.ptr_E, Fintype.card_fin]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, mul_smul_comm, mul_one, smul_comm]
  · intro b _ hba
    rw [ite_eq_right hba, mul_zero, smul_zero]
  · simp

private lemma population_current (j : Fin 2) :
    (bond odd).h * loc j (population odd) - loc j (population odd) * (bond odd).h =
      (bond odd).h * loc j (paritySite odd) - loc j (paritySite odd) * (bond odd).h := by
  unfold population
  dsimp only
  rw [loc_sub, loc_smul, loc_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, sub_sub_sub_cancel_right]
  rfl

theorem energy_ptr_right :
    (siteMU (2 : Fin 3)).ptr (energyDensity odd) =
      (d : ℂ)⁻¹ • (-Complex.I) • padL d 0 3 0 2 ((bond odd).jcur2 (population odd)) := by
  have hc : (siteMU (2 : Fin 3)).Comm (placed odd 3 0) :=
    comm_padL (by decide : 0+2 ≤ 3) 0 _ _ (by decide) (by decide)
  have ht : (siteMU (2 : Fin 3)).ptr (placed odd 3 1) =
      (d : ℂ)⁻¹ • loc (1 : Fin 3) (paritySite odd) :=
    placed_ptr_right odd (by decide : 1 + 2 ≤ 3)
  rw [energyDensity, MU.ptr_sub, MU.ptr_mul_left _ hc, MU.ptr_mul_right _ hc, ht,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, Bond.jcur2, population_current,
    map_smul, smul_smul (-Complex.I) Complex.I, neg_mul, Complex.I_mul_I, neg_neg, one_smul, map_sub,
    padL_mul (by decide), padL_mul (by decide), padL_loc (by decide : 0+2 ≤ 3) 0 1 1 rfl]
  rfl

theorem energy_ptr_left :
    (siteMU (0 : Fin 3)).ptr (energyDensity odd) =
      (d : ℂ)⁻¹ • (-Complex.I) • padL d 0 3 1 2 ((bond odd).jcur2 (population odd)) := by
  have hc : (siteMU (0 : Fin 3)).Comm (placed odd 3 1) :=
    comm_padL (by decide : 1+2 ≤ 3) 0 _ _ (by decide) (by decide)
  have ht : (siteMU (0 : Fin 3)).ptr (placed odd 3 0) =
      (d : ℂ)⁻¹ • loc (1 : Fin 3) (paritySite odd) :=
    placed_ptr_left odd (by decide : 0 + 2 ≤ 3)
  have hp : Block odd (paritySite odd) := by
    intro i j hij
    by_cases h : i = j
    · rw [h]
    · exact False.elim (hij (by simp [paritySite, h]))
  have h := bond_conserves hp
  rw [Bond.Conserves, Matrix.mul_add, Matrix.add_mul] at h
  have he : (bond odd).h * loc 1 (paritySite odd) - loc 1 (paritySite odd) * (bond odd).h =
      loc 0 (paritySite odd) * (bond odd).h - (bond odd).h * loc 0 (paritySite odd) := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]
  rw [energyDensity, MU.ptr_sub, MU.ptr_mul_right _ hc, MU.ptr_mul_left _ hc, ht,
    smul_mul_assoc, mul_smul_comm, ← smul_sub, Bond.jcur2, population_current, he,
    map_smul, smul_smul (-Complex.I) Complex.I, neg_mul, Complex.I_mul_I, neg_neg, one_smul, map_sub,
    padL_mul (by decide), padL_mul (by decide), padL_loc (by decide : 1+2 ≤ 3) 0 0 1 rfl]
  rfl

end Kpz.Graded
