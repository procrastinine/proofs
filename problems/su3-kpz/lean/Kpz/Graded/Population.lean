import Kpz.Graded.EnergyTrace
import Kpz.ZeroMomentum.Conserved

/-!
# Ballistic transport of the relative population

The energy current gives a conserved vector at zero momentum. The two
bonds inside its support contribute equally to the static pairing with
the population current. All other bonds have zero pairing.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Graded

variable {d : ℕ} [NeZero d] (odd : Fin d → Prop) [DecidablePred odd]

lemma energy_mem : emb 1 3 (energyDensity odd) ∈ L0 d := by
  refine ⟨emb_mem_Loc 1 3 _, ?_⟩
  change Kpz.Setting.tau (emb 1 3 (energyDensity odd)) = 0
  rw [tau_eq_inner, Kpz.Fibre.one_eq_emb 1 3, inner_emb, conjTranspose_one, one_mul,
      energyDensity, trace_sub, trace_mul_comm, sub_self, mul_zero]

private lemma energy_project {i : Fin 3} {j : ℕ} (hj : j + 2 ≤ 3)
    (hp : (siteMU i).ptr (energyDensity odd) =
      (d : ℂ)⁻¹ • (-Complex.I) • padL d 0 3 j 2 ((bond odd).jcur2 (population odd))) :
    EL {x | x ≠ 1 + (i : ℤ)} (emb 1 3 (energyDensity odd)) =
      (d : ℂ)⁻¹ • (-Complex.I) • (bond odd).jv (population odd) (1+j) := by
  rw [← emb_ptr, hp, emb_smul, emb_smul, ← Bond.padL_shift 0 1 3 j 2, zero_add, emb_padL hj]
  rfl

private lemma energy_pair {m : ℤ} {i : Fin 3} {j : ℕ} (hj : j + 2 ≤ 3)
    (hm : 1 + (i : ℤ) ∉ Iv m 2)
    (hp : (siteMU i).ptr (energyDensity odd) =
      (d : ℂ)⁻¹ • (-Complex.I) • padL d 0 3 j 2 ((bond odd).jcur2 (population odd)))
    (hc : (bond odd).Conserves (population odd)) :
    ⟪emb 1 3 (energyDensity odd), (bond odd).jv (population odd) m⟫_ℂ =
      (d : ℂ)⁻¹ * (Complex.I * (if 1 + (j : ℤ) = m then
        (((bond odd).jsq (population odd)) : ℂ) else 0)) := by
  have hmem : (bond odd).jv (population odd) m ∈ HL {x | x ≠ 1 + (i : ℤ)} :=
    HL_mono (show Iv m 2 ⊆ {x | x ≠ 1 + (i : ℤ)} from fun x hx e => hm (e ▸ hx)) (Bond.jv_mem m)
  rw [← EL_of_mem hmem, ← inner_EL_symm, energy_project odd hj hp, inner_smul_left,
    inner_smul_left, Bond.inner_jv_jv hc]
  simp

variable {odd}

theorem energy_overlap {a b : Fin d} (ha : ¬odd a) (hb : odd b) :
    (bond odd).phi (emb 1 3 (energyDensity odd)) ((bond odd).xv (population odd)) 0 0 ≠ 0 := by
  obtain ⟨hp, hH, hne, h0⟩ := population_charge ha hb
  have hc := bond_conserves hp
  have hj : 0 < (bond odd).jsq (population odd) := by
    have hi := iota_pos_of_trace odd hH hne h0
    rw [Bond.iota] at hi
    rwa [lt_div_iff₀ (chi_pos hH hne), zero_mul] at hi
  have hχ := chi_pos hH hne
  rw [Bond.xv_eq, Bond.phi_smul_right]
  refine mul_ne_zero (by exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hχ).ne')) ?_
  unfold Bond.phi
  simp only [Bond.U_zero, Bond.Sh_jv, zero_add, Kpz.Setting.ph, Complex.ofReal_zero,
    mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  rw [tsum_eq_sum (s := ({1,2} : Finset ℤ))]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton,
      energy_pair odd (m := 1) (i := 2) (j := 0) (by decide) (by simp [Iv]) (energy_ptr_right odd) hc,
      energy_pair odd (m := 2) (i := 0) (j := 1) (by decide) (by simp [Iv]) (energy_ptr_left odd) hc]
    rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num), ← two_mul]
    exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)))
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hj.ne')))
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    by_cases h : m ≤ 1
    · rw [energy_pair odd (i := 2) (j := 0) (by decide) (by simp [Iv]; omega) (energy_ptr_right odd) hc,
        ite_eq_right (by push_cast; omega), mul_zero, mul_zero]
    · rw [energy_pair odd (i := 0) (j := 1) (by decide) (by simp [Iv]; omega) (energy_ptr_left odd) hc,
        ite_eq_right (by push_cast; omega), mul_zero, mul_zero]

/-- The relative population has nonzero ballistic weight whenever both blocks are present. -/
theorem population_atom {a b : Fin d} (ha : ¬odd a) (hb : odd b) :
    0 < ((bond odd).Ik (population odd) 0).real {0} := by
  obtain ⟨x,hx,h⟩ := energy_gradient odd
  exact (bond odd).current_atom_of_gradient (bond_conserves (population_charge ha hb).1)
    (energy_mem odd) hx h (energy_overlap ha hb)

/-- The ballistic part of Theorem 26.2. -/
theorem population_ballistic {a b : Fin d} (ha : ¬odd a) (hb : odd b) :
    0 < ((bond odd).Ik (population odd) 0).real {0} ∧
    Tendsto (fun t : ℝ => (∑' x : ℤ, (x : ℝ) ^ 2 * (bond odd).ct (population odd) t x) / t ^ 2)
      atTop (𝓝 (((bond odd).Ik (population odd) 0).real {0})) :=
  ⟨population_atom ha hb, population_limit ha hb⟩

end Kpz.Graded
