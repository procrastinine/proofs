module

public import Quench.Headline.Defs
public import Quench.Three.Degeneracy
public import Quench.Three.Gap

/-!
# Identifying the two lowest energies without reference to a choice of eigenbasis
-/

@[expose] public section
noncomputable section

open Filter Topology Matrix Real

namespace Quench.Headline

open Potts (H δ q recolour ringVacuum ringFirst row_spectrum)

variable {n : ℕ}

/-- The elementary spectator constraint agrees with the tensor product of identities. -/
theorem transverse_eq (Q : ℕ) (j : Fin n) : transverse Q j = recolour (C := Fin Q) j := by
  ext a b
  rw [transverse,recolour]
  by_cases h : ∀ k, k ≠ j → a k = b k
  · rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun k hk => by
      rw [δ,h k (Finset.mem_erase.mp hk).1,ite_eq_left rfl]).symm
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨k,hk,he⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
      (by rw [δ,ite_eq_right (Ne.symm he)])).symm

theorem periodic_eq (Q n : ℕ) :
    periodicRing Q n = H (C := Fin Q) (finRotate n) := by
  ext a b
  rw [periodicRing,Matrix.sum_apply,H]
  apply Finset.sum_congr rfl
  intro j _
  rw [transverse_eq,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases he : a = b
  · subst b
    by_cases hj : a j = a (finRotate n j) <;>
      simp [equalBond,δ,q,hj]
  · simp [equalBond,δ,he]

theorem hamiltonian_eq (n : ℕ) :
    hamiltonian n = H (C := Fin 3) (finRotate n) := periodic_eq 3 n

theorem energy_iff (n : ℕ) (e : ℝ) : isEnergy n e ↔
    ∃ ψ : (Fin n → Fin 3) → ℂ, ψ ≠ 0 ∧
      (H (finRotate n)).map Complex.ofReal *ᵥ ψ = (e:ℂ) • ψ := by
  rw [isEnergy,energyOf,hamiltonian_eq]

theorem least (n : ℕ) :
    IsLeast {E | isEnergy n E} (ringVacuum (Fin 3) n).energy := by
  let Ω := ringVacuum (Fin 3) n
  refine ⟨(energy_iff n _).mpr ⟨Ω.line.v,Ω.line.ne,?_⟩,?_⟩
  · simpa only [Ω.line_energy] using Ω.line.H_action
  intro e he
  obtain ⟨ψ,hψ,hh⟩ := (energy_iff n e).mp he
  obtain ⟨S⟩ := row_spectrum (Fin 3) n
  obtain ⟨i,hi⟩ := S.energy_index hψ hh
  exact ((S.line i).above_ground Ω).trans_eq hi

theorem ground_eq (n : ℕ) : groundEnergy n = (ringVacuum (Fin 3) n).energy :=
  (least n).csInf_eq

theorem first_eq (n : ℕ) : firstEnergy n = ringFirst (Fin 3) n := by
  change sInf {E | groundEnergy n < E ∧ isEnergy n E} = _
  simp only [ringFirst,ground_eq,energy_iff]

theorem first_spec (hn : 0 < n) :
    IsLeast {E | groundEnergy n < E ∧ isEnergy n E} (firstEnergy n) := by
  obtain ⟨S⟩ := row_spectrum (Fin 3) n
  obtain ⟨h,i,hi⟩ := S.first_index (by decide) hn
  constructor
  · rw [Set.mem_ofPred_eq,ground_eq,first_eq,energy_iff]
    refine ⟨h,(S.line i).v,(S.line i).ne,?_⟩
    rw [← hi]
    exact (S.line i).H_action
  intro E hE
  exact csInf_le ⟨groundEnergy n,fun _ hw => hw.1.le⟩ hE

theorem bulk_eq : bulkEnergy = Potts.bulkEnergy (Fin 3) := by
  simp only [bulkEnergy,ground_eq]
  exact (Potts.Vacuum.energy_limit (ringVacuum (Fin 3))).limUnder_eq

theorem multiplicity_eq (n : ℕ) (e : ℝ) :
    multiplicityAt n e = Module.finrank ℂ (Potts.energySpace (Fin 3) n e) := by
  rw [multiplicityAt,hamiltonian_eq]
  rfl

open Potts.Three.Spectral
open Finset

theorem ground_simple (n : ℕ) : multiplicityAt n (groundEnergy n) = 1 := by
  obtain ⟨S⟩ := row_spectrum (Fin 3) n
  let Ω := ringVacuum (Fin 3) n
  rw [multiplicity_eq,ground_eq,S.energy_dimension]
  have h : (↑(#{i | (S.line i).energy = Ω.energy} : ℕ) : ℝ) = 1 := by
    rw [← S.ground_count Ω ell_pos.le ell_upper, ← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    simp only [Potts.RowLine.gap,lt_div_iff₀ (Potts.velocity_pos ell_pos.le ell_upper),
      zero_mul,sub_pos]
    rcases ((S.line i).above_ground Ω).eq_or_lt with he|he
    · simp [he]
    simp [he,he.ne']
  exact_mod_cast h

end Quench.Headline
end
