module

public import Quench.Potts.RowCharges
public import Quench.Potts.RowSpectrum

/-!
# Identifying the first energy of the full microscopic Hamiltonian
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ}
  {e : ℝ} {y : (Fin n → C) → ℂ} {i : Fin n → C} (S : RowSpectrum C n)

namespace RowSpectrum

omit [Nonempty C] in
theorem energy_component (hy : (H (finRotate n)).map Complex.ofReal *ᵥ y = (e:ℂ) • y)
    (hi : S.basis.repr y i ≠ 0) : (S.line i).energy = e := by
  have h : (∑ j, (S.basis.repr y j * ((S.line j).energy:ℂ)) • S.basis j) =
      ∑ j, (S.basis.repr y j * (e:ℂ)) • S.basis j := by
    conv at hy => lhs;arg 2;rw [← S.basis.sum_repr y]
    conv at hy => rhs;arg 2;rw [← S.basis.sum_repr y]
    rw [Matrix.mulVec_sum,smul_sum] at hy
    simp_rw [Matrix.mulVec_smul,← S.vec,RowLine.H_action,smul_smul,
      mul_comm (e:ℂ)] at hy
    simp_rw [← S.vec]
    exact hy
  have h' := congrArg (fun v => (S.basis.repr v : (Fin n → C) → ℂ)) h
  simp only [S.basis.repr_sum_self] at h'
  exact Complex.ofReal_injective (mul_left_cancel₀ hi (congrFun h' i))

omit [Nonempty C] in
theorem energy_index (h₀ : y ≠ 0) (hy : (H (finRotate n)).map Complex.ofReal *ᵥ y = (e:ℂ) • y) :
    ∃ i, (S.line i).energy = e := by
  have h : S.basis.repr y ≠ 0 := by simpa
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp h
  exact ⟨i,S.energy_component hy hi⟩

end RowSpectrum

/-- The first energy strictly above the ground state. The minimization
runs over the whole complex configuration space. -/
def ringFirst (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) :=
  sInf {e : ℝ | (ringVacuum C n).energy < e ∧
    ∃ y : (Fin n → C) → ℂ, y ≠ 0 ∧ (H (finRotate n)).map Complex.ofReal *ᵥ y = (e:ℂ) • y}

theorem RowLine.first_le (L : RowLine C (finRotate n))
    (he : (ringVacuum C n).energy < L.energy) :
    ringFirst C n ≤ L.energy := by
  refine csInf_le ?_ ⟨he,L.v,L.ne,L.H_action⟩
  exact ⟨(ringVacuum C n).energy,fun _ h => h.1.le⟩

theorem RowLine.first_energy (L : RowLine C (finRotate n))
    (he : (ringVacuum C n).energy < L.energy)
    (hmin : ∀ K : RowLine C (finRotate n), (ringVacuum C n).energy < K.energy →
      L.energy ≤ K.energy) :
    ringFirst C n = L.energy := by
  refine le_antisymm (L.first_le he) (le_csInf ⟨L.energy,he,L.v,L.ne,L.H_action⟩ ?_)
  rintro e ⟨he',v,hv,h⟩
  obtain ⟨U⟩ := row_spectrum C n
  obtain ⟨i,hi⟩ := U.energy_index hv h
  rw [← hi] at he' ⊢
  exact hmin _ he'

variable {Q : ℕ} {ζ : ℂ}

theorem spin_at_first [NeZero Q] (hQ : 2 ≤ Q) (hn : 0 < n) (hζ : ζ^Q = 1) (hne : ζ ≠ 1) :
    ∃ L : RowLine (Fin Q) (finRotate n), (ringVacuum (Fin Q) n).energy < L.energy ∧
      L.energy = ringFirst (Fin Q) n ∧ L.momentum = 0 ∧
      (relabel (Fin n) (finRotate Q)).map Complex.ofReal *ᵥ L.v = ζ • L.v ∧
      (ringVacuum (Fin Q) n).uniformSpin (characterSpin Q ζ) ⬝ᵥ L.v ≠ 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨L,hL,hl,hc,hm,ho⟩ := (ringVacuum (Fin Q) n).first_charge hQ hζ hne
  exact ⟨L,hL,(L.first_energy hL hl).symm,hm,hc,ho⟩

end Quench.Potts
end
