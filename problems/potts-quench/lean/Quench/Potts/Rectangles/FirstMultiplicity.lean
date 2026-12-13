module

public import Quench.Potts.Rectangles.FirstEnergy

/-!
# Degeneracy forced by two different colour characters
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
theorem singleton_energy (hy : (H (finRotate n)).map Complex.ofReal *ᵥ y = (e:ℂ) • y)
    (h : ∀ j, (S.line j).energy = e → j = i) :
    y = (S.basis.repr y i) • S.basis i := by
  refine (S.basis.sum_repr y).symm.trans ?_
  rw [sum_eq_single i]
  · intro j _ hj
    have hz : S.basis.repr y j = 0 := by
      by_contra h'
      exact hj (h j (S.energy_component hy h'))
    rw [hz,zero_smul]
  simp

omit [Nonempty C] in
theorem singleton_action (hy : (H (finRotate n)).map Complex.ofReal *ᵥ y = (e:ℂ) • y)
    (h : ∀ j, (S.line j).energy = e → j = i) (h₀ : y ≠ 0)
    {A : Matrix (Fin n → C) (Fin n → C) ℂ} {ζ : ℂ} (ha : A *ᵥ y = ζ • y) :
    A *ᵥ (S.line i).v = ζ • (S.line i).v := by
  have he := S.singleton_energy hy h
  have hs : S.basis.repr y i ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact h₀ he
  rw [he,mulVec_smul,smul_comm ζ] at ha
  rw [S.vec]
  exact smul_right_injective _ hs ha

variable {Q : ℕ} [NeZero Q]

theorem first_index (S : RowSpectrum (Fin Q) n) (hQ : 2 ≤ Q) (hn : 0 < n) :
    (ringVacuum (Fin Q) n).energy < ringFirst (Fin Q) n ∧
      ∃ i, (S.line i).energy = ringFirst (Fin Q) n := by
  obtain ⟨hζ,hne⟩ := principal_charge hQ
  obtain ⟨L,hL,he,_⟩ := spin_at_first hQ hn hζ hne
  obtain ⟨i,hi⟩ := S.energy_index L.ne L.H_action
  exact ⟨hL.trans_eq he,i,hi.trans he⟩

theorem distinct_first (S : RowSpectrum (Fin Q) n) (hQ : 2 ≤ Q) (hn : 0 < n)
    {ζ η : ℂ} (hζ : ζ^Q = 1) (hne : ζ ≠ 1) (hη : η^Q = 1) (hne' : η ≠ 1)
    (hd : ζ ≠ η) :
    ∃ i j, i ≠ j ∧ (S.line i).energy = ringFirst (Fin Q) n ∧
      (S.line j).energy = ringFirst (Fin Q) n := by
  obtain ⟨_,i,hi⟩ := S.first_index hQ hn
  by_contra! h
  have h₁ (j) (hj : (S.line j).energy = ringFirst (Fin Q) n) : j = i :=
    by_contra fun hji => h j i hji hj hi
  obtain ⟨L,_,he,_,hc,_⟩ := spin_at_first hQ hn hζ hne
  obtain ⟨M,_,he',_,hc',_⟩ := spin_at_first hQ hn hη hne'
  have hl := S.singleton_action L.H_action (fun j hj => h₁ _ (hj.trans he)) L.ne hc
  have hm := S.singleton_action M.H_action (fun j hj => h₁ _ (hj.trans he')) M.ne hc'
  exact hd (((S.line i).value_eq hl).symm.trans ((S.line i).value_eq hm))

theorem twice_first (S : RowSpectrum (Fin Q) n) (hQ : 3 ≤ Q) (hn : 0 < n) :
    ∃ i j, i ≠ j ∧ (S.line i).energy = ringFirst (Fin Q) n ∧
      (S.line j).energy = ringFirst (Fin Q) n := by
  have h := Complex.isPrimitiveRoot_exp Q (by omega)
  let ζ := principalCharge Q
  obtain ⟨hζ,hne⟩ := principal_charge (show 2 ≤ Q by omega)
  have h₂ : ζ^2 ≠ 1 := fun he => (by omega : ¬ Q ≤ 2)
    (Nat.le_of_dvd (by decide) (h.dvd_of_pow_eq_one 2 he))
  have h₃ : ζ ≠ ζ^2 := by
    intro he
    rw [sq] at he
    have h₀ : ζ ≠ 0 := Complex.exp_ne_zero _
    exact hne (mul_left_cancel₀ h₀ (he.symm.trans (mul_one ζ).symm))
  exact S.distinct_first (by omega) hn hζ hne (by rw [← pow_mul,mul_comm,pow_mul];simp [ζ,hζ])
    h₂ h₃

end RowSpectrum

end Quench.Potts
end
