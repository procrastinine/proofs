import Kpz.ThermalCorrected.WordCharge

/-!
# Registers of prescribed sizes and spins on a window

Spin registers of any finite list of sizes act on a common space.
For the physical spins on a window we identify the sum of the local
generators with the generators in the basis used for the rotation.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

theorem exists_puts : ∀ (n : ℕ) (size : Fin n → ℕ), ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (_ : Nonempty Ω) (put : ∀ i, Emb (SymIdx 2 (size i)) Ω),
    ∀ i j, i ≠ j → ∀ X Y, Commute (put i X) (put j Y)
  | 0, _ => ⟨Unit,inferInstance,inferInstance,inferInstance,fun i => i.elim0,fun i => i.elim0⟩
  | n+1, size => by
    obtain ⟨Ω,_,_,_,put,h⟩ := exists_puts n fun i => size i.castSucc
    have hne : Nonempty (SymIdx 2 (size (Fin.last n))) := (inferInstance : Nonempty (HalfSpin.rows.Carrier (size (Fin.last n))))
    let put' : ∀ i, Emb (SymIdx 2 (size i)) (Ω × SymIdx 2 (size (Fin.last n))) := Fin.lastCases (siteStar Ω _) fun i => (auxStar Ω _).comp (put i)
    have h₁ (X : Mat (SymIdx 2 (size (Fin.last n)))) : put' (Fin.last n) X = siteHom Ω _ X := by simp only [put',Fin.lastCases_last]; rfl
    have h₂ (i : Fin n) (X : Mat (SymIdx 2 (size i.castSucc))) : put' i.castSucc X = auxHom Ω _ (put i X) := by simp only [put',Fin.lastCases_castSucc]; rfl
    refine ⟨Ω × SymIdx 2 (size (Fin.last n)),inferInstance,inferInstance,inferInstance,put',?_⟩
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j
      refine Fin.lastCases (fun hh => absurd rfl hh) (fun j => ?_) j
      intro _ X Y
      rw [h₁,h₂]
      exact (aux_site_comm _ _ : _ = _).symm
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _ X Y
        rw [h₁,h₂]
        exact aux_site_comm _ _
      · intro hij X Y
        rw [h₂,h₂]
        exact (h i j (fun hh => hij (hh ▸ rfl)) X Y).map (auxHom Ω (SymIdx 2 (size (Fin.last n))))

/-- Registers of prescribed sizes on a common space. -/
theorem exists_registers {ι : Type} [Fintype ι] (size : ι → ℕ) : ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (_ : Nonempty Ω) (R : Registers Ω ι), R.size = size := by
  let f := Fintype.equivFin ι
  obtain ⟨Ω,h₁,h₂,h₃,put,h⟩ := exists_puts (Fintype.card ι) fun i => size (f.symm i)
  have e (i : ι) : size (f.symm (f i)) = size i := by rw [f.symm_apply_apply]
  exact ⟨Ω,h₁,h₂,h₃,{ size := fun i => size (f.symm (f i)), put := fun i => put (f i), apart := fun i j hij => h _ _ fun hh => hij (f.injective hh) },funext e⟩

section Windows
variable {d : ℕ} [NeZero d] {S : Cartesian (One d)}

omit [NeZero d] in
theorem basis_sum (S : Cartesian (One d)) (n : ℕ) (a : Axis) : Cartesian.basis (SpinMoment.spinOn S n 0 n) a = ∑ x : Fin n, loc x (Cartesian.basis S a) := by
  have h (i : Fin 3) := spinOn_all S n i
  have k (x : Fin n) (X : One d) : loc x X = locL x X := rfl
  cases a <;> simp only [Cartesian.basis,h,k,map_add,map_sub,map_smul,sum_add_distrib,sum_sub_distrib,smul_sum]

theorem window_basis {γ : Type} (P : Pattern S γ) (n : ℕ) : windowSpin P n = Cartesian.basis (SpinMoment.spinOn S n 0 n) := by
  rw [windowSpin,← Cartesian.Family.basis_Q]
  exact congrArg Cartesian.basis (Pattern.sum_spin S n 0 n)

/-- The spins of a window of `m+1` sites in the form that the wave estimate uses. -/
theorem window_spins {γ : Type} (P : Pattern S γ) (m : ℕ) : Spins S (windowSpin P m) (windowSpin P 1) := fun a => by
  rw [windowSpin_split,window_basis]
  rfl

end Windows

end Kpz.ThermalCorrected
