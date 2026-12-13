module

public import Squeezing.WardCharged
public import Squeezing.VelocityLimit

@[expose] public section

/-!
# A preparation that can change the energy

Only the invariant expectations of the output state are specified. For
observables of one charge, their root mean square in the output is then
the root sum of squares after the corresponding preparation operators.
This transfers vanishing thermal errors to such states.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed Filter
open scoped Topology

section Finite

variable {N : ℕ} {H Q σ A B : Op N} {β C L r : ℝ}
  {ι : Type*} [Fintype ι] {T : ι → Op N}

structure Compatible (H Q σ : Op N) (T : ι → Op N) (β : ℝ) : Prop where
  positive : 0 ≤ σ
  invariant : ∀ X, Commute Q X → mean σ X = ∑ i, gibbs H (star (T i)*X*T i) β

theorem Compatible.fixed (c : Compatible H Q σ T β) (h : H.toLinearMap.IsSymmetric)
    (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A r) :
    Ward.prepared σ A = prepared H A T β := by
  rw [Ward.prepared,c.invariant _ (ha.invariant hq),prepared]
  simp only [thermal_sq h,star_mul,mul_assoc]

theorem Multiplier.add (m : Multiplier H A β C) (n : Multiplier H B β L)
    (h : H.toLinearMap.IsSymmetric) : Multiplier H (A+B) β (C+L) := by
  refine ⟨add_nonneg m.positive n.positive,fun U u hu => ?_⟩
  rw [add_mul,add_mul]
  exact (thermal_add h).trans (add_le_add (m.bound _ hu) (n.bound _ hu))

theorem Multiplier.sub (m : Multiplier H A β C) (n : Multiplier H B β L)
    (h : H.toLinearMap.IsSymmetric) : Multiplier H (A-B) β (C+L) := by
  refine ⟨add_nonneg m.positive n.positive,fun U u hu => ?_⟩
  rw [sub_mul,add_mul]
  exact (thermal_sub h).trans (add_le_add (m.bound _ hu) (n.bound _ hu))

theorem Multiplier.bounded (h : H.toLinearMap.IsSymmetric) (ha : ‖A‖ ≤ C) :
    Multiplier H A β C := by
  refine ⟨(norm_nonneg _).trans ha,fun U u hu => (thermal_mul h).trans
    (mul_le_mul ha ?_ thermal_nonneg ((norm_nonneg _).trans ha))⟩
  rcases le_total 1 u with hv|hv
  · exact (le_mul_of_one_le_left thermal_nonneg hv).trans
      (le_add_of_nonneg_right (div_nonneg work_nonneg hu.le))
  refine le_add_of_nonneg_of_le (mul_nonneg hu.le thermal_nonneg) ?_
  rw [le_div_iff₀ hu]
  exact (mul_le_of_le_one_right thermal_nonneg hv).trans ((thermal_le_norm h).trans norm_le_work)

theorem Multiplier.times (m : Multiplier H A β C) (h : H.toLinearMap.IsSymmetric)
    (hb : regular H B ≤ L) : Multiplier H (A*B) β (C*L) := by
  have hh := m.sandwich h 1 B
  rw [one_mul,norm_one,one_mul] at hh
  exact hh.grow (mul_le_mul_of_nonneg_left hb m.positive)

end Finite

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H Q σ A : ∀ i, Op (N i)} {β C M r : ℝ}
  {ι : α → Type*} [∀ i, Fintype (ι i)] {T : ∀ i, ι i → Op (N i)}

theorem direct_limit
    (h : ∀ i, (H i).toLinearMap.IsSymmetric) (hq : ∀ i, (Q i).toLinearMap.IsSymmetric)
    (hβ : 0 ≤ β) (c : ∀ᶠ i in l, Compatible (H i) (Q i) (σ i) (T i) β)
    (hw : ∀ᶠ i in l, workload (H i) (T i) β ≤ M)
    (ha : ∀ i, Charged (Q i) (A i) r)
    (hm : ∀ᶠ i in l, Multiplier (H i) (A i) β C)
    (hz : Tendsto (fun i => thermal (H i) (A i) β) l (𝓝 0)) :
    Tendsto (fun i => Ward.prepared (σ i) (A i)) l (𝓝 0) :=
  (prepared_limit (Eventually.of_forall h) hβ hm hw hz).congr'
    (c.mono fun i ci => (ci.fixed (h i) (hq i) (ha i)).symm)

end Squeezing.Velocity
