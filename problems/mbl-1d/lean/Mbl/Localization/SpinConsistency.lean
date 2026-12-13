module

public import Mbl.Localization.SpinEmbedding
public import Mbl.Localization.VolumeConsistency

/-!
# Stability of the physical conserved sign under changes of volume

When two nested intervals agree near a measured site, the physical
conserved signs in the two intervals are exponentially close after the
smaller operator is tensored with the exterior identity. The estimate
is in operator norm on the full spin Hilbert space.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator

open Extension

namespace Spin

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {p : I → ℤ} {r : J → ℤ} {e : I ↪ J} {H : Matrix I I ℝ}

theorem embed_smul (e : I ↪ J) (s : ℝ) (X : Operator I) :
    embed e (s • X) = s • embed e X := by
  ext x y
  simp only [embed_entry, Matrix.smul_apply]
  split <;> simp

theorem wave_insert (e : I ↪ J) (hr : Function.Injective r) (u : I → ℝ) :
    (fermions hr).wave (insertVec e u) = ∑ i, u i • (fermions hr).c (e i) := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by rw [insertVec_zero e u hj, zero_smul])
    (fun i => by rw [insertVec_self]; rfl)

/-- The parity cancellation in a ladder pair gives the physical
embedding rule for an entire signed occupation. -/
theorem IntervalMap.charge (h : IntervalMap p r e) (hp : Function.Injective p)
    (hr : Function.Injective r) (u : I → ℝ) :
    embed e (Localization.charge ((fermions hp).wave u)) =
      Localization.charge ((fermions hr).wave (insertVec e u)) := by
  rw [Localization.charge, Localization.charge, map_sub, map_add, embed_one, wave_insert]
  have ht : embed e (occupation ((fermions hp).wave u)) =
      occupation (∑ i, u i • (fermions hr).c (e i)) := by
    simp only [occupation, CAR.wave, star_sum, star_smul, star_trivial, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
      map_sum, embed_smul, fermions, star_ladder, h.pair]
  rw [ht]

theorem dressed_oriented (hp : Function.Injective p) (U : Modes H) (i : I) :
    dressedSpin hp U i = charge ((fermions hp).wave (U.oriented i)) := by
  simp only [Modes.oriented, Modes.align, CAR.wave_smul, charge_signed _ (nearestSign_sq _)]
  rfl

end Spin

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {i a b c d : ℤ} {x : ℤ → ℝ}
    {M ρ β s ε g q r : ℝ} {R : ℕ} {ha : A.IsHermitian}

theorem interval_map (hst : Finset.Icc a b ⊆ Finset.Icc c d) :
    Spin.IntervalMap (sites (Finset.Icc a b)) (sites (Finset.Icc c d)) (inclusion hst) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro j hj u v
  have hn : (j : ℤ) ∉ Finset.Icc a b := fun hh => hj ⟨⟨j, hh⟩, Subtype.ext rfl⟩
  have hu := Finset.mem_Icc.mp u.prop
  have hv := Finset.mem_Icc.mp v.prop
  rw [Finset.mem_Icc] at hn
  change (j : ℤ) < (u : ℤ) ↔ (j : ℤ) < (v : ℤ)
  omega

/-- The same conserved sign used for spin memory in a given volume. -/
def siteSign (ha : A.IsHermitian) (x : ℤ → ℝ) (S : Finset ℤ) (u : S) : Spin.Operator S :=
  Spin.dressedSpin (sites S).injective (basis ha x S) u

theorem siteSign_charge (ha : A.IsHermitian) (x : ℤ → ℝ) (S : Finset ℤ) (u : S) :
    siteSign ha x S u = charge ((Spin.fermions (sites S).injective).wave (siteMode ha x S u)) :=
  Spin.dressed_oriented _ _ _

/-- Uniform stability of the exact spin under any nested interval
extension leaving the radius-R neighborhood unchanged. -/
theorem Consistent.spin_compare (h : Consistent ha x i q r) (hr : 0 ≤ r)
    (hst : Finset.Icc a b ⊆ Finset.Icc c d) {u : Finset.Icc a b} (hu : (u : ℤ) = i)
    (hc : ∀ j ∈ Finset.Icc c d, distance id i j ≤ R → j ∈ Finset.Icc a b) :
    ‖Spin.embed (inclusion hst) (siteSign ha x (Finset.Icc a b) u) -
      siteSign ha x (Finset.Icc c d) (inclusion hst u)‖ ≤ 400 * r ^ (R + 1) := by
  let S := Finset.Icc a b
  let T := Finset.Icc c d
  let F := Spin.fermions (sites T).injective
  have hv : ∑ j, (insertVec (inclusion hst) (siteMode ha x S u) j : ℝ) ^ 2 = 1 :=
    (insert_norm _ _).trans ((basis ha x S).oriented_unit u)
  have hw := (basis ha x T).oriented_unit (inclusion hst u)
  rw [siteSign_charge, siteSign_charge, (interval_map hst).charge _ (sites T).injective]
  exact (F.spin_distance hv hw (by positivity) (h.compare a b c d hst u hu R hc)).trans_eq
    (by ring)

end Extension

end Mbl.Localization
