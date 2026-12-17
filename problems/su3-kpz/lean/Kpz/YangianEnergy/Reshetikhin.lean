import Kpz.YangianEnergy.Recursion

/-!
# The Reshetikhin identity with its local primitive

The second derivative of the checked Sutherland relation expresses
the double commutator as a discrete difference. The cubic coefficient
of each scattering phase fixes the primitive, including for graphs
with cycles. An arbitrary real affine change of the interaction only
rescales this primitive by the cube of the slope.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian

variable {d N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

/-- A primitive of the double commutator on three consecutive sites. -/
def Reshetikhin (h Y : Two d) : Prop :=
  adM (emb12 h + emb23 h) (adM (emb12 h) (emb23 h)) = emb23 Y - emb12 Y

lemma Reshetikhin.affine {h Y : Two d} (hr : Reshetikhin h Y) (r s : ℂ) :
    Reshetikhin (r • h + s • 1) (r ^ 3 • Y) := by
  unfold Reshetikhin at *
  rw [emb12_add, emb23_add, emb12_smul, emb23_smul, emb12_smul, emb23_smul,
    emb12_one, emb23_one, ad_shift, emb23_smul, emb12_smul, ← smul_sub, ← hr]
  simp only [ad_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_sub, smul_add, sub_mul, mul_sub]
  module

namespace RationalSquare

variable [NeZero d] (Q : RationalSquare V)

theorem reshetikhin : Reshetikhin Q.h8 (Q.S.bond Q.cubic) := by
  have h := Q.local_recursion 2 0
  simp only [convolution_two, Nat.add_zero, show 1+1 = (2 : ℕ) by rfl,
    show 2+1 = (3 : ℕ) by rfl, check12, check23, iteratedDeriv_zero, Q.checked_zero,
    Q.checked_one, Q.checked_two, Q.checked_three, emb12Hom_apply, emb23Hom_apply,
    one_mul, mul_one] at h
  have e := congrArg (fun X => -Complex.I • X) h
  simp only [two_mul, neg_smul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, smul_neg, smul_smul, Complex.I_mul_I, one_smul, add_mul,
    neg_neg] at e
  unfold Reshetikhin
  simp only [ad_apply]
  linear_combination (norm := noncomm_ring) e

theorem interaction_reshetikhin (σ μ : ℝ) :
    Reshetikhin (Q.interaction σ μ)
      ((((σ / 2 : ℝ) : ℂ)) ^ 3 • Q.S.bond Q.cubic) :=
  Q.reshetikhin.affine _ _

/-- The test in a single nonzero direction suffices. -/
theorem reshetikhin_of_test {h : Two d} {σ : ℝ} {v : Fin N → ℝ}
    (hv : v ≠ 0) (hi : Invariant V h) (hh : hᴴ = h) (ht : Test V h σ (V.act v)) :
    Reshetikhin h (((σ / 2 : ℝ) : ℂ) ^ 3 • Q.S.bond Q.cubic) := by
  obtain ⟨μ, rfl⟩ := (Q.classify hv).mp ⟨hi, hh, ht⟩
  exact Q.interaction_reshetikhin σ μ

theorem reshetikhin_of_rule {η : Fin Q.size → ℝ} {κ : ℝ} (hr : Q.S.Rule η κ) :
    ∃ y : Fin Q.size → ℝ, y Q.root = 0 ∧
      (∀ ⦃j k⦄, Q.S.graph.Adj j k → y j - y k = (η j - η k)^3 / 2) ∧
      Reshetikhin (Q.S.bond η) (Q.S.bond y) := by
  refine ⟨fun j => (κ / 8)^3 * Q.cubic j, by simp [Q.cubic_root], ?_, ?_⟩
  · intro j k he
    have h := (TensorSquare.energy_rule Q.labels he).2
    change Q.level j - Q.level k = _ at h
    rw [← mul_sub, Q.cubic_step he, (hr he).2, h]
    ring
  · obtain ⟨μ, hμ⟩ := TensorSquare.physical_affine Q.labels hr
    rw [hμ, show Q.S.bond (fun j => (κ / 8)^3 * Q.cubic j) =
        ((κ / 8 : ℝ) : ℂ) ^ 3 • Q.S.bond Q.cubic by
      simp only [TensorSquare.bond, Complex.ofReal_mul, Complex.ofReal_pow, smul_sum, smul_smul]]
    exact Q.reshetikhin.affine _ _

end RationalSquare

/-- Acyclicity supplies the consistent phases from the edge gaps alone. -/
theorem TensorSquare.reshetikhin [NeZero d] {n : ℕ} {S : TensorSquare V (Fin n)}
    {η : Fin n → ℝ} {κ : ℝ} (ha : S.graph.IsAcyclic) (hr : S.Rule η κ)
    {root : Fin n} (hs : S.ε root = 1) :
    ∃ y : Fin n → ℝ, y root = 0 ∧
      (∀ ⦃j k⦄, S.graph.Adj j k → y j - y k = (η j - η k)^3 / 2) ∧
      Reshetikhin (S.bond η) (S.bond y) := by
  obtain ⟨z, hz⟩ := S.forest_phases ha (fun _ _ he => (hr he).1) root
  let Q : RationalSquare V := ⟨n, S, root, z, hz, hs⟩
  exact Q.reshetikhin_of_rule hr

end Kpz.Yangian
