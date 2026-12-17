import Kpz.YangianCorrected.PhysicalSeries

/-!
# From the finite spin test to a full series

Checking four real values per active local correction implies all the
formal identities on every longer interval. The proof only assumes the
ordinary spin adjoints. No irreducibility is used.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Cartesian
open Axis Finset Matrix Complex
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι α : Type*} [Fintype α] [DecidableEq α]

theorem spinStar_basis {S : Cartesian (Matrix α α ℂ)} (hs : ∀ i, (S i)ᴴ = S i) :
    Fundamental.SpinStar (basis S) := by
  intro a
  cases a <;> simp [basis,Fundamental.opp,Matrix.star_eq_conjTranspose,hs,
    sub_eq_add_neg]

theorem levelStar_double {Z : Cartesian (Matrix α α ℂ)} (hz : ∀ i, (Z i)ᴴ = Z i) :
    Fundamental.LevelStar (double Z) := by
  intro a
  have ht := spinStar_basis hz a
  simp only [double,level,Pi.add_apply,Pi.smul_apply,star_add,star_smul,star_neg,
    Complex.star_def,conj_I,neg_neg,ht]
  simp only [neg_smul]
  abel

namespace Family
variable {C : Family ι (Matrix α α ℂ)} {m n r : ℕ} {s : Finset ι}

structure Hermitian (C : Family ι (Matrix α α ℂ)) : Prop where
  spin : ∀ x a, (C.S x a)ᴴ = C.S x a
  term : ∀ i a, (C.z i a)ᴴ = C.z i a

theorem Hermitian.compact (hc : C.Hermitian) (c : ι → ℝ) : (C.encoded.vary c).Compact := by
  refine ⟨fun x => spinStar_basis (hc.spin x),?_⟩
  intro i a
  change star ((c i) • double (C.z i) a) = -((c i) • double (C.z i) (Fundamental.opp a))
  rw [star_smul,star_trivial,levelStar_double (hc.term i) a,smul_neg]

theorem test_series (hc : C.Hermitian) (hmn : m ≤ n)
    (hs : ∀ i ∈ s, m ≤ C.lo i ∧ C.hi i ≤ n) (c : ι → ℝ) (ht : C.test m n s c) :
    Fundamental.Solution (basis (Q C.S m n)) (-double (C.Z m n s c))
      (Fundamental.series (basis (Q C.S m n)) (-double (C.Z m n s c))) := by
  have hh := ((C.test_iff _ _ _ _).mp ht).solution (hc.compact c) hmn hs
  rw [Q,basis_sum,Z]
  have he : ∀ X Y : Cartesian (Matrix α α ℂ),
      double (X+Y) = double X + double Y := doubleHom.map_add
  rw [he,double_pairs,double_sum]
  simp only [double_smul]
  exact hh

theorem finite_series (hc : C.Hermitian) (hmn : m ≤ n)
    (hs : ∀ i ∈ s, m ≤ C.lo i ∧ C.hi i ≤ n) (hw : ∀ i ∈ s, C.hi i - C.lo i ≤ r)
    (ht : ∀ a b, m ≤ a → a ≤ b → b ≤ n → b-a ≤ 3*(r-1)+1 →
      ∀ t ⊆ s, (∀ i ∈ t, a ≤ C.lo i ∧ C.hi i ≤ b) → t.card ≤ 3 →
      (∀ k, a < k → k < b → ∃ i ∈ t, C.lo i < k ∧ k < C.hi i) →
      ∀ c : ι → ℝ, (∀ i ∈ t, Sample (c i)) → C.test a b t c)
    (c : ι → ℝ) :
    Fundamental.Solution (basis (Q C.S m n)) (-double (C.Z m n s c))
      (Fundamental.series (basis (Q C.S m n)) (-double (C.Z m n s c))) :=
  test_series hc hmn hs c (C.finite_test hmn hs hw ht c)

end Family
end Kpz.Yangian.Corrected.Cartesian
