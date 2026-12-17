import Kpz.Yangian.MovingPairs
import Kpz.Yangian.Tracial

/-!
# A fixed spin direction in the two-site trace

The commutator with the sum of the two spins has zero pairing with
an invariant operator. Applying this twice expresses the trace for a
given spin direction as a double commutator with the spin difference.
This identity uses the adjoint Casimir, with no isotropy assumption
on the trace pairing.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace SpinTrace

variable {U : Two d} {q : One d}

lemma move (h : OnSite U q) (A B : One d) :
    ntr ((adM q A ⊗ₖ B) * U) = -ntr ((A ⊗ₖ adM q B) * U) := by
  have hz := ntr_ad (total q) (A ⊗ₖ B) U
  rw [ad_eq_zero (Eq.symm h), mul_zero, ntr_zero, neg_zero] at hz
  have e : adM (total q) (A ⊗ₖ B) =
      adM q A ⊗ₖ B + A ⊗ₖ adM q B := by
    rw [← ad_first_kron, ← ad_second_kron, total_apply, ad_apply, ad_apply, ad_apply,
      add_mul, mul_add]
    abel
  rw [e, add_mul, ntr_add] at hz
  exact eq_neg_of_add_eq_zero_left hz

lemma shift_twice (h : OnSite U q) {A : One d} (ha : OnSite U A) :
    ntr ((adM q (adM q A) ⊗ₖ A) * U) = ntr ((q ⊗ₖ adM A (adM A q)) * U) := by
  rw [move h, ← neg_eq_iff_eq_neg.mpr (move ha q (adM A q)), ad_skew q A]
  have en (B : One d) : (-B) ⊗ₖ (-B) = B ⊗ₖ B := by
    ext
    simp
  rw [en]

lemma contrast_ad (h : OnSite U q) :
    adM (contrast q) U = (2 : ℂ) • adM (q ⊗ₖ (1 : One d)) U := by
  have e := ad_eq_zero (Eq.symm h)
  rw [total_apply, ad_apply, add_mul, mul_add] at e
  rw [contrast_apply, ad_apply, ad_apply, sub_mul, mul_sub, two_smul]
  linear_combination (norm := abel) -e

lemma casimir (hi : Invariant V U) (v : Fin N → ℝ) :
    ntr (adM (contrast (V.act v)) (adM (contrast (V.act v)) (coupling V)) * U) =
      4 * (G.Cadj : ℂ) * ntr ((V.act v ⊗ₖ V.act v) * U) := by
  let q := V.act v
  have hu : OnSite U q := hi.onSite_lc (fun a => v a)
  have hx : OnSite (coupling V) q :=
    (coupling_invariant V).onSite_lc (fun a => v a)
  rw [ntr_ad, contrast_ad hx, contrast_ad hu, smul_mul_assoc, mul_smul_comm,
    ntr_smul, ntr_smul, ← neg_neg (ntr (adM _ _ * _)), ← ntr_ad]
  have ha : (∑ a, adM (V.T a) (adM (V.T a) q)) = (G.Cadj : ℂ) • q := V.cas_act v
  simp only [coupling, map_sum, ad_first_kron, Finset.sum_mul, ntr_sum,
    shift_twice hu (hi.onSite _)]
  rw [← ntr_sum, ← Finset.sum_mul, ← kron_sum, ha, kronecker_smul, smul_mul_assoc,
    ntr_smul]
  unfold q
  ring

end SpinTrace
end Kpz.Yangian
