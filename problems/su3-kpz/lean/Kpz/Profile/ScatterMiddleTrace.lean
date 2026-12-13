import Kpz.Profile.ScatterPartialCharge

/-!
# Independence for a middle two-register test

For two disjoint invariant operators, tracing out their outer
registers gives scalar operators on the two remaining registers.
Their product therefore factors against every test on the middle
pair, even when that test is entangled.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Rows.Gate
open scoped Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

open Braid

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

lemma tau_product (X : Mat ι) (Y : Mat κ) :
    tauA (auxHom ι κ X * siteHom ι κ Y) = tauA X * tauA Y := by
  rw [tauA,tauA,tauA,trace_aux_mul_site,Fintype.card_prod,Nat.cast_mul,mul_inv]
  ring

lemma tau_aux (X : Mat ι) : tauA (auxHom ι κ X) = tauA X := by
  simpa only [map_one,Matrix.mul_one,tauA_one,mul_one] using
    tau_product X (1 : Mat κ)

lemma tau_site (X : Mat κ) : tauA (siteHom ι κ X) = tauA X := by
  simpa only [map_one,Matrix.one_mul,tauA_one,one_mul] using
    tau_product (1 : Mat ι) X

lemma tau_square (A : Mat ι) : tauA (Aᴴ*A) = ((normalizedHS A ^ 2:ℝ):ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,normalizedHS_sq]
  rw [Complex.ofReal_im]
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def,tauA,star_mul',star_inv₀,star_natCast,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose]

lemma tensor_induction {P : Mat (ι × κ) → Prop} (h₀ : P 0)
    (hadd : ∀ A B, P A → P B → P (A+B))
    (hprod : ∀ (A : Mat ι) (B : Mat κ), P (auxHom ι κ A * siteHom ι κ B))
    (X : Mat (ι × κ)) : P X := by
  induction X using Matrix.induction_on' with
  | h_zero => exact h₀
  | h_add A B hA hB => exact hadd A B hA hB
  | h_std_basis i j c =>
    simpa only [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      single_kronecker_single,mul_one] using
      hprod (Matrix.single i.1 j.1 c) (Matrix.single i.2 j.2 1)

namespace RectangleModule.Simultaneous

variable {d a s : ℕ} [NeZero d] {R : RectangleModule ι d a s}
  {M N : Mat (ι × ι)}

lemma one (R : RectangleModule ι d a s) : R.Simultaneous 1 := fun _ => Commute.one_left _

lemma middle_test (h : R.Simultaneous M) (g : R.Simultaneous N) (X : Mat (ι × ι)) :
    tauA (middle ι X * (front ι M * back ι N)) = tauA X * (tauA M * tauA N) := by
  revert X
  apply tensor_induction
  · simp [tauA]
  · intro A B hA hB
    rw [map_add,Matrix.add_mul,tauA_add,hA,hB,tauA_add,add_mul]
  intro A B
  rw [map_mul,second_slot,third_slot,Matrix.mul_assoc,
    ← Matrix.mul_assoc (back _ _),← aux_site_comm,Matrix.mul_assoc (front _ M),
    ← Matrix.mul_assoc,← map_mul,← map_mul,tau_product,tau_product,h.site_test,g.aux_test]
  ring

lemma middle_front (h : R.Simultaneous M) (X : Mat (ι × ι)) :
    tauA (middle ι X * front ι M) = tauA X * tauA M := by
  simpa only [map_one,Matrix.mul_one,tauA_one,mul_one] using h.middle_test (one R) X

lemma middle_back (h : R.Simultaneous M) (X : Mat (ι × ι)) :
    tauA (middle ι X * back ι M) = tauA X * tauA M := by
  simpa only [map_one,Matrix.one_mul,tauA_one,one_mul] using (one R).middle_test h X

end RectangleModule.Simultaneous

end Kpz.Profile.Scatter
