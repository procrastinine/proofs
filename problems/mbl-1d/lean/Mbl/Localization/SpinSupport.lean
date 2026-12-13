module

public import Mbl.Localization.Exchange
public import Mbl.Memory.Barrier

/-!
# Locality of products of Jordan–Wigner operators

A single signed lowering operator depends on the entire chain to its
left. In a product of two ladder operators all parity factors outside
the interval between their sites cancel. In particular, the signed
occupation of a wave function supported in an interval is supported
in the same interval in the spin algebra.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator

namespace Spin

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {c i j : I} {r : ℕ}
    {S : Finset I} {g : Relabel (fun _ : I => Bool)}

omit [Fintype I] in
theorem relabel_flip (hg : ∀ k ∈ S, ∀ v, g k v = v) (hi : i ∈ S) (x : Bits I) :
    flip i (relabel g x) = relabel g (flip i x) := by
  funext k
  by_cases h : k = i
  · subst k
    simp [relabel, hg i hi]
  · simp only [flip_other h, relabel]

omit [DecidableEq I] in
theorem parity_prod (p : I → ℤ) (i : I) (x : Bits I) :
    parity p i x = ∏ k, if p k < p i then mark x k else 1 := by
  rw [parity, left, Finset.prod_filter]

/-- Relabeling spins outside the interval has no effect on the product
of the two strings in this two-point operator. -/
theorem parity_pair_fixed (hi : i ∈ window (distance p c) r)
    (hj : j ∈ window (distance p c) r)
    (hg : ∀ k ∈ window (distance p c) r, ∀ v, g k v = v) (x : Bits I) :
    parity p i (relabel g x) * parity p j (relabel g (flip i x)) =
      parity p i x * parity p j (flip i x) := by
  simp only [parity_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ window (distance p c) r
  · simp only [mark, relabel, hg k hk]
  · have hki : k ≠ i := by rintro rfl; exact hk hi
    have he : p k < p i ↔ p k < p j := by
      simp only [mem_window, distance] at hi hj hk
      omega
    have hx : mark (relabel g (flip i x)) k = mark (relabel g x) k := by
      simp only [mark, relabel, flip_other hki]
      rfl
    simp only [he, hx, mark_other hki]
    split <;> simp [mark_sq]

/-- Two arbitrary signed creation or annihilation operations within an
interval give an operator supported in that interval. -/
theorem ladder_pair_onSites (hi : i ∈ window (distance p c) r)
    (hj : j ∈ window (distance p c) r) (b d : Bool) :
    OnSites (window (distance p c) r)
      (ladder p i b * ladder p j d : Op (fun _ : I => Bool)) where
  support x y he := by
    rw [ladder_pair] at he
    split at he
    · next h =>
      intro k hk
      have hki : k ≠ i := by rintro rfl; exact hk hi
      have hkj : k ≠ j := by rintro rfl; exact hk hj
      rw [← h.2.2, flip_other hkj, flip_other hki]
    · exact (he rfl).elim
  fixed g hg x y := by
    have he : relabel g (flip j (flip i x)) = relabel g y ↔ flip j (flip i x) = y :=
      (Equiv.piCongrRight g).injective.eq_iff
    simp only [ladder_pair, relabel_flip hg hi, relabel_flip hg hj, he,
      parity_pair_fixed hi hj hg x]
    simp only [relabel, hg i hi, hg j hj]

omit [DecidableEq I] [Fintype I] in
theorem supported_smul {A : Op (fun _ : I => Bool)} (ha : OnSites S A) (v : ℝ) :
    OnSites S (v • A) where
  support x y he := ha.support x y fun hz => he (by simp [Matrix.smul_apply, hz])
  fixed g hg x y := by simp only [Matrix.smul_apply, ha.fixed g hg]

omit [DecidableEq I] in
theorem supported_one (S : Finset I) : OnSites S (1 : Op (fun _ : I => Bool)) := by
  have he : (1 : Op (fun _ : I => Bool)) = realDiag (fun _ => 1) := by
    simp [realDiag]
  rw [he]
  exact onSites_diagonal (fun _ _ _ => rfl)

/-- A wave function confined to an interval defines a spin observable
in that interval. Normalization is unnecessary for this support statement. -/
theorem wave_onSites (hp : Function.Injective p) {u : I → ℝ}
    (hu : ∀ k, k ∉ window (distance p c) r → u k = 0) :
    OnSites (window (distance p c) r)
      (charge ((fermions hp).wave u) : Op (fun _ : I => Bool)) := by
  have hn : OnSites (window (distance p c) r)
      (occupation ((fermions hp).wave u) : Op (fun _ : I => Bool)) := by
    simp only [occupation, CAR.wave, star_sum, star_smul, star_trivial, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]
    refine onSites_sum _ fun i _ => onSites_sum _ fun j _ => ?_
    by_cases hi : i ∈ window (distance p c) r
    · by_cases hj : j ∈ window (distance p c) r
      · apply supported_smul
        apply supported_smul
        simp only [fermions, star_ladder]
        exact ladder_pair_onSites hj hi _ _
      · simp only [hu j hj, zero_smul, smul_zero]
        exact onSites_zero _
    · simp only [hu i hi, zero_smul]
      exact onSites_zero _
  exact (hn.add hn).sub (supported_one _)

end Spin

end Mbl.Localization
