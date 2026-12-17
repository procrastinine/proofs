import Kpz.Yangian.Local

/-!
# Uniqueness of a bond from the oriented pair

A direct Hilbert--Schmidt argument proves uniqueness for a nonzero
coefficient, without a tensor-square decomposition. Invariance implies
commutation with the split Casimir. If a solution exists, the difference
of two one-site spins belongs to the range of the commutator with that
Casimir. The difference of two solutions must therefore commute with each
spin separately, so irreducibility makes it scalar.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker ComplexOrder

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} (V : Rep G (Fin d))

lemma coupling_herm : (coupling V)ᴴ = coupling V := by
  simp only [coupling, conjTranspose_sum, conjTranspose_kronecker, V.herm]

/-- The site Casimir is scalar, directly by antisymmetry and Schur's lemma. -/
lemma site_casimir : ∃ z : ℂ, (∑ b, V.T b * V.T b) = z • 1 := by
  apply V.irred
  intro a
  symm
  rw [← sub_eq_zero, ← ad_apply, map_sum]
  simp only [ad_mul]
  simp only [ad_apply, V.comm, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib, smul_sum, smul_smul]
  exact antisymm_contraction (G := G) a (fun b c => V.T b * V.T c)

lemma total_casimir :
    ∃ z : ℂ, (∑ b, (V.T b ⊗ₖ (1 : One d) + (1 : One d) ⊗ₖ V.T b) *
      (V.T b ⊗ₖ (1 : One d) + (1 : One d) ⊗ₖ V.T b)) =
      z • 1 + (2 : ℂ) • coupling V := by
  obtain ⟨z, hz⟩ := site_casimir V
  refine ⟨z + z, ?_⟩
  simp only [mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one, Finset.sum_add_distrib]
  rw [← sum_kron, ← kron_sum, hz, smul_kronecker, kronecker_smul, one_kronecker_one,
    add_smul, two_smul, coupling]
  abel

variable {V} {h k : Two d} {σ : ℝ}

theorem Invariant.comm_coupling (hi : Invariant V h) : h * coupling V = coupling V * h := by
  obtain ⟨z, hz⟩ := total_casimir V
  have hz' := congrArg (adM h) hz
  rw [map_sum, map_add, map_smul, map_smul] at hz'
  have hh (a : Fin N) := ad_eq_zero (hi a)
  simp only [ad_mul, hh, zero_mul, mul_zero, add_zero, Finset.sum_const_zero,
    show adM h 1 = 0 by simp [ad_apply], smul_zero, zero_add] at hz'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz'.symm).resolve_left (by norm_num))

theorem Invariant.sub (hi : Invariant V h) (hk : Invariant V k) : Invariant V (h-k) :=
  fun a => by rw [sub_mul, mul_sub, hi a, hk a]

lemma Invariant.difference (hi : Invariant V h) (v : Fin N → ℝ) :
    adM h (V.act v ⊗ₖ 1 - 1 ⊗ₖ V.act v) = (2 : ℂ) • adM h (V.act v ⊗ₖ 1) := by
  have hz := ad_eq_zero (hi.act v)
  rw [map_add] at hz
  rw [map_sub, two_smul, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left hz]

/-- In the convention with the difference of spins, the coefficient doubles. -/
theorem Test.difference {v : Fin N → ℝ} (ht : Test V h σ (V.act v)) :
    adM h (adM (coupling V) (V.act v ⊗ₖ 1 - 1 ⊗ₖ V.act v)) =
      (2 * (σ : ℂ)) • (V.act v ⊗ₖ 1 - 1 ⊗ₖ V.act v) := by
  unfold Test at ht
  rw [(coupling_invariant V).difference, map_smul, ht, smul_smul]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X A B : Matrix ι ι ℂ}

/-- The range of the commutator with a Hermitian matrix is disjoint from
its kernel. -/
lemma ad_range_kernel (hX : Xᴴ = X) (hA : adM X A = 0)
    (hB : adM X B = A) : A = 0 := by
  rw [ad_apply] at hA
  have hcomm := congrArg Matrix.conjTranspose (sub_eq_zero.mp hA)
  rw [conjTranspose_mul, conjTranspose_mul, hX] at hcomm
  rw [← trace_conjTranspose_mul_self_eq_zero_iff]
  calc
    trace (Aᴴ * A) = trace (Aᴴ * adM X B) := by rw [hB]
    _ = 0 := by
      rw [ad_apply, mul_sub, trace_sub, ← mul_assoc, hcomm, mul_assoc,
        trace_mul_comm X, mul_assoc, sub_self]

lemma ad_vanish (hX : Xᴴ = X) (hk : A * X = X * A) (hh : B * X = X * B)
    (Z : Matrix ι ι ℂ) {α : ℂ} (hα : α ≠ 0)
    (hc : adM B (adM X Z) = α • Z) (hz : adM A (adM X Z) = 0) :
    adM A Z = 0 := by
  apply ad_range_kernel hX (by rw [← ad_comm hk]; exact hz) (B := α⁻¹ • adM A (adM B Z))
  rw [map_smul, ← ad_comm hk, ← ad_comm hh, hc, map_smul, inv_smul_smul₀ hα]

end Matrix

/-- Commuting with both copies of the Lie algebra forces a scalar matrix. -/
theorem Invariant.scalar_of_left (hi : Invariant V h)
    (hl : ∀ a, adM h (V.T a ⊗ₖ 1) = 0) : ∃ z : ℂ, h = z • 1 := by
  have hr (a : Fin N) : h * (1 ⊗ₖ V.T a) = (1 ⊗ₖ V.T a) * h := by
    have hh := ad_eq_zero (hi a)
    rw [map_add, hl, zero_add] at hh
    exact sub_eq_zero.mp hh
  have hb (i j : Fin d) : ∃ z : ℂ,
      (Matrix.of fun x y => h (i, x) (j, y)) = z • 1 := by
    apply V.irred
    intro a
    ext x y
    have ht := congrFun (congrFun (hr a) (i,x)) (j,y)
    rw [mul_onekron_apply, onekron_mul_apply] at ht
    simpa [Matrix.mul_apply] using ht
  choose f hf using hb
  have he : h = Matrix.of f ⊗ₖ (1 : One d) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    exact congrFun (congrFun (hf i j) x) y
  obtain ⟨z, hz⟩ := V.irred (Matrix.of f) (by
    intro a
    have hcomm := hl a
    rw [ad_apply, he, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one] at hcomm
    ext i j
    have hh := congrFun (congrFun (sub_eq_zero.mp hcomm) (i,i)) (j,i)
    simpa [kronecker_apply] using hh)
  exact ⟨z, by rw [he, hz, smul_kronecker, one_kronecker_one]⟩

/-- If the local equation has a solution with nonzero coefficient, the
joint commutant of the simultaneous Lie algebra and the oriented pairs
is scalar. -/
theorem Test.joint_commutant (hi : Invariant V h) {y : Fin N → ℝ} (hy : y ≠ 0)
    (hσ : σ ≠ 0) (ht : Test V h σ (V.act y)) (hk : Invariant V k)
    (hc : ∀ a, adM k (adM (coupling V) (V.T a ⊗ₖ 1)) = 0) : ∃ z : ℂ, k = z • 1 := by
  apply hk.scalar_of_left
  intro a
  let v : Fin N → ℝ := Pi.single a 1
  have hv : V.act v = V.T a := V.act_single a
  have hz : adM k (adM (coupling V) (V.act v ⊗ₖ 1 - 1 ⊗ₖ V.act v)) = 0 := by
    rw [(coupling_invariant V).difference, map_smul, hv, hc, smul_zero]
  have hα : 2 * (σ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hσ)
  have hh := ad_vanish (coupling_herm V) hk.comm_coupling hi.comm_coupling _ hα
    (ht.all hi hy v).difference hz
  rw [hk.difference, hv] at hh
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

/-- At fixed nonzero coefficient the bond is unique up to an additive
scalar. The two test directions can be different. -/
theorem Test.unique (hi : Invariant V h) (hk : Invariant V k)
    {y v : Fin N → ℝ} (hy : y ≠ 0) (hv : v ≠ 0)
    (hσ : σ ≠ 0) (ht : Test V h σ (V.act y)) (hu : Test V k σ (V.act v)) :
    ∃ z : ℂ, h - k = z • 1 := by
  apply ht.joint_commutant hi hy hσ (hi.sub hk)
  intro a
  have hh := ht.all hi hy (Pi.single a 1)
  have hh' := hu.all hk hv (Pi.single a 1)
  rw [V.act_single] at hh hh'
  have ha : ∀ B : Two d, adM (h-k) B = adM h B - adM k B := by
    intro B
    simp only [ad_apply, sub_mul, mul_sub]
    abel
  unfold Test at hh hh'
  rw [ha, hh, hh', sub_self]

end Kpz.Yangian
