import Kpz.LaxFamily.OneSite

/-!
# A local equation for the ordered spin charge

Work in the represented compact Lie algebra of `Kpz.LaxFamily`. On a pair
of sites we test the double commutator with the invariant coupling. In an
invariant interaction one nonzero direction suffices. The interaction need
not be assumed symmetric under interchange of the sites.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

abbrev One (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Two (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

variable {N d : ℕ} {G : LieAlg N} (V : Rep G (Fin d))

/-- The invariant coupling of two copies of the spin. -/
def coupling : Two d := ∑ a, V.T a ⊗ₖ V.T a

/-- Invariance with respect to the simultaneous action on the two sites. -/
def Invariant (h : Two d) : Prop :=
  ∀ a, h * (V.T a ⊗ₖ 1 + 1 ⊗ₖ V.T a) = (V.T a ⊗ₖ 1 + 1 ⊗ₖ V.T a) * h

/-- The equation tested on a single direction in Theorem 1.1. -/
def Test (h : Two d) (σ : ℝ) (q : One d) : Prop :=
  adM h (adM (coupling V) (q ⊗ₖ 1)) = (σ : ℂ) • (q ⊗ₖ 1 - 1 ⊗ₖ q)

section Ad

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ad_apply (x y : Matrix ι ι ℂ) : adM x y = x * y - y * x := rfl

lemma ad_mul (x y z : Matrix ι ι ℂ) :
    adM x (y * z) = adM x y * z + y * adM x z := by
  simp only [ad_apply]
  noncomm_ring

lemma ad_comm {x y : Matrix ι ι ℂ} (h : x * y = y * x) (z : Matrix ι ι ℂ) :
    adM x (adM y z) = adM y (adM x z) := by
  have hc : adM x (adM y z) = adM y (adM x z) + adM (adM x y) z := by
    simp only [ad_apply]
    noncomm_ring
  rw [hc, show adM x y = 0 from sub_eq_zero.mpr h]
  simp [ad_apply]

lemma ad_eq_zero {x y : Matrix ι ι ℂ} (h : x * y = y * x) : adM x y = 0 :=
  sub_eq_zero.mpr h

end Ad

lemma ad_left (t q : One d) :
    adM (t ⊗ₖ 1 + 1 ⊗ₖ t : Two d) (q ⊗ₖ 1) = (adM t q) ⊗ₖ 1 := by
  simp only [ad_apply, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, sub_kron]
  abel

lemma ad_right (t q : One d) :
    adM (t ⊗ₖ 1 + 1 ⊗ₖ t : Two d) (1 ⊗ₖ q) = 1 ⊗ₖ (adM t q) := by
  simp only [ad_apply, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, kron_sub]
  abel

lemma ad_kron (t p q : One d) :
    adM (t ⊗ₖ 1 + 1 ⊗ₖ t : Two d) (p ⊗ₖ q) = adM t p ⊗ₖ q + p ⊗ₖ adM t q := by
  simp only [ad_apply, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one,
    kron_sub, sub_kron]
  abel

lemma antisymm_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Fin N) (A : Fin N → Fin N → Matrix ι ι ℂ) :
    (∑ b, ∑ c, (Complex.I * (G.f a b c : ℂ)) • A c b)
      + (∑ b, ∑ c, (Complex.I * (G.f a b c : ℂ)) • A b c) = 0 := by
  rw [← eq_neg_iff_add_eq_zero, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [G.f_anti23 a c b, Complex.ofReal_neg, mul_neg, neg_smul]

theorem coupling_invariant : Invariant V (coupling V) := by
  intro a
  symm
  rw [← sub_eq_zero, ← ad_apply]
  unfold coupling
  simp only [map_sum, ad_kron]
  simp only [ad_apply, V.comm, smul_kronecker, kronecker_smul,
    sum_kron, kron_sum, smul_sum, smul_smul, Finset.sum_add_distrib]
  exact antisymm_contraction (G := G) a (fun b c => V.T b ⊗ₖ V.T c)

variable {V} {h : Two d} {σ : ℝ} {q : One d}

theorem Invariant.act (hinv : Invariant V h) (v : Fin N → ℝ) :
    h * (V.act v ⊗ₖ 1 + 1 ⊗ₖ V.act v) = (V.act v ⊗ₖ 1 + 1 ⊗ₖ V.act v) * h := by
  unfold Rep.act
  rw [sum_kron, kron_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [smul_kronecker, kronecker_smul, ← smul_add, mul_smul_comm, smul_mul_assoc, hinv a]

lemma Test.smul (ht : Test V h σ q) (z : ℂ) : Test V h σ (z • q) := by
  unfold Test at ht ⊢
  rw [smul_kronecker, kronecker_smul, map_smul, map_smul, ht, ← smul_sub, smul_comm]

lemma Test.add {q' : One d} (ht : Test V h σ q) (hu : Test V h σ q') :
    Test V h σ (q + q') := by
  unfold Test at *
  rw [add_kronecker, kronecker_add, map_add, map_add, ht, hu, ← smul_add]
  congr 1
  abel

lemma Test.ad (ht : Test V h σ q) (hinv : Invariant V h) (a : Fin N) :
    Test V h σ (adM (V.T a) q) := by
  unfold Test at *
  rw [← ad_left, ← ad_right, ← ad_comm (coupling_invariant V a).symm,
    ← ad_comm (hinv a).symm, ht, map_smul, map_sub]

/-- Simplicity propagates the same coefficient from one direction to all
directions. This needs no spectral hypothesis on the two-site coupling. -/
theorem Test.all (hinv : Invariant V h) {y : Fin N → ℝ} (hy : y ≠ 0)
    (ht : Test V h σ (V.act y)) (v : Fin N → ℝ) : Test V h σ (V.act v) := by
  let S : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {v | Test V h σ (V.act v)}
      add_mem' := fun {a b} ha hb => by
        change Test V h σ (V.act (a + b))
        rw [V.act_add]
        exact Test.add ha hb
      zero_mem' := by simp [Test, V.act_zero]
      smul_mem' := fun r a ha => by
        change Test V h σ (V.act (r • a))
        rw [V.act_smul]
        exact Test.smul ha _ }
  have hstab : ∀ a, ∀ w ∈ S, (fun e => ∑ c, G.f a c e * w c) ∈ S := by
    intro a w hw
    change Test V h σ (V.act w) at hw
    have H := (hw.ad hinv a).smul (-Complex.I)
    rw [ad_apply, V.comm_act, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at H
    exact H
  have htop : S = ⊤ := (G.simple S hstab).resolve_left (fun hbot => hy (by
    have hmem : y ∈ S := ht
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem))
  exact (show v ∈ S by rw [htop]; exact Submodule.mem_top)

end Kpz.Yangian
