import Kpz.Yangian.YangBaxter

/-!
# Pair decompositions on possibly different spins

For a pair of irreducible site representations, consider an orthogonal
decomposition by invariant subspaces on which the coupling is scalar.
The edge graph of the spin differences is connected. A spectral sum
intertwines the ordered spins exactly when its labels satisfy the
edge relation, including at rapidity zero when the edge gaps are nonzero.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A : Rep G ι} {B : Rep G κ}

/-- A resolution of the two-site coupling by invariant projections. -/
structure PairSpectrum (A : Rep G ι) (B : Rep G κ) (J : Type*) [Fintype J] where
  P : J → PairM ι κ
  x : J → ℝ
  complete : ∑ j, P j = 1
  nonzero : ∀ j, P j ≠ 0
  herm : ∀ j, (P j)ᴴ = P j
  idem : ∀ j, P j * P j = P j
  orth : ∀ j k, j ≠ k → P j * P k = 0
  inv : ∀ j a, Commute (P j) (siteL A a + siteR B a)
  eig : ∀ j, pairX A B * P j = (x j : ℂ) • P j

namespace PairSpectrum

variable {J : Type*} [Fintype J] (S : PairSpectrum A B J)

lemma eig_left (j : J) : S.P j * pairX A B = (S.x j : ℂ) • S.P j := by
  have hh : (pairX A B)ᴴ = pairX A B := by
    simp only [pairX, conjTranspose_sum, conjTranspose_kronecker, A.herm, B.herm]
  simpa only [conjTranspose_mul, hh, S.herm, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal] using congrArg Matrix.conjTranspose (S.eig j)

/-- Diagonal blocks of the spin difference need not vanish for unequal sites. -/
def graph : SimpleGraph J where
  Adj j k := j ≠ k ∧ ∃ a, S.P j * pairY A B a * S.P k ≠ 0
  symm := by
    constructor
    rintro j k ⟨hne,a,ha⟩
    refine ⟨hne.symm,a, fun he => ha ?_⟩
    have hh : (pairY A B a)ᴴ = pairY A B a := by
      simp only [pairY, siteL, siteR, conjTranspose_sub, conjTranspose_kronecker, A.herm,
        B.herm, conjTranspose_one]
    simpa only [conjTranspose_mul, conjTranspose_zero, S.herm, hh, mul_assoc] using
      congrArg Matrix.conjTranspose he
  loopless := by
    constructor
    exact fun _ he => he.1 rfl

/-- Functional calculus in the chosen decomposition. -/
def op (z : J → ℂ) : PairM ι κ := ∑ j, z j • S.P j

lemma op_const (z : ℂ) : S.op (fun _ => z) = z • 1 := by
  rw [op, ← Finset.smul_sum, S.complete]

lemma op_star (z : J → ℂ) : (S.op z)ᴴ = S.op (fun j => star (z j)) := by
  simp only [op, conjTranspose_sum, conjTranspose_smul, S.herm]

lemma op_right (z : J → ℂ) (j : J) : S.op z * S.P j = z j • S.P j := by
  classical
  rw [op, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, S.idem]
  · intro i _ hi
    rw [smul_mul_assoc, S.orth i j hi, smul_zero]
  · simp

lemma op_left (z : J → ℂ) (j : J) : S.P j * S.op z = z j • S.P j := by
  classical
  rw [op, Finset.mul_sum, Finset.sum_eq_single j, mul_smul_comm, S.idem]
  · intro i _ hi
    rw [mul_smul_comm, S.orth j i hi.symm, smul_zero]
  · simp

theorem op_mul (z w : J → ℂ) : S.op z * S.op w = S.op (fun j => z j * w j) := by
  rw [op, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, S.op_left, smul_smul]

theorem op_inv (z : J → ℂ) (a : Fin N) : Commute (S.op z) (siteL A a + siteR B a) := by
  show _ * _ = _ * _
  rw [op, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (S.inv j a).eq]

lemma op_continuous {z : ℝ → J → ℂ} (hz : ∀ j, Continuous (fun u => z u j)) :
    Continuous (fun u => S.op (z u)) := by
  unfold op
  exact continuous_finsetSum _ fun j _ => (hz j).smul continuous_const

theorem op_unitary {z : J → ℂ} (hz : ∀ j, star (z j) * z j = 1) :
    (S.op z)ᴴ * S.op z = 1 ∧ S.op z * (S.op z)ᴴ = 1 := by
  have hz' (j : J) : z j * star (z j) = 1 := by rw [mul_comm, hz]
  rw [S.op_star, S.op_mul, S.op_mul]
  simp only [hz, hz', S.op_const, one_smul, and_self]

theorem blocks_ext {M L : PairM ι κ}
    (he : ∀ j k, S.P j * M * S.P k = S.P j * L * S.P k) : M = L := by
  calc
    M = (∑ j, S.P j) * M * (∑ k, S.P k) := by rw [S.complete, one_mul, mul_one]
    _ = (∑ j, S.P j) * L * (∑ k, S.P k) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => he j k
    _ = L := by rw [S.complete, one_mul, mul_one]

theorem edge_const [Nonempty ι] {z : J → ℂ}
    (hh : ∀ ⦃j k⦄, S.graph.Adj j k → z j = z k) :
    ∀ j k, z j = z k := by
  have hs (a : Fin N) : adM (S.op z) (siteL A a + siteR B a) = 0 :=
    ad_eq_zero (S.op_inv z a).eq
  have hd (a : Fin N) : adM (S.op z) (siteL A a - siteR B a) = 0 := by
    apply S.blocks_ext
    intro j k
    rw [← pairY, ad_apply, sandwich_comm (S.op_left z j) (S.op_right z k), mul_zero, zero_mul]
    by_cases he : S.P j * pairY A B a * S.P k = 0
    · rw [he, smul_zero]
    have heq : z j = z k := by
      by_cases hj : j = k
      · rw [hj]
      exact hh ⟨hj,a,he⟩
    rw [heq, sub_self, zero_smul]
  simp only [map_add] at hs
  simp only [map_sub] at hd
  have hl (a : Fin N) : adM (S.op z) (siteL A a) = 0 := by
    have h := hs a
    rw [← sub_eq_zero.mp (hd a), ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hr (a : Fin N) : adM (S.op z) (siteR B a) = 0 := (sub_eq_zero.mp (hd a)).symm.trans (hl a)
  obtain ⟨c,hc⟩ := pair_commutant A B (S.op z) (fun a => sub_eq_zero.mp (hl a))
    (fun a => sub_eq_zero.mp (hr a))
  have he (j : J) : c = z j := by
    have h := S.op_right z j
    rw [hc, smul_mul_assoc, one_mul] at h
    exact (smul_left_injective ℂ (S.nonzero j)) h
  exact fun j k => (he j).symm.trans (he k)

theorem preconnected [Nonempty ι] : S.graph.Preconnected := by
  classical
  intro j k
  let z : J → ℂ := fun x => if S.graph.Reachable j x then 1 else 0
  have hc : ∀ ⦃x y⦄, S.graph.Adj x y → z x = z y := by
    intro x y e
    have he : S.graph.Reachable j x ↔ S.graph.Reachable j y :=
      ⟨fun h => h.trans e.reachable, fun h => h.trans e.symm.reachable⟩
    simp only [z, he]
  by_contra h
  have hh := S.edge_const hc j k
  simp [z, h] at hh

include S in
theorem nonempty [Nonempty ι] [Nonempty κ] : Nonempty J := by
  by_contra! h
  have hs := S.complete
  simp at hs

/-- Connectivity of the graph, also for different spins. -/
theorem connected [Nonempty ι] [Nonempty κ] : S.graph.Connected := by
  have := S.nonempty
  exact ⟨S.preconnected⟩

/-- The ratio equation after clearing the two denominators. This form
is meaningful without nonvanishing assumptions. -/
def Ratio (u : ℝ) (z : J → ℂ) : Prop :=
  ∀ ⦃j k⦄, S.graph.Adj j k →
    z j * ((u : ℂ) - Complex.I / 2 * ((S.x j : ℂ) - S.x k)) =
    z k * ((u : ℂ) + Complex.I / 2 * ((S.x j : ℂ) - S.x k))

lemma gate_block (z : J → ℂ) (u : ℝ) (a : Fin N) (j k : J) :
    S.P j * (S.op z * ((u : ℂ) • pairY A B a -
      (Complex.I / 2) • adM (pairX A B) (pairY A B a))) * S.P k =
    S.P j * (((u : ℂ) • pairY A B a +
      (Complex.I / 2) • adM (pairX A B) (pairY A B a)) * S.op z) * S.P k ↔
      (z j * ((u : ℂ) - Complex.I / 2 * ((S.x j : ℂ) - S.x k))) •
        (S.P j * pairY A B a * S.P k) =
      (z k * ((u : ℂ) + Complex.I / 2 * ((S.x j : ℂ) - S.x k))) •
        (S.P j * pairY A B a * S.P k) := by
  rw [← mul_assoc (S.P j) (S.op z), S.op_left,
    ← mul_assoc (S.P j) _ (S.op z), mul_assoc _ (S.op z) (S.P k), S.op_right]
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, add_mul, sub_mul]
  rw [ad_apply, sandwich_comm (S.eig_left j) (S.eig k)]
  simp only [sub_smul, add_smul, mul_smul, smul_add, smul_sub]

/-- Pair intertwiners are exactly the solutions of the graph equations
among spectral sums. -/
theorem gate_iff {z : J → ℂ} {u : ℝ} :
    GateAt A B u (S.op z) ↔ S.Ratio u z := by
  constructor
  · rintro hg j k ⟨_,a,he⟩
    apply smul_left_injective ℂ he
    exact (S.gate_block z u a j k).mp (by rw [hg.intertwine a])
  · intro hr
    refine ⟨S.op_inv z, fun a => ?_⟩
    apply S.blocks_ext
    intro j k
    apply (S.gate_block z u a j k).mpr
    by_cases hj : j = k
    · simp [hj]
    by_cases he : S.P j * pairY A B a * S.P k = 0
    · rw [he, smul_zero, smul_zero]
    rw [hr (show S.graph.Adj j k from ⟨hj,a,he⟩)]

/-- Continuous labels satisfying the local ratio rule give the
Yang--Baxter equation for any triple of pair spectra, including when
the graphs have cycles. -/
theorem yang_baxter [Nonempty ι] [Nonempty κ]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    {C : Rep G ρ} {K H : Type*} [Fintype K] [Fintype H]
    (U : PairSpectrum A C K) (V : PairSpectrum B C H)
    {l : ℝ → J → ℂ} {r : ℝ → K → ℂ} {t : ℝ → H → ℂ}
    (cl : ∀ j, Continuous (fun u => l u j)) (cr : ∀ j, Continuous (fun u => r u j))
    (ct : ∀ j, Continuous (fun u => t u j))
    (hl : ∀ u, S.Ratio u (l u)) (hr : ∀ u, U.Ratio u (r u)) (ht : ∀ u, V.Ratio u (t u))
    (u v w : ℝ) :
    emb12 (S.op (l (u-v))) * emb13 (U.op (r (u-w))) * emb23 (V.op (t (v-w))) =
    emb23 (V.op (t (v-w))) * emb13 (U.op (r (u-w))) * emb12 (S.op (l (u-v))) :=
  Kpz.Yangian.yang_baxter (S.op_continuous cl) (U.op_continuous cr) (V.op_continuous ct)
    (fun a => S.gate_iff.mpr (hl a)) (fun a => U.gate_iff.mpr (hr a))
    (fun a => V.gate_iff.mpr (ht a)) u v w

end PairSpectrum

end Kpz.Yangian
