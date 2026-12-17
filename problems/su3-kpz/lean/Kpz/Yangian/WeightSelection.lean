import Kpz.Yangian.SectorStrength
import Kpz.Yangian.RootSpectrum

/-!
# Spin selection in a tensor product of irreducible representations

A spin edge between highest-weight summands changes the highest
weight by a root or by zero. This follows directly from covariance.
A component of maximal height which acts on a source highest vector
produces a highest vector of the target. Its weight gives the rule.
Neither multiplicity freeness nor a decomposition of the adjoint
tensor product is needed.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : Rep G κ}
  {J : Type*} [Fintype J] (S : PairSpectrum V B J)

/-- Simultaneous action of a Lie generator on both sites. -/
def joint (L : One d) (M : Mat κ) : PairM (Fin d) κ := L ⊗ₖ 1 + 1 ⊗ₖ M

lemma joint_inv (j : J) {L : One d} {M : Mat κ}
    (h : ∃ z, V.lc z = L ∧ B.lc z = M) :
    Commute (S.P j) (joint L M) := by
  obtain ⟨z,rfl,rfl⟩ := h
  show _ * _ = _ * _
  rw [joint, V.lc_apply, B.lc_apply, sum_kron, kron_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_kronecker, kronecker_smul, ← smul_add, mul_smul_comm, smul_mul_assoc]
  exact congrArg (fun X => z a • X) (S.inv j a).eq

def signal (j : J) (X : PairM (Fin d) κ) : One d →ₗ[ℂ] PairM (Fin d) κ where
  toFun Y := S.P j * (Y ⊗ₖ 1) * X
  map_add' Y Z := by rw [add_kronecker, mul_add, add_mul]
  map_smul' c Y := by rw [smul_kronecker, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

lemma signal_apply (j : J) (X : PairM (Fin d) κ) (Y : One d) :
    S.signal j X Y = S.P j * (Y ⊗ₖ 1) * X := rfl

lemma target (j : J) (X : PairM (Fin d) κ) (Y : One d) :
    S.P j * S.signal j X Y = S.signal j X Y := by
  simp only [signal_apply, ← mul_assoc, S.idem]

lemma signal_action (j : J) (X : PairM (Fin d) κ) (Y : One d)
    {L : One d} {M : Mat κ} (h : ∃ z, V.lc z = L ∧ B.lc z = M) :
    joint L M * S.signal j X Y =
      S.signal j X (adM L Y) + S.signal j (joint L M * X) Y := by
  have he : joint L M * (Y ⊗ₖ 1) = (adM L Y ⊗ₖ 1) + (Y ⊗ₖ 1) * joint L M := by
    simp only [joint, ad_apply, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one,
      sub_kron]
    abel
  rw [signal_apply, signal_apply, signal_apply, ← mul_assoc, ← mul_assoc,
    ← (S.joint_inv j h).eq, mul_assoc (S.P j), he, mul_add, add_mul, mul_assoc,
    mul_assoc, mul_assoc, mul_assoc]

variable {I P : Type*} [Fintype I] [Fintype P] (R : RootBasis V I P)

/-- Highest-weight decomposition for the joint action. Matrices
of vectors allow the choice of a single nonzero highest column. -/
structure HighestSectors (R : RootBasis V I P) (H : I → Mat κ)
    (E : P → Mat κ) (wt : J → I → ℝ) : Prop where
  irreducible : S.Irreducible
  cartan : ∀ a, ∃ z, V.lc z = R.H a ∧ B.lc z = H a
  positive : ∀ i, ∃ z, V.lc z = R.E i ∧ B.lc z = E i
  source : ∀ k, ∃ X : PairM (Fin d) κ, X ≠ 0 ∧ S.P k * X = X ∧
    ∀ i, joint (R.E i) (E i) * X = 0
  weight : ∀ j X, S.P j * X = X → (∀ i, joint (R.E i) (E i) * X = 0) →
    ∀ a, joint (R.H a) (H a) * X = (wt j a : ℂ) • X

variable {S R} {H : I → Mat κ} {E : P → Mat κ} {wt : J → I → ℝ}

/-- Some Lie generator of the weight difference takes a highest vector
to a nonzero highest vector after projection to the neighboring sector. -/
theorem HighestSectors.signal_highest (D : S.HighestSectors R H E wt)
    (hV : V.cT ≠ 0) {u : I → ℝ} (hu : ∀ i, 0 < R.values u i)
    {j k : J} (e : S.graph.Adj j k) :
    ∃ X Y, S.P k * X = X ∧ (∀ i, joint (R.E i) (E i) * X = 0) ∧
      Y ∈ lieImage V ∧ R.AdjointWeight Y (wt j - wt k) ∧ S.signal j X Y ≠ 0 ∧
      ∀ i, joint (R.E i) (E i) * S.signal j X Y = 0 := by
  obtain ⟨X,hx,hk,he⟩ := D.source k
  obtain ⟨b,hb⟩ := S.transition_on_vector D.irreducible e hk hx
  obtain ⟨ν,Y,hν,hw,hn,hmax⟩ := R.maximal_component_in (S.signal j X) hV hb hu
  have hy (i : P) : joint (R.E i) (E i) * S.signal j X Y = 0 := by
    rw [S.signal_action j X Y (D.positive i), hmax, he, signal_apply, mul_zero, add_zero]
  have hi : wt j - wt k = ν := by
    ext a
    have hc := D.weight j _ (S.target j X Y) hy a
    rw [S.signal_action j X Y (D.cartan a), hw a, map_smul, D.weight k X hk he a,
      signal_apply, signal_apply, mul_smul_comm, ← add_smul, ← sub_eq_zero,
      ← sub_smul] at hc
    have h := sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hn)
    rw [← Complex.ofReal_add, Complex.ofReal_inj] at h
    rw [Pi.sub_apply, sub_eq_iff_eq_add]
    exact h.symm
  rw [hi]
  exact ⟨X,Y,hk,he,hν,hw,hn,hy⟩

/-- The highest weights at the ends of a spin edge differ by a
root or agree. -/
theorem HighestSectors.selection (D : S.HighestSectors R H E wt)
    (hV : V.cT ≠ 0) {u : I → ℝ} (hu : ∀ i, 0 < R.values u i)
    {j k : J} (e : S.graph.Adj j k) : R.rootOrZero (wt j - wt k) := by
  obtain ⟨X,Y,_,_,hY,hw,hn,_⟩ := D.signal_highest hV hu e
  exact hw.mem hV hY (fun h => hn (h ▸ map_zero _))

theorem HighestSectors.length_bound (D : S.HighestSectors R H E wt)
    (hV : V.cT ≠ 0) {u : I → ℝ} (hu : ∀ i, 0 < R.values u i)
    (hl : ∀ i, R.rootWeight i ⬝ᵥ R.rootWeight i ≤ 2)
    {j k : J} (e : S.graph.Adj j k) : (wt j - wt k) ⬝ᵥ (wt j - wt k) ≤ 2 := by
  rcases D.selection hV hu e with h | ⟨i,h⟩ | ⟨i,h⟩
  · rw [h, zero_dotProduct]
    norm_num
  · rw [h]
    exact hl i
  · rw [h, neg_dotProduct, dotProduct_neg, neg_neg]
    exact hl i

end Kpz.Yangian.PairSpectrum
