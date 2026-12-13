module

public import Mbl.Probability.Spacing
public import Mbl.Memory.Bounds
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# From a labelled diagonalization to physical levels and derivatives

A unitary diagonalization gives all levels with multiplicity. The
determinant of the change of basis identifies a permutation matching
the labelled and ordered lists. At a simple spectrum, continuity of the
labels at a single point suffices to make the same permutation work
nearby. Thus derivatives computed in a labelled representation are
derivatives of the ordered many-body eigenvalues.
-/

@[expose] public section
noncomputable section

open Finset Matrix Function Filter
open scoped Topology

namespace Mbl.Probability

open Memory

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A real list of levels, with a unitary transformation realizing it. -/
def HasLevels (H : Matrix I I ℂ) (e : I → ℝ) : Prop :=
  ∃ U ∈ unitary (Matrix I I ℂ), coords U H = realDiag e

namespace HasLevels

variable {H U V : Matrix I I ℂ} {e f : I → ℝ}

theorem hermitian (h : HasLevels H e) : H.IsHermitian := by
  obtain ⟨U, hU, he⟩ := h
  rw [← coords_inv hU H, he]
  exact coords_hermitian _ (realDiag_hermitian _)

theorem matching (h : HasLevels H e) (h' : HasLevels H f) :
    ∃ p : Equiv.Perm I, f = e ∘ p := by
  obtain ⟨U, hU, he⟩ := h
  obtain ⟨V, hV, hf⟩ := h'
  let W := star U * V
  have hw : W ∈ unitary (Matrix I I ℂ) :=
    (unitary _).mul_mem (Unitary.star_mem hU) hV
  have hc : realDiag e * W = W * realDiag f := by
    rw [← he, ← hf, coords, coords]
    unfold W
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (star U * H),
      (Unitary.mem_iff.mp hU).2, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc (star U) V, (Unitary.mem_iff.mp hV).2, Matrix.mul_one]
  have hd := Matrix.det_ne_zero_of_right_inverse (Unitary.mem_iff.mp hw).2
  rw [Matrix.det_apply] at hd
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hp' (i : I) : W (p i) i ≠ 0 := by
    intro hz
    apply hp
    rw [prod_eq_zero (f := fun j => W (p j) j) (mem_univ i) hz, smul_zero]
  refine ⟨p, funext fun i => ?_⟩
  have hi := congrArg (fun X => X (p i) i) hc
  change (realDiag e * W) (p i) i = (W * realDiag f) (p i) i at hi
  rw [realDiag, realDiag, diagonal_mul, mul_diagonal, mul_comm (W _ _)] at hi
  exact Complex.ofReal_injective (mul_right_cancel₀ (hp' i) hi.symm)

/-- Every label occurs exactly with its listed multiplicity. -/
theorem permutation (h : HasLevels H e) :
    ∃ p : Equiv.Perm I, h.hermitian.eigenvalues = e ∘ p :=
  h.matching ⟨_, h.hermitian.eigenvectorUnitary.property, coords_spectral h.hermitian⟩

theorem simple (h : HasLevels H e) (he : Injective e) : Injective h.hermitian.eigenvalues := by
  obtain ⟨p,hp⟩ := h.permutation
  rw [hp]
  exact he.comp p.injective

lemma dot_change (hU : U ∈ unitary (Matrix I I ℂ)) (x y : I → ℂ) :
    star (star U *ᵥ x) ⬝ᵥ (star U *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← star_eq_conjTranspose, star_star, ← dotProduct_mulVec, mulVec_mulVec,
    (Unitary.mem_iff.mp hU).2, one_mulVec]

/-- Every coordinate that appears in an eigenstate has its energy. -/
lemma supported (hU : U ∈ unitary (Matrix I I ℂ)) (he : coords U H = realDiag e)
    (p : State H) (i : I) (hi : (star U *ᵥ p.vec) i ≠ 0) : p.energy = e i := by
  have h : realDiag e *ᵥ (star U *ᵥ p.vec) = (p.energy : ℂ) • (star U *ᵥ p.vec) := by
    rw [← he, coords, mulVec_mulVec, Matrix.mul_assoc (star U * H),
      (Unitary.mem_iff.mp hU).2, Matrix.mul_one, ← mulVec_mulVec, p.eigen, mulVec_smul]
  have hh := congrFun h i
  rw [realDiag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hh
  exact Complex.ofReal_injective (mul_right_cancel₀ hi hh.symm)

/-- A gap between arbitrary orthogonal normalized eigenstates comes
from two distinct labels of the diagonalization, even at degeneracies. -/
theorem orthogonal_labels (h : HasLevels H e) (p z : State H)
    (ho : star p.vec ⬝ᵥ z.vec = 0) :
    ∃ i j, i ≠ j ∧ p.energy = e i ∧ z.energy = e j := by
  obtain ⟨U, hU, he⟩ := h
  let v := star U *ᵥ p.vec
  let w := star U *ᵥ z.vec
  have hv : star v ⬝ᵥ v = 1 := (dot_change hU _ _).trans p.unit
  have hw : star w ⬝ᵥ w = 1 := (dot_change hU _ _).trans z.unit
  have hz : star v ⬝ᵥ w = 0 := (dot_change hU _ _).trans ho
  have hh (u : I → ℂ) (hu : star u ⬝ᵥ u = 1) : ∃ i, u i ≠ 0 := by
    by_contra! h
    rw [show u = 0 from funext h, dotProduct_zero] at hu
    exact zero_ne_one hu
  obtain ⟨i, hi⟩ := hh v hv
  have hx : ∃ j, i ≠ j ∧ w j ≠ 0 := by
    by_contra! hn
    obtain ⟨j,hj⟩ := hh w hw
    have hji : i = j := by_contra fun h => hj (hn j h)
    subst j
    rw [dotProduct, sum_eq_single_of_mem i (mem_univ i)
      (fun k _ hk => by rw [hn _ (Ne.symm hk), mul_zero]), Pi.star_apply] at hz
    exact (mul_ne_zero (star_ne_zero.mpr hi) hj) hz
  obtain ⟨j,hij,hj⟩ := hx
  exact ⟨i,j,hij,supported hU he p i hi,supported hU he z j hj⟩

theorem gap (h : HasLevels H e) {δ : ℝ} (hg : SmallGap H δ) :
    ∃ i j, i ≠ j ∧ |e i - e j| ≤ δ := by
  obtain ⟨p,z,hd,ho⟩ := hg
  obtain ⟨i,j,hij,hi,hj⟩ := h.orthogonal_labels p z ho
  exact ⟨i,j,hij,by rwa [hi,hj] at hd⟩


private def orderIndex (I : Type*) [Fintype I] : Fin (Fintype.card I) ≃ I :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private lemma antitone (h : HasLevels H e) :
    Antitone (h.hermitian.eigenvalues ∘ orderIndex I) := by
  have he : h.hermitian.eigenvalues ∘ orderIndex I = h.hermitian.eigenvalues₀ := by
    ext i
    simp [Matrix.IsHermitian.eigenvalues, orderIndex]
  rw [he]
  exact h.hermitian.eigenvalues₀_antitone

private lemma sorted (h : HasLevels H e) (p : Equiv.Perm I)
    (hp : Antitone ((e ∘ p) ∘ orderIndex I)) :
    h.hermitian.eigenvalues = e ∘ p := by
  obtain ⟨q,hq⟩ := h.permutation
  have ht := h.antitone
  rw [hq] at ht ⊢
  let r := orderIndex I
  let σ (s : Equiv.Perm I) := (r.trans s).trans r.symm
  have he (s : Equiv.Perm I) : (e ∘ r) ∘ σ s = (e ∘ s) ∘ r := by
    ext
    simp [σ]
  have hf : (e ∘ r) ∘ σ q = (e ∘ r) ∘ σ p :=
    Tuple.unique_antitone (by rwa [he]) (by rwa [he])
  rw [he, he] at hf
  exact r.surjective.injective_comp_right hf

/-- For any path of matrices, a permutation matching the lists at a
simple point is valid locally if the labelled energies are continuous
there. Each path can use the same permutation at the base point. -/
theorem locally {X : Type*} [TopologicalSpace X] {H : X → Matrix I I ℂ} {e : X → I → ℝ}
    (h : ∀ x, HasLevels (H x) (e x)) {x : X} (hcont : ∀ i, ContinuousAt (fun y => e y i) x)
    (hinj : Injective (e x)) {p : Equiv.Perm I}
    (hp : (h x).hermitian.eigenvalues = e x ∘ p) :
    ∀ᶠ y in 𝓝 x, (h y).hermitian.eigenvalues = e y ∘ p := by
  have horder : ∀ᶠ y in 𝓝 x, ∀ i j, e x i ≤ e x j → e y i ≤ e y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : e x i ≤ e x j
    · rcases h.eq_or_lt with he | ht
      · obtain rfl := hinj he
        exact Eventually.of_forall fun _ _ => le_rfl
      · exact ((hcont i).tendsto.eventually_lt (hcont j).tendsto ht).mono fun _ h _ => h.le
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have ha := (h x).antitone
  rw [hp] at ha
  exact horder.mono fun y hy => (h y).sorted p fun _ _ hij => hy _ _ (ha hij)

end HasLevels

end Mbl.Probability
