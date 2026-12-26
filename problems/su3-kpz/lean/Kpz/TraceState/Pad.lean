import Kpz.TraceState.BlockCLT
import Kpz.Experiment.CountingComplex
import Kpz.Singlet.Diagonal

/-!
# Local operators of the infinite chain as matrices on a frame

The block central limit theorem (`Kpz.TraceState.block_clt_bound`) is a statement about matrices on a
finite chain, whereas the dynamics lives on the Hilbert space of the infinite chain. This file places a
matrix on `r` sites into a longer chain (`Kpz.Rows.padL`) and records the properties used there: the
padded matrix is local (`isLoc_padL`), its operator norm does not grow (`opN_padL_le`), its normalized
trace is unchanged (`tau_padL`), and Hermitian parts do not increase distances from Hermitian matrices
(`n2_sub_hermPart_le`).
-/

noncomputable section

open Matrix Kpz.Singlet Kpz.Rows Kpz.Setting
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Kpz.TraceState

variable {d : ℕ}

section Herm

variable {N : ℕ}

/-- The Hermitian part of a matrix. -/
def hermPart (A : Op d N) : Op d N := (1 / 2 : ℂ) • (A + Aᴴ)

lemma hermPart_conjTranspose (A : Op d N) : (hermPart A)ᴴ = hermPart A := by
  unfold hermPart
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  congr 1
  simp

lemma n2_conjTranspose (A : Op d N) : n2 Aᴴ = n2 A := by
  unfold n2 hs
  rw [conjTranspose_conjTranspose, trace_mul_comm]

lemma n2_smul (c : ℂ) (A : Op d N) : n2 (c • A) = ‖c‖ * n2 A := by
  rw [n2_eq, n2_eq, norm_smul, mul_div_assoc]

lemma n2_hermPart_le (A : Op d N) : n2 (hermPart A) ≤ n2 A := by
  unfold hermPart
  have h := n2_add_le A Aᴴ
  rw [n2_conjTranspose] at h
  rw [n2_smul]
  norm_num
  linarith

/-- Taking the Hermitian part does not increase the distance from a Hermitian matrix. -/
lemma n2_sub_hermPart_le {A : Op d N} (hA : Aᴴ = A) (X : Op d N) : n2 (A - hermPart X) ≤ n2 (A - X) := by
  have e : A - hermPart X = hermPart (A - X) := by
    unfold hermPart
    rw [conjTranspose_sub, hA]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [e]; exact n2_hermPart_le _

lemma opN_conjTranspose (A : Op d N) : opN Aᴴ = opN A := by
  unfold opN
  rw [← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]
  exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _

lemma opN_hermPart_le (A : Op d N) : opN (hermPart A) ≤ opN A := by
  unfold hermPart
  have h := opN_add_le A Aᴴ
  rw [opN_conjTranspose] at h
  rw [opN_smul]
  norm_num
  linarith

lemma tau_hermPart {A : Op d N} (hA : tau A = 0) : tau (hermPart A) = 0 := by
  unfold hermPart
  rw [tau_smul, tau_add, tau_conjTranspose, hA]
  simp

lemma IsLoc.hermPart {S : Finset (Fin N)} {A : Op d N} (hA : IsLoc S A) : IsLoc S (hermPart A) :=
  (hA.add hA.conjTranspose).smul _

lemma hermPart_sum {ι : Type*} (s : Finset ι) (A : ι → Op d N) :
    TraceState.hermPart (∑ i ∈ s, A i) = ∑ i ∈ s, TraceState.hermPart (A i) := by
  unfold TraceState.hermPart
  rw [conjTranspose_sum, ← Finset.sum_add_distrib, Finset.smul_sum]

end Herm

section Pad

variable {r L o : ℕ}

/-- The sites of the block of length `r` at offset `o`. -/
def blockSites (L o r : ℕ) : Finset (Fin L) := Finset.univ.filter fun k => o ≤ k.val ∧ k.val < o + r

lemma isLoc_tpv {S : Finset (Fin L)} {g : Fin L → Matrix (Fin d) (Fin d) ℂ} (hg : ∀ j ∉ S, g j = 1) :
    IsLoc S (CurrentBound.tpv g : Op d L) := by
  refine ⟨fun w w' ⟨k, hk, hne⟩ => ?_, fun w w' u u' h1 h2 h3 h4 => ?_⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hg k hk, Matrix.one_apply_ne hne])
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [h1 j hj, h2 j hj]
    · rw [hg j hj, h3 j hj, h4 j hj, Matrix.one_apply_eq, Matrix.one_apply_eq]

lemma eq_sum_tpv (M : Op d r) :
    M = ∑ u, ∑ u', M u u' • (CurrentBound.tpv (fun i => Lax.eu (u i) (u' i)) : Op d r) := by
  ext w w'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, CurrentBound.tpv, Lax.eu_apply,
    Finset.prod_boole, Finset.mem_univ, true_implies]
  rw [Finset.sum_eq_single w, Finset.sum_eq_single w']
  · simp
  · intro u _ hu
    rw [ite_eq_right, mul_zero]
    exact fun h => hu (funext fun i => (h i).2)
  · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun u' _ => ?_
    rw [ite_eq_right, mul_zero]
    exact fun h => hu (funext fun i => (h i).1)
  · simp

variable [NeZero d]

/-- A padded matrix acts on the sites of its block. -/
theorem isLoc_padL (h : o + r ≤ L) (b : ℤ) (M : Op d r) : IsLoc (blockSites L o r) (padL d b L o r M) := by
  rw [eq_sum_tpv M, map_sum]
  refine IsLoc.sum _ fun u _ => ?_
  rw [map_sum]
  refine IsLoc.sum _ fun u' _ => ?_
  rw [map_smul, padL_apply, toMat_emb_tpv h]
  refine (isLoc_tpv fun j hj => ?_).smul _
  unfold padF
  exact dite_eq_right fun hc => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)

theorem opN_padL_le (h : o + r ≤ L) (b : ℤ) (M : Op d r) : opN (padL d b L o r M) ≤ opN M :=
  Experiment.norm_padL_le h b M

lemma setting_emb_one (b : ℤ) (r : ℕ) : Setting.emb b r (1 : Op d r) = (Setting.one : Hs d) := by
  have h := dvec_const (d := d) 1 b r
  rw [dvec] at h
  simpa using h

/-- The normalized trace is the coefficient of the identity. -/
lemma tau_eq_tau_emb (b : ℤ) (M : Op d r) : tau M = Setting.tau (Setting.emb b r M) := by
  rw [Setting.tau_eq_inner, ← setting_emb_one b r, Setting.inner_emb, conjTranspose_one, one_mul]
  unfold tau
  rw [div_eq_inv_mul]

theorem tau_padL (h : o + r ≤ L) (b : ℤ) (M : Op d r) : tau (padL d b L o r M) = tau M := by
  rw [tau_eq_tau_emb b, emb_padL h, ← tau_eq_tau_emb]

end Pad

end Kpz.TraceState
