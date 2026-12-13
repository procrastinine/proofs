import Kpz.Profile.ScatterPrimitive

/-!
# Orthonormal coordinates on the cyclic subspace

We take the smallest invariant subspace containing the distinguished
vector. An orthonormal basis identifies that subspace with a finite
coordinate space. The adjoint of the inclusion recovers coordinates,
and compression intertwines every entry of the original action.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax
open scoped InnerProductSpace

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}

namespace Primitive

variable (R : Primitive ι d a s)

def generated : Submodule ℂ (ι → ℂ) :=
  sInf {K | R.ξ ∈ K ∧ Stable K R.X}

lemma generated_mem {v : ι → ℂ} :
    v ∈ R.generated ↔ ∀ K : Submodule ℂ (ι → ℂ), R.ξ ∈ K → Stable K R.X → v ∈ K := by
  rw [generated, Submodule.mem_sInf]
  exact ⟨fun h K hξ hs => h K ⟨hξ, hs⟩, fun h K hK => h K hK.1 hK.2⟩

lemma top_mem : R.ξ ∈ R.generated := R.generated_mem.mpr fun _ h _ => h

lemma generated_stable : Stable R.generated R.X := by
  intro i j v hv
  exact R.generated_mem.mpr fun K hξ hs => hs i j v (R.generated_mem.mp hv K hξ hs)

def hilbert : Submodule ℂ (EuclideanSpace ℂ ι) :=
  R.generated.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap

abbrev Index := Fin (Module.finrank ℂ R.hilbert)

def basis : OrthonormalBasis R.Index ℂ R.hilbert := stdOrthonormalBasis ℂ R.hilbert

def inclusion : Matrix ι R.Index ℂ :=
  Matrix.of fun i k => (R.basis k : EuclideanSpace ℂ ι) i

lemma column (k : R.Index) : (fun i => R.inclusion i k) ∈ R.generated := (R.basis k).property

lemma isometry : R.inclusionᴴ * R.inclusion = 1 := by
  ext k l
  have he := orthonormal_iff_ite.mp R.basis.orthonormal k l
  rw [Submodule.coe_inner, PiLp.inner_apply] at he
  simp only [RCLike.inner_apply'] at he
  rw [Matrix.mul_apply, Matrix.one_apply, ← he]
  rfl

lemma recover {v : ι → ℂ} (hv : v ∈ R.generated) :
    R.inclusion *ᵥ (R.inclusionᴴ *ᵥ v) = v := by
  let w : R.hilbert := ⟨WithLp.toLp 2 v, hv⟩
  have h := R.basis.sum_repr' w
  funext i
  have he := congrArg (fun x : R.hilbert => (x : EuclideanSpace ℂ ι) i) h
  simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply',
    w, smul_eq_mul] at he
  rw [← he]
  simp only [mulVec, dotProduct, inclusion, of_apply, conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma coordinates (v : R.Index → ℂ) : R.inclusionᴴ *ᵥ R.inclusion *ᵥ v = v := by
  rw [mulVec_mulVec, R.isometry, one_mulVec]

lemma inclusion_mem (v : R.Index → ℂ) : R.inclusion *ᵥ v ∈ R.generated := by
  have he : R.inclusion *ᵥ v = ∑ k, v k • (fun i => R.inclusion i k) := by
    funext i
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact R.generated.sum_mem fun k _ => R.generated.smul_mem _ (R.column k)

def compressed : Matrix (Fin d) (Fin d) (Matrix R.Index R.Index ℂ) :=
  Matrix.of fun i j => R.inclusionᴴ * R.X i j * R.inclusion

lemma compressed_act (i j : Fin d) {v : ι → ℂ} (hv : v ∈ R.generated) :
    R.compressed i j *ᵥ R.inclusionᴴ *ᵥ v = R.inclusionᴴ *ᵥ R.X i j *ᵥ v := by
  rw [compressed, of_apply, ← mulVec_mulVec, R.recover hv, ← mulVec_mulVec]

lemma inclusion_compressed (i j : Fin d) :
    R.inclusion * R.compressed i j = R.X i j * R.inclusion := by
  apply Matrix.ext_of_mulVec_single
  intro k
  have h := R.generated_stable i j _ (R.inclusion_mem (Pi.single k 1))
  rw [← mulVec_mulVec, ← mulVec_mulVec, compressed, of_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, R.recover h]

end Primitive

end Kpz.Profile.Scatter
