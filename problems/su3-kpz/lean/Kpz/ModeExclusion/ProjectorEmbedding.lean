import Kpz.ModeExclusion.ProjectorLaw

/-!
# Spectral projectors under unital embeddings

Embedding an observable by tensoring with identities leaves the outcome
labels unchanged. We prove the projector identity for an arbitrary
unital algebra homomorphism with Hermitian image.
-/
noncomputable section
open Matrix Finset MeasureTheory Kpz.LaxFamily Kpz.ModeExclusion
open scoped ComplexOrder ENNReal ComplexConjugate

namespace Kpz.Experiment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (V : Matrix ι ι ℂ)


lemma outcomeProj_ne_zero_iff (r : ℝ) :
    outcomeProj hA r ≠ 0 ↔ r ∈ outcomeValues hA := by
  refine ⟨fun h => by_contra fun hn => h (outcomeProj_zero hA hn),fun h he => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  have eq := congrArg (inChargeBasis hA) he
  rw [outcomeProj_inBasis,map_zero] at eq
  have hz := congrArg (fun X : Matrix ι ι ℂ => X i i) eq
  simp [hi] at hz

lemma outcomeProj_on_eigenspace {r : ℝ} {X : Matrix ι ι ℂ}
    (h : A * X = (r:ℂ) • X) (s : ℝ) :
    outcomeProj hA s * X = if r=s then X else 0 := by
  by_cases he : r=s
  · subst s
    rw [ite_eq_left rfl,outcomeProj_range hA h]
  have he' : (s:ℂ)-(r:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm he))
  have hq : outcomeProj hA s * A = (s:ℂ) • outcomeProj hA s := by
    have ht := congrArg Matrix.conjTranspose (outcomeProj_eigen hA s)
    rw [conjTranspose_mul,conjTranspose_smul,hA.eq,outcomeProj_herm,
      Complex.star_def,Complex.conj_ofReal] at ht
    exact ht
  rw [ite_eq_right he]
  have hc : ((s:ℂ)-(r:ℂ)) • (outcomeProj hA s * X) = 0 := by
    rw [sub_smul,← Matrix.smul_mul,← hq,Matrix.mul_assoc,h,Matrix.mul_smul,sub_self]
  exact (smul_eq_zero.mp hc).resolve_left he'

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ)
    {C : Matrix κ κ ℂ} (hC : C.IsHermitian)

lemma outcomeProj_map (he : φ A = C) (r : ℝ) :
    outcomeProj hC r = φ (outcomeProj hA r) := by
  have heig (s : ℝ) : C * φ (outcomeProj hA s) = (s:ℂ) • φ (outcomeProj hA s) := by
    rw [← he,← map_mul,outcomeProj_eigen,map_smul]
  calc
    _ = outcomeProj hC r * φ (∑ s : outcomeValues hA, outcomeProj hA s) := by
      rw [outcomeProj_sum,map_one,mul_one]
    _ = ∑ s ∈ outcomeValues hA, if s=r then φ (outcomeProj hA s) else 0 := by
      rw [map_sum,Finset.mul_sum,← Finset.sum_coe_sort (outcomeValues hA)]
      apply sum_congr rfl
      intro s _
      exact outcomeProj_on_eigenspace hC (heig s) r
    _ = _ := by
      by_cases hr : r ∈ outcomeValues hA
      · simp [hr]
      · simp [hr,outcomeProj_zero hA hr]

lemma outcomeValues_map (he : φ A = C) (hi : Function.Injective φ) :
    outcomeValues hC = outcomeValues hA := by
  ext r
  rw [← outcomeProj_ne_zero_iff,← outcomeProj_ne_zero_iff,outcomeProj_map hA φ hC he,
    ← map_zero φ,hi.ne_iff]

lemma integral_outcomeLaw_trace (f : ℝ × ℝ → ℝ) :
    (∫ x, f x ∂outcomeLaw hA hB V) =
      ∑ x ∈ outcomeValues hA, ∑ y ∈ outcomeValues hB,
        (ntr (outcomeProj hA x * (Vᴴ * outcomeProj hB y * V))).re * f (x,y) := by
  rw [integral_outcomeLaw,← Finset.sum_coe_sort (outcomeValues hA)]
  apply sum_congr rfl
  intro x _
  rw [← Finset.sum_coe_sort (outcomeValues hB)]
  simp only [outcomeWeight_eq]

end Kpz.Experiment
