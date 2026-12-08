import Kpz.Experiment.MeasurementSpectrum
/-! Spectral projections of a measured Hermitian matrix, indexed by its distinct real outcomes. -/
noncomputable section
open Matrix Finset
namespace Kpz.Experiment
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : Matrix ι ι ℂ}

def outcomeValues (hA : A.IsHermitian) : Finset ℝ := univ.image hA.eigenvalues

def outcomeProj (hA : A.IsHermitian) (r : ℝ) : Matrix ι ι ℂ :=
  (inChargeBasis hA).symm (diagonal fun i => if hA.eigenvalues i=r then (1:ℂ) else 0)

lemma outcomeProj_inBasis (hA : A.IsHermitian) (r : ℝ) :
    inChargeBasis hA (outcomeProj hA r) = diagonal (fun i => if hA.eigenvalues i=r then (1:ℂ) else 0) :=
  (inChargeBasis hA).apply_symm_apply _

private lemma basis_inj (hA : A.IsHermitian) {X Y : Matrix ι ι ℂ}
    (h : inChargeBasis hA X = inChargeBasis hA Y) : X=Y := (inChargeBasis hA).injective h

lemma outcomeProj_herm (hA : A.IsHermitian) (r : ℝ) : (outcomeProj hA r)ᴴ = outcomeProj hA r := by
  change star ((inChargeBasis hA).symm _) = _
  rw [← map_star]
  apply congrArg
  change (diagonal _)ᴴ = _
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : hA.eigenvalues i=r <;> simp [h]

lemma outcomeProj_idem (hA : A.IsHermitian) (r : ℝ) : outcomeProj hA r * outcomeProj hA r = outcomeProj hA r := by
  apply basis_inj hA
  simp only [map_mul,outcomeProj_inBasis,diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  split_ifs <;> simp

lemma outcomeProj_sum (hA : A.IsHermitian) :
    ∑ r : ↥(outcomeValues hA), outcomeProj hA r = 1 := by
  classical
  apply basis_inj hA
  simp only [map_sum,outcomeProj_inBasis,map_one]
  ext i j
  by_cases e : i=j
  · subst j
    simp only [Matrix.sum_apply,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    let r : ↥(outcomeValues hA) := ⟨hA.eigenvalues i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    rw [Finset.sum_eq_single r]
    · simp [r]
    · intro b _ hb
      exact if_neg (by intro he; exact hb (Subtype.ext (by simpa [r] using he.symm)))
    · simp
  · simp [Matrix.sum_apply,Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]

lemma outcomeProj_eigen (hA : A.IsHermitian) (r : ℝ) :
    A*outcomeProj hA r = (r : ℂ) • outcomeProj hA r := by
  apply basis_inj hA
  simp only [map_mul,map_smul,outcomeProj_inBasis,inChargeBasis_charge,
    diagonal_mul_diagonal, ← diagonal_smul]
  apply congrArg diagonal
  funext i
  by_cases h : hA.eigenvalues i=r <;> simp [h]

lemma outcomeProj_range (hA : A.IsHermitian) {r : ℝ} {X : Matrix ι ι ℂ}
    (h : A*X = (r : ℂ) • X) : outcomeProj hA r * X = X := by
  let F := inChargeBasis hA
  let Y := F X
  have hh := congrArg F h
  change F (A*X) = F ((r:ℂ) • X) at hh
  change inChargeBasis hA (A*X) = inChargeBasis hA ((r:ℂ) • X) at hh
  rw [map_mul,map_smul,inChargeBasis_charge] at hh
  apply basis_inj hA
  rw [map_mul,outcomeProj_inBasis]
  change diagonal _ * Y = Y
  ext i j
  have he := congrArg (fun B : Matrix ι ι ℂ => B i j) hh
  change (diagonal (fun k => (hA.eigenvalues k : ℂ)) * Y) i j = ((r:ℂ) • Y) i j at he
  rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul] at he
  rw [diagonal_mul]
  by_cases hi : hA.eigenvalues i=r
  · simp [hi]
  · have hne : (hA.eigenvalues i : ℂ) ≠ r := by exact_mod_cast hi
    have hy : Y i j = 0 := (mul_eq_mul_right_iff.mp he).resolve_left hne
    simp [hy]

lemma outcomeProj_zero (hA : A.IsHermitian) {r : ℝ} (h : r ∉ outcomeValues hA) :
    outcomeProj hA r=0 := by
  apply basis_inj hA
  simp only [map_zero,outcomeProj_inBasis]
  have H (i : ι) : hA.eigenvalues i≠r := fun e => h (mem_image.mpr ⟨i,mem_univ _,e⟩)
  simp [H]

lemma outcomeProj_commute (hA : A.IsHermitian) {X : Matrix ι ι ℂ} (hc : Commute A X) (r : ℝ) :
    Commute (outcomeProj hA r) X := by
  apply basis_inj hA
  rw [map_mul,map_mul,outcomeProj_inBasis]
  let Y := inChargeBasis hA X
  have hh := congrArg (inChargeBasis hA) hc.eq
  rw [map_mul,map_mul,inChargeBasis_charge] at hh
  change diagonal _ * Y = Y * diagonal _
  ext i j
  have he := congrArg (fun B : Matrix ι ι ℂ => B i j) hh
  change (diagonal (fun k => (hA.eigenvalues k : ℂ)) * Y) i j = (Y * diagonal (fun k => (hA.eigenvalues k : ℂ))) i j at he
  rw [diagonal_mul,mul_diagonal,mul_comm (Y i j)] at he
  rw [diagonal_mul,mul_diagonal]
  by_cases e : hA.eigenvalues i=hA.eigenvalues j
  · rw [e,mul_comm]
  · have hne : (hA.eigenvalues i : ℂ) ≠ hA.eigenvalues j := by exact_mod_cast e
    have hy : Y i j = 0 := (mul_eq_mul_right_iff.mp he).resolve_left hne
    simp [hy]
end Kpz.Experiment
