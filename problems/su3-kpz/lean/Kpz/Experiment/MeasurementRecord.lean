import Kpz.Experiment.Measurement
import Mathlib.Analysis.Matrix.Order

/-! Projective measurement records of arbitrary length in a conserved charge sector. -/
noncomputable section
open Matrix Finset MeasureTheory Unitary
open scoped ComplexOrder
namespace Kpz.Experiment
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Lüders amplitude for an outcome at every time, with no resolution of degeneracies. -/
def recordKraus (P : α → Matrix ι ι ℂ) : (m : ℕ) → (Fin m → Matrix ι ι ℂ) →
    (Fin (m+1) → α) → Matrix ι ι ℂ
  | 0, _, a => P (a 0)
  | m+1, V, a => P (a (Fin.last (m+1))) * V (Fin.last m) *
      recordKraus P m (fun j => V j.castSucc) (fun j => a j.castSucc)

def recordWeight (ρ : Matrix ι ι ℂ) (P : α → Matrix ι ι ℂ) {m : ℕ}
    (V : Fin m → Matrix ι ι ℂ) (a : Fin (m+1) → α) : ℝ :=
  let K := recordKraus P m V a
  (trace (K*ρ*Kᴴ)).re

lemma recordWeight_nonneg {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (P : α → Matrix ι ι ℂ) {m : ℕ}
    (V : Fin m → Matrix ι ι ℂ) (a : Fin (m+1) → α) : 0 ≤ recordWeight ρ P V a :=
  (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1

def recordIncrements (Q : α → ℝ) {m : ℕ} (a : Fin (m+1) → α) : Fin m → ℝ :=
  fun i => Q (a i.castSucc) - Q (a i.succ)

/-- Probability of the vector of successive recorded transfers in a charge sector. -/
def recordLaw (ρ : Matrix ι ι ℂ) (P : α → Matrix ι ι ℂ) (Q : α → ℝ) {m : ℕ}
    (V : Fin m → Matrix ι ι ℂ) : Measure (Fin m → ℝ) :=
  ∑ a : Fin (m+1) → α, ENNReal.ofReal (recordWeight ρ P V a) • Measure.dirac (recordIncrements Q a)

lemma reflect_kraus (R : unitary (Matrix ι ι ℂ)) (σ : α ≃ α) (P : α → Matrix ι ι ℂ)
    (hP : ∀ a, conjStarAlgAut ℂ _ R (P a) = P (σ a)) {m : ℕ} (V : Fin m → Matrix ι ι ℂ)
    (hV : ∀ i, conjStarAlgAut ℂ _ R (V i)=V i) (a : Fin (m+1) → α) :
    conjStarAlgAut ℂ _ R (recordKraus P m V a) = recordKraus P m V (σ ∘ a) := by
  induction m with
  | zero => exact hP _
  | succ m ih =>
    rw [recordKraus, recordKraus, map_mul, map_mul, hV, hP, ih _ (fun j => hV j.castSucc)]
    rfl

lemma reflect_recordWeight (R : unitary (Matrix ι ι ℂ)) (σ : α ≃ α) (P : α → Matrix ι ι ℂ)
    (hP : ∀ a, conjStarAlgAut ℂ _ R (P a) = P (σ a)) (ρ : Matrix ι ι ℂ)
    (hρ : conjStarAlgAut ℂ _ R ρ=ρ) {m : ℕ} (V : Fin m → Matrix ι ι ℂ)
    (hV : ∀ i, conjStarAlgAut ℂ _ R (V i)=V i) (a : Fin (m+1) → α) :
    recordWeight ρ P V (σ ∘ a) = recordWeight ρ P V a := by
  let K := recordKraus P m V a
  let F := conjStarAlgAut ℂ (Matrix ι ι ℂ) R
  have e := reflect_kraus R σ P hP V hV a
  unfold recordWeight
  change (trace (_*ρ*star _)).re = (trace (K*ρ*star K)).re
  rw [← e]
  change (trace (F K * ρ * star (F K))).re = _
  conv_lhs => rw [← hρ]
  change (trace (F K * F ρ * star (F K))).re = _
  rw [← map_star, ← map_mul, ← map_mul]
  dsimp only [F,conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]

lemma record_kraus_nonzero_projectors (P : α → Matrix ι ι ℂ) {m : ℕ} (V : Fin m → Matrix ι ι ℂ)
    (a : Fin (m+1) → α) (h : recordKraus P m V a ≠ 0) (j : Fin (m+1)) : P (a j) ≠ 0 := by
  induction m with
  | zero =>
    have hj : j=0 := Fin.ext (by have := j.isLt; simp at *)
    simpa [hj,recordKraus] using h
  | succ m ih =>
    have e := h
    rw [recordKraus] at e
    refine Fin.lastCases ?_ (fun i => ?_) j
    · intro hz
      exact e (by rw [hz,zero_mul,zero_mul])
    · apply ih (fun i => V i.castSucc) (fun i => a i.castSucc) _ i
      intro hz
      exact e (by rw [hz,mul_zero])

/-- A unitary reflection taking the measured charge to its complement reverses the entire
increment vector, even for unequal propagators and a nondiagonal invariant density. -/
theorem record_sign_symmetry (R : unitary (Matrix ι ι ℂ)) (σ : α ≃ α)
    (P : α → Matrix ι ι ℂ) (hP : ∀ a, conjStarAlgAut ℂ _ R (P a) = P (σ a))
    (ρ : Matrix ι ι ℂ) (hρ : conjStarAlgAut ℂ _ R ρ=ρ)
    (Q : α → ℝ) (S : ℝ) (hQ : ∀ a, P a ≠ 0 → Q (σ a)=S-Q a)
    {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hV : ∀ i, conjStarAlgAut ℂ _ R (V i)=V i) :
    (recordLaw ρ P Q V).map Neg.neg = recordLaw ρ P Q V := by
  classical
  let r : (Fin (m+1)→α) ≃ (Fin (m+1)→α) := Equiv.piCongrRight fun _ => σ
  have hI (a : Fin (m+1) → α) (ha : recordKraus P m V a ≠ 0) : recordIncrements Q (r a) = -recordIncrements Q a := by
    ext i
    change Q (σ _) - Q (σ _) = -(Q _ - Q _)
    rw [hQ _ (record_kraus_nonzero_projectors P V a ha i.castSucc), hQ _ (record_kraus_nonzero_projectors P V a ha i.succ)]
    ring
  have hW (a : Fin (m+1) → α) : recordWeight ρ P V (r a) = recordWeight ρ P V a :=
    reflect_recordWeight R σ P hP ρ hρ V hV a
  unfold recordLaw
  rw [Measure.map_finset_sum measurable_neg.aemeasurable]
  simp_rw [Measure.map_smul _ measurable_neg.aemeasurable,Measure.map_dirac' measurable_neg]
  refine Eq.trans ?_ (r.sum_comp (fun a => ENNReal.ofReal (recordWeight ρ P V a) • Measure.dirac (recordIncrements Q a)))
  apply Finset.sum_congr rfl
  intro a _
  rw [hW]
  by_cases ha : recordKraus P m V a=0
  · simp [recordWeight,ha]
  · rw [hI a ha]
lemma trace_projective_sum (P : α → Matrix ι ι ℂ)
    (ht : ∀ i, (P i)ᴴ * P i = P i) (hP : ∑ i, P i=1) (B : Matrix ι ι ℂ) :
    ∑ i, trace (P i * B * (P i)ᴴ) = trace B := by
  have e (i : α) : trace (P i*B*(P i)ᴴ) = trace (P i*B) := by rw [Matrix.trace_mul_cycle,ht]
  simp_rw [e]
  rw [← Matrix.trace_sum, ← Finset.sum_mul,hP,one_mul]

lemma sum_recordWeight (ρ : Matrix ι ι ℂ) (P : α → Matrix ι ι ℂ)
    (ht : ∀ i, (P i)ᴴ * P i = P i) (hP : ∑ i, P i=1) {m : ℕ}
    (V : Fin m → Matrix ι ι ℂ) (hV : ∀ i, (V i)ᴴ*V i=1) :
    ∑ a : Fin (m+1)→α, recordWeight ρ P V a = (trace ρ).re := by
  induction m with
  | zero =>
    let e := Equiv.funUnique (Fin 1) α
    calc _ = ∑ i : α, (trace (P i * ρ * (P i)ᴴ)).re := e.sum_comp _
         _ = _ := by rw [← Complex.re_sum,trace_projective_sum P ht hP]
  | succ m ih =>
    let V' := fun i : Fin m => V i.castSucc
    let e := Fin.snocEquiv (fun _ : Fin (m+2) => α)
    rw [← e.sum_comp (fun a => recordWeight ρ P V a), Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_congr rfl (fun a _ => ?_)).trans (ih V' (fun i => hV i.castSucc))
    let K := recordKraus P m V' a
    let W := V (Fin.last m)
    let B := W*K*ρ*(W*K)ᴴ
    have eval (i : α) : recordWeight ρ P V (e (i,a)) = (trace (P i*B*(P i)ᴴ)).re := by
      unfold recordWeight
      dsimp only [e,Fin.snocEquiv_apply,recordKraus,Fin.snoc_last, Fin.snoc_castSucc]
      simp only [Fin.snoc_last,Fin.snoc_castSucc,B,K,W,V',conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [eval]
    rw [← Complex.re_sum, trace_projective_sum P ht hP]
    unfold recordWeight
    have hW : Wᴴ*W=1 := hV _
    dsimp only [B]
    rw [conjTranspose_mul,← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp [← Matrix.mul_assoc,hW,K]

theorem recordLaw_prob {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : (trace ρ).re=1)
    (P : α → Matrix ι ι ℂ) (ht : ∀ i, (P i)ᴴ * P i = P i) (hP : ∑ i, P i=1)
    (Q : α → ℝ) {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hV : ∀ i, (V i)ᴴ*V i=1) :
    IsProbabilityMeasure (recordLaw ρ P Q V) := by
  constructor
  simp only [recordLaw, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => recordWeight_nonneg hρ P V a),
      sum_recordWeight ρ P ht hP V hV,htr,ENNReal.ofReal_one]
end Kpz.Experiment
