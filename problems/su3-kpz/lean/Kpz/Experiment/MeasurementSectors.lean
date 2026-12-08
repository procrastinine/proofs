import Kpz.Experiment.MeasurementRecord
/-! Sign symmetry with every conserved-total-charge sector included. -/
noncomputable section
open Matrix Finset MeasureTheory Unitary
open scoped ComplexOrder
namespace Kpz.Experiment
variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]

lemma recordKraus_sector (E : Matrix ι ι ℂ) (hE : E*E=E) (P : α → Matrix ι ι ℂ)
    (hP : ∀ a, Commute E (P a)) {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hV : ∀ i, Commute E (V i))
    (a : Fin (m+1)→α) : recordKraus (fun i => E*P i) m V a = E*recordKraus P m V a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [recordKraus,recordKraus,ih _ (fun j => hV j.castSucc)]
    let A := P (a (Fin.last (m+1))) * V (Fin.last m)
    have c := (hP (a (Fin.last (m+1)))).mul_right (hV (Fin.last m))
    change _ = E*(A*_)
    rw [Matrix.mul_assoc E (P _) (V _)]
    change E*A*(E*_) = E*(A*_)
    rw [← Matrix.mul_assoc (E*A) E,Matrix.mul_assoc E A E,← c.eq,← Matrix.mul_assoc E E,hE,Matrix.mul_assoc]

lemma recordWeight_sectors (E : β → Matrix ι ι ℂ) (hE : ∀ s, (E s)ᴴ=E s)
    (hEE : ∀ s, E s*E s=E s) (hsum : ∑ s, E s=1)
    (P : α → Matrix ι ι ℂ) (hP : ∀ s a, Commute (E s) (P a)) (ρ : Matrix ι ι ℂ)
    {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hV : ∀ s i, Commute (E s) (V i))
    (a : Fin (m+1)→α) :
    recordWeight ρ P V a = ∑ s, recordWeight ρ (fun i => E s * P i) V a := by
  let K := recordKraus P m V a
  have H := trace_projective_sum E (fun s => by rw [hE,hEE]) hsum (K*ρ*Kᴴ)
  unfold recordWeight
  rw [← Complex.re_sum]
  apply congrArg Complex.re
  refine H.symm.trans ?_
  apply Finset.sum_congr rfl
  intro s _
  rw [recordKraus_sector _ (hEE s) P (hP s) V (hV s), conjTranspose_mul]
  simp [Matrix.mul_assoc,K]

lemma recordLaw_sectors (E : β → Matrix ι ι ℂ) (hE : ∀ s, (E s)ᴴ=E s)
    (hEE : ∀ s, E s*E s=E s) (hsum : ∑ s, E s=1)
    (P : α → Matrix ι ι ℂ) (hP : ∀ s a, Commute (E s) (P a)) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (Q : α → ℝ) {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hV : ∀ s i, Commute (E s) (V i)) :
    recordLaw ρ P Q V = ∑ s, recordLaw ρ (fun i => E s * P i) Q V := by
  unfold recordLaw
  rw [Finset.sum_comm (f:=fun s (a : Fin (m+1) → α) => ENNReal.ofReal (recordWeight ρ (fun i => E s * P i) V a) • Measure.dirac (recordIncrements Q a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [recordWeight_sectors E hE hEE hsum P hP ρ V hV a,
    ENNReal.ofReal_sum_of_nonneg (fun s _ => recordWeight_nonneg hρ _ V a), Finset.sum_smul]

/-- Transfer-record sign symmetry for a finite conserved-charge decomposition. The density
may have coherences between distinct total-charge eigenspaces. The charge complement rule
is required only on nonzero joint spectral projectors. -/
theorem transfer_record_sign_symmetry (E : β → Matrix ι ι ℂ) (hE : ∀ s, (E s)ᴴ=E s)
    (hEE : ∀ s, E s*E s=E s) (hsum : ∑ s, E s=1)
    (P : α → Matrix ι ι ℂ) (hP : ∀ s a, Commute (E s) (P a))
    (R : unitary (Matrix ι ι ℂ)) (σ : β → α ≃ α)
    (hRP : ∀ s a, conjStarAlgAut ℂ _ R (E s * P a) = E s * P (σ s a))
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hRρ : conjStarAlgAut ℂ _ R ρ=ρ)
    (Q : α → ℝ) (S : β → ℝ) (hQ : ∀ s a, E s*P a ≠ 0 → Q (σ s a)=S s-Q a)
    {m : ℕ} (V : Fin m → Matrix ι ι ℂ) (hV : ∀ s i, Commute (E s) (V i))
    (hRV : ∀ i, conjStarAlgAut ℂ _ R (V i)=V i) :
    (recordLaw ρ P Q V).map Neg.neg = recordLaw ρ P Q V := by
  rw [recordLaw_sectors E hE hEE hsum P hP hρ Q V hV,
    Measure.map_finset_sum measurable_neg.aemeasurable]
  apply Finset.sum_congr rfl
  intro s _
  exact record_sign_symmetry R (σ s) _ (hRP s) ρ hRρ Q (S s) (hQ s) V hRV
end Kpz.Experiment
