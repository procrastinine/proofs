import Kpz.Profile.ScatterCreation

/-!
# The weights of rectangular transfer words

Each factor transports one unit from its source to its destination.
If a linear functional kills all transfers into an outside color,
it sees only words of occupation zero at that color.
-/

noncomputable section

open Matrix

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

def change (p : Transfer d a) (i : Fin d) : ℝ :=
  (if i = p.dst then 1 else 0) - (if i = p.src then 1 else 0)

lemma step_shift (p : Transfer d a) (i : Fin d) :
    R.X i i * R.step p - R.step p * R.X i i = (change p i : ℂ) • R.step p := by
  have h : p.dst ≠ p.src := fun e => by
    have := p.outside; rw [e] at this; exact p.inside.not_ge this
  rw [step, R.bracket, change]
  by_cases hd : i = p.dst
  · subst i
    simp [h, h.symm]
  by_cases hs : i = p.src
  · subst i
    simp [h.symm]
  simp [hd, hs, Ne.symm hs]

lemma step_eigen (p : Transfer d a) (i : Fin d) {v : ι → ℂ} {r : ℝ}
    (hr : R.X i i *ᵥ v = (r : ℂ) • v) :
    R.X i i *ᵥ (R.step p *ᵥ v) = ((r + change p i : ℝ) : ℂ) • (R.step p *ᵥ v) := by
  rw [mulVec_mulVec, sub_eq_iff_eq_add.mp (R.step_shift p i), add_mulVec,
    smul_mulVec, ← mulVec_mulVec, hr, mulVec_smul, Complex.ofReal_add, add_smul, add_comm]

lemma power_eigen (p : Transfer d a) (i : Fin d) {v : ι → ℂ} {r : ℝ}
    (hr : R.X i i *ᵥ v = (r : ℂ) • v) (m : ℕ) :
    R.X i i *ᵥ ((R.step p ^ m) *ᵥ v) =
      ((r + m * change p i : ℝ) : ℂ) • ((R.step p ^ m) *ᵥ v) := by
  induction m with
  | zero => simpa using hr
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, R.step_eigen p i ih, Nat.cast_succ, add_mul, one_mul,
      add_assoc]

lemma create_eigen (i : Fin d) (L : List (Transfer d a)) :
    ∃ r : ℝ, R.X i i *ᵥ R.create L = (r : ℂ) • R.create L := by
  induction L with
  | nil => rw [R.create_nil]; exact ⟨_, R.toPrimitive.highest.diag i⟩
  | cons p L ih =>
    obtain ⟨r, hr⟩ := ih
    rw [R.create_cons]
    exact ⟨_, R.step_eigen p i hr⟩

lemma extract_step {p : Transfer d a} {L : List (Transfer d a)} (hp : p ∈ L) :
    ∃ v : ι → ℂ, R.create L = R.step p *ᵥ v := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    rw [R.create_cons]
    rcases List.mem_cons.mp hp with h | h
    · subst p
      exact ⟨_, rfl⟩
    obtain ⟨v,hv⟩ := ih h
    exact ⟨R.step q *ᵥ v, by rw [hv, mulVec_mulVec, (R.step_commute q p).eq, ← mulVec_mulVec]⟩

lemma no_arrival (i : Fin d) (hi : a ≤ i.val) (L : List (Transfer d a))
    (h : ∀ p ∈ L, p.dst ≠ i) : R.X i i *ᵥ R.create L = 0 := by
  induction L with
  | nil => rw [R.create_nil, R.hw.outside i hi]
  | cons p L ih =>
    have h₁ := (h p List.mem_cons_self).symm
    have h₂ : i ≠ p.src := fun e => by rw [e] at hi; exact p.inside.not_ge hi
    have hc := R.step_shift p i
    simp only [change, ite_eq_right h₁, ite_eq_right h₂, sub_zero, Complex.ofReal_zero,
      zero_smul, sub_eq_zero] at hc
    rw [R.create_cons, mulVec_mulVec, hc, ← mulVec_mulVec,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), mulVec_zero]

lemma occupation_zero {F : (ι → ℂ) →ₗ[ℂ] ℂ} (i : Fin d) (hi : a ≤ i.val)
    (hz : ∀ l : Fin d, l.val < a → ∀ v, F (R.X l i *ᵥ v) = 0)
    {L : List (Transfer d a)} (hL : F (R.create L) ≠ 0) : R.X i i *ᵥ R.create L = 0 := by
  apply R.no_arrival i hi
  intro p hp he
  obtain ⟨v,hv⟩ := R.extract_step hp
  apply hL
  rw [hv, step, he, hz p.src p.inside]

end Kpz.Profile.Scatter.RectangleModule
