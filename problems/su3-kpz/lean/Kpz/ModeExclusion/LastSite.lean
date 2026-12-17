import Kpz.Rows.ChargeRow

/-!
# Multiplication by a fresh site in the tracial Hilbert space

For a vector on the strict past of a site, append the one-site matrix in the
Weyl word basis. Inner products factor at a common last site. Centered
increments at distinct last sites are orthogonal.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

/-- Append a Weyl letter by permuting coefficients. -/
def writeLetter (x : ℤ) (a : Lt d) : Hs d ≃ₗᵢ[ℂ] Hs d :=
  reix (Equiv.subRight (Finsupp.single x a))

/-- Tensor product of a vector on the strict past of `x` with a new site matrix. -/
def fresh (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) (v : Hs d) : Hs d :=
  ∑ a : Lt d, (qv q x) (Finsupp.single x a) • writeLetter x a v

private lemma letter_support (hv : v ∈ HL (Set.Iic (x-1))) {a : Lt d} {u : Word d}
    (h : writeLetter x a v u ≠ 0) : u x = a ∧ SuppIn (Set.Iic x) u := by
  have hs : SuppIn (Set.Iic (x-1)) (u - Finsupp.single x a) := by
    by_contra h'
    exact h (hv _ h')
  constructor
  · have e := apply_eq_zero_of_suppIn hs (x := x) (by simp)
    simpa [sub_eq_zero] using e
  · intro j hj
    by_contra hj'
    simp only [Set.mem_Iic, not_le] at hj'
    have e := apply_eq_zero_of_suppIn hs (x := j) (by simp; omega)
    simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hj'.ne', sub_zero] at e
    exact Finsupp.mem_support_iff.mp (mem_coe.mp hj) e

lemma letter_inner (hv : v ∈ HL (Set.Iic (x-1))) (hw : w ∈ HL (Set.Iic (x-1))) (a b : Lt d) :
    ⟪writeLetter x a v, writeLetter x b w⟫_ℂ = if a = b then ⟪v,w⟫_ℂ else 0 := by
  split_ifs with e
  · subst b
    exact (writeLetter x a).inner_map_map v w
  · apply inner_eq_zero_of
    intro u
    by_contra! ht
    exact e ((letter_support hv ht.1).1.symm.trans (letter_support hw ht.2).1)

lemma qv_singletons (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) (v : Hs d) :
    ⟪qv q x,v⟫_ℂ = ∑ a : Lt d, conj ((qv q x) (Finsupp.single x a)) * v (Finsupp.single x a) := by
  rw [inner_eq_sum _ _ (univ.image (Finsupp.single x)), sum_image]
  · exact fun a _ b _ h => by simpa using congrArg (fun u : Word d => u x) h
  · intro u hu
    refine qv_mem x u fun hs => hu (mem_image.mpr ⟨u x,mem_univ _,?_⟩)
    refine Finsupp.ext fun j => ?_
    by_cases hj : j = x
    · subst j; simp
    rw [Finsupp.single_eq_of_ne hj,apply_eq_zero_of_suppIn hs]
    simp only [Iv, Set.mem_ofPred_eq]
    omega

lemma fresh_inner (hv : v ∈ HL (Set.Iic (x-1))) (hw : w ∈ HL (Set.Iic (x-1)))
    (q r : Matrix (Fin d) (Fin d) ℂ) :
    ⟪fresh q x v,fresh r x w⟫_ℂ = ⟪qv q x,qv r x⟫_ℂ * ⟪v,w⟫_ℂ := by
  rw [fresh,fresh,sum_inner,qv_singletons,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_sum, sum_eq_single a]
  · rw [inner_smul_left, inner_smul_right,letter_inner hv hw,ite_eq_left rfl,mul_assoc]
  · intro b _ hb
    rw [inner_smul_left, inner_smul_right,letter_inner hv hw,ite_eq_right hb.symm,mul_zero,mul_zero]
  · simp

/-- An increment whose last nontrivial letter occurs at `x`. -/
def Last (x : ℤ) (v : Hs d) : Prop := ∀ u, v u ≠ 0 → Rm x u

lemma Last.orthogonal (hv : Last x v) (hw : Last y w) (hxy : x ≠ y) : ⟪v,w⟫_ℂ = 0 := by
  apply inner_eq_zero_of
  intro u
  by_contra! ht
  exact hxy ((hv u ht.1).unique (hw u ht.2))

lemma last_fresh (hv : v ∈ HL (Set.Iic (x-1))) (hq : trace q = 0) :
    Last x (fresh q x v) := by
  intro u hu
  rw [fresh,← inner_ew_left,inner_sum] at hu
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hu
  rw [inner_smul_right,inner_ew_left] at ha
  have hs := letter_support hv (right_ne_zero_of_mul ha)
  refine ⟨?_,hs.2⟩
  rw [hs.1]
  intro he
  have he' := qv_support hq (left_ne_zero_of_mul ha)
  simp [he] at he'

end Kpz.ModeExclusion.Microscopic
