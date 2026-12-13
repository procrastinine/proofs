module

public import Mbl.LateTime.LocalBound
public import Mbl.Memory.Support

/-!
# Factorization on disjoint neighborhoods

For the normalized trace on a product space, local observables on
disjoint sets of sites factor exactly. Apply this to the squares of
the first commutators. All quantities entering the resulting bound
can be estimated separately in the two neighborhoods.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl

open Memory Memory.Ising Memory.ProductSystem

variable {I : Type*} {σ : I → Type*} {S T : Finset I} {A B : Op σ}

namespace Memory.ProductSystem

theorem OnSites.adjoint (ha : OnSites S A) : OnSites S (star A) where
  support x y h := by
    have hh : A y x ≠ 0 := by
      intro hz
      exact h (by rw [star_eq_conjTranspose,conjTranspose_apply,hz,star_zero])
    exact (ha.support y x hh).symm
  fixed g hg x y := by simp only [star_eq_conjTranspose,conjTranspose_apply,ha.fixed g hg]

variable [DecidableEq I] [∀ i, DecidableEq (σ i)]

omit [DecidableEq I] in
theorem OnSites.same_diagonal (h : OnSites S A) (x y : Config σ)
    (he : ∀ i ∈ S, x i = y i) : A x x = A y y := by
  let g : Relabel σ := fun i => Equiv.swap (x i) (y i)
  have hg (i) (hi : i ∈ S) (v) : g i v = v := by simp [g,he i hi]
  have hx : relabel g x = y := by funext i; simp [relabel,g]
  simpa only [hx] using (h.fixed g hg x x).symm

/-- Exchange the exterior sites of two configurations. -/
def swapExterior (S : Finset I) : Equiv.Perm (Config σ × Config σ) :=
  let f := fun p : Config σ × Config σ =>
    ((fun i => if i ∈ S then p.1 i else p.2 i),
     (fun i => if i ∈ S then p.2 i else p.1 i))
  have hf : Function.Involutive f := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [f,hi]
  ⟨f,f,hf,hf⟩

variable [Fintype I] [∀ i, Fintype (σ i)]

theorem OnSites.trace_mul (ha : OnSites S A) (hb : OnSites T B) (hst : Disjoint S T) :
    (Fintype.card (Config σ) : ℂ) * trace (A*B) = trace A * trace B := by
  let f := fun p : Config σ × Config σ => (A*B) p.1 p.1
  have he (p : Config σ × Config σ) :
      f (swapExterior S p) = A p.1 p.1 * B p.2 p.2 := by
    let z := (swapExterior S p).1
    have ha' := ha.same_diagonal z p.1 (fun i hi => ite_eq_left hi)
    have hb' := hb.same_diagonal z p.2 (fun i hi => ite_eq_right (disjoint_right.mp hst hi))
    change (A*B) z z = _
    rw [ha.disjoint_mul hb hst]
    simpa only [ite_self] using congrArg₂ (· * ·) ha' hb'
  have hh := (Equiv.sum_comp (swapExterior S) f).symm
  simp_rw [he] at hh
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  simp only [f, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul] at hh
  exact hh

end Memory.ProductSystem

namespace LateTime

variable [DecidableEq I] [∀ i, DecidableEq (σ i)] [Fintype I] [∀ i, Fintype (σ i)]
    {H U : Op σ} {E : Config σ → ℝ}

theorem normalizedTrace_disjoint (ha : OnSites S A) (hb : OnSites T B)
    (hst : Disjoint S T) (hh : A.IsHermitian) :
    normalizedTrace (A*B) = normalizedTrace A * normalizedTrace B := by
  have ht : star A.trace = A.trace := by
    rw [← trace_conjTranspose, ← star_eq_conjTranspose,hh.star_eq]
  have hi := Complex.conj_eq_iff_im.mp ht
  have hd := congrArg Complex.re (ha.trace_mul hb hst)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, hi,
    zero_mul, sub_zero] at hd
  unfold normalizedTrace
  cases isEmpty_or_nonempty (Config σ) with
  | inl h => simp
  | inr h =>
    have hc : (Fintype.card (Config σ) : ℝ) ≠ 0 := by positivity
    field_simp
    linarith only [hd]

theorem disjoint_speed (ha : OnSites S (commutator H A))
    (hb : OnSites T (commutator H B)) (hst : Disjoint S T) :
    normalizedTrace (speedSq H A * speedSq H B) =
      hsSq (commutator H A) * hsSq (commutator H B) := by
  apply normalizedTrace_disjoint (ha.adjoint.mul ha) (hb.adjoint.mul hb) hst
  change star (star (commutator H A) * commutator H A) = _
  rw [star_mul, star_star]

theorem disjoint_lower (hU : U ∈ unitary (Op σ)) (hE : coords U H = realDiag E)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : OnSites S (commutator H A)) (hb : OnSites T (commutator H B)) (hst : Disjoint S T)
    {a b m n p q : ℝ} (ha' : 0 ≤ a) (hb' : 0 ≤ b)
    (h₁ : a ≤ hsSq (commutator H A)) (h₂ : b ≤ hsSq (commutator H B))
    (hm : ‖commutator H A‖ ≤ m) (hn : ‖commutator H B‖ ≤ n)
    (hp : ‖acceleration H A‖ ≤ p) (hq : ‖acceleration H B‖ ≤ q) :
    2 * (a*b)^4 / ((m*n)^4 * p^2 * q^2) ≤ limitingTrace U A B := by
  refine local_uniform hU hE hA hB (mul_nonneg ha' hb') ?_ ?_
  · rw [disjoint_speed ha hb hst]
    exact (mul_le_mul h₁ h₂ hb' (hsSq_nonneg _)).trans (le_abs_self _)
  · have hu := (norm_mul_le (commutator H A) (star (commutator H B)))
    rw [norm_star] at hu
    have ht := hu.trans (mul_le_mul hm hn (norm_nonneg _) ((norm_nonneg _).trans hm))
    unfold jointCost
    gcongr

/-- Uniform constants for all pairs having disjoint commutator
supports, a fixed lower trace weight, and common norm bounds. -/
theorem disjoint_uniform_otoc (hU : U ∈ unitary (Op σ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : OnSites S (commutator H A)) (hb : OnSites T (commutator H B)) (hst : Disjoint S T)
    {a m p : ℝ} (ha' : 0 ≤ a)
    (h₁ : a ≤ hsSq (commutator H A)) (h₂ : a ≤ hsSq (commutator H B))
    (hm : ‖commutator H A‖ ≤ m) (hn : ‖commutator H B‖ ≤ m)
    (hp : ‖acceleration H A‖ ≤ p) (hq : ‖acceleration H B‖ ≤ p) :
    ∃ L, HasMean (fun t => hsSq (orbit H A t * B - B * orbit H A t)) L ∧
      2 * a^8 / (m^8 * p^4) ≤ L := by
  refine ⟨_, commutator_trace hU hE h hA hB, ?_⟩
  exact le_trans (by ring_nf; exact le_rfl)
    (disjoint_lower hU hE hA hB ha hb hst ha' ha' h₁ h₂ hm hn hp hq)

end LateTime

end Mbl
