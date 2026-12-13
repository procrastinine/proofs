module

public import Mbl.Heisenberg.Thermal.Separated

/-!
# Conditioning through successive spatial layers

Given a local observable and a test far away, split the system somewhere
in the gap. The new conditional expectation is a convex combination of
an unconditioned term and the expectation with another positive test.
Localization of the two factors near the cuts gives a quantitative error.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ : Finset ℤ} {P A B C U V : Op Λ} {L M : ℝ}
    {p : ℤ} {r d m q : ℕ} {family : Set (Op Λ)}

/-- Locations of the two interactions crossing the boundary of a region. -/
def edges (p : ℤ) (q m : ℕ) : Finset ℤ :=
  region (p-q-1) (1+m) ∪ region (p+q) (1+m)

/-- Removing two bonds leaves the family invariant. Only members of the
family are needed in the iteration. -/
def CanSplit (family : Set (Op Λ)) (M : ℝ) : Prop :=
  ∀ ⦃P⦄, P ∈ family → ∀ (p : ℤ) (q : ℕ), ∃ X V : Op Λ,
    X ∈ family ∧ X ≠ 0 ∧ Separates (region p q) X ∧
    LocalFactor (edges p q) M V ∧ P = X * V

lemma inner_gap : Disjoint (region p d) (edges p (d+m+3) m) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [edges,mem_union,mem_region] at hi hi'
  omega

lemma outer_gap : edges p (d+m+3) m ⊆ region p (d+(2*m+6)) := by
  intro i hi
  simp only [edges,mem_union,mem_region] at hi ⊢
  omega

lemma crossing_probe (hM : 1 ≤ M) (hP : P ≠ 0) (hs : Separates (region p (d+m+3)) P)
    (hv : LocalFactor (edges p (d+m+3)) M V)
    (ha : Supported (region p d) A) (hA : ‖A‖ ≤ 1)
    (hb : Outside (region p (d+(2*m+6))) B) (ht : Test L B) :
    ∃ Y : Op Λ, Test (expansion M * L) Y ∧ Outside (region p d) Y ∧
      |probe (P*V) A B - (fraction M * probe P A 1 + (1-fraction M) * probe P A Y)| ≤
        4 * M^4 * L * Real.exp (-(m:ℝ)) := by
  obtain ⟨U,hu,hU,he⟩ := hv.approx m
  have hc := hb.commute (hu.mono outer_gap)
  have hd : Outside (region p d) U := ⟨_,inner_gap,hu⟩
  obtain ⟨S,hS,hB',hU'⟩ := (hb.mono (region_mono _ (by omega : d ≤ d+(2*m+6)))).pair hd
  obtain ⟨Y,hy,hys,heq⟩ := ht.contract hU hM hc hB' hU' hP A
  have h₀ := hs.probe hP (ha.mono (region_mono _ (by omega)))
    (hb.mono (region_mono _ (by omega))) ht
  rw [h₀] at heq
  refine ⟨Y,hy,⟨_,hS,hys⟩,?_⟩
  rw [probe_mul,← heq,abs_sub_comm]
  exact ht.approx hU hv.exact hM hc he hP hA

private lemma transfer_scalar {a b c u v R δ θ : ℝ}
    (ha : |a-(θ*c+(1-θ)*u)| ≤ δ) (hb : |b-(θ*c+(1-θ)*v)| ≤ δ)
    (hθ : θ ≤ 1) (hu : |u-v| ≤ R) : |a-b| ≤ 2*δ + (1-θ)*R := by
  have hv := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hθ)
  rw [← abs_of_nonneg (sub_nonneg.mpr hθ),← abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ)] at hv
  rw [abs_le] at ha hb hv ⊢
  constructor <;> linarith

private lemma losses (hM : 1 ≤ M) (hL : 0 ≤ L) (k m : ℕ) :
    2 * (4 * M^4 * L * Real.exp (-(m:ℝ))) +
      (1-fraction M) * (2 * (1-fraction M)^k +
        expansion M * L * (8 * expansion M)^k * Real.exp (-(m:ℝ))) ≤
      2 * (1-fraction M)^(k+1) + L * (8 * expansion M)^(k+1) * Real.exp (-(m:ℝ)) := by
  have hm := expansion_one hM
  have hp := zero_le_one.trans hm
  have hf : 1 - fraction M ≤ 1 := sub_le_self _ (fraction_pos hM).le
  have ht := mul_le_mul_of_nonneg_right hf
    (show 0 ≤ expansion M * L * (8 * expansion M)^k * Real.exp (-(m:ℝ)) by positivity)
  have he := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := k) (by linarith : 1 ≤ 8*expansion M))
    (show 0 ≤ expansion M * L * Real.exp (-(m:ℝ)) by positivity)
  rw [show 4*M^4 = 2*expansion M by unfold expansion; ring, pow_succ,pow_succ (8*_)]
  linarith [show 0 ≤ expansion M * L * Real.exp (-(m:ℝ)) by positivity]

theorem CanSplit.diameter (h : CanSplit family M) (hM : 1 ≤ M) (k m : ℕ)
    (hA : ‖A‖ ≤ 1) (ha : Supported (region p r) A) (hP : P ∈ family)
    (hb : Outside (region p (r+k*(2*m+6))) B) (ht : Test L B)
    (hc : Outside (region p (r+k*(2*m+6))) C) (ht' : Test L C) :
    |probe P A B - probe P A C| ≤
      2 * (1-fraction M)^k + L * (8 * expansion M)^k * Real.exp (-(m:ℝ)) := by
  have hL := (norm_nonneg _).trans ht.norm
  induction k generalizing P B C L with
  | zero =>
    have h₁ := (probe_bound P A ht.nonneg).trans hA
    have h₂ := (probe_bound P A ht'.nonneg).trans hA
    refine (abs_sub _ _).trans ?_
    rw [pow_zero, pow_zero, mul_one,mul_one]
    linarith [mul_nonneg hL (Real.exp_pos (-(m:ℝ))).le]
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hb hc
    obtain ⟨X,V,hX,hX',hs,hv,rfl⟩ := h hP p (r+k*(2*m+6)+m+3)
    have ha' := ha.mono (region_mono p (Nat.le_add_right r (k*(2*m+6))))
    obtain ⟨Y,hY,hY',eY⟩ := crossing_probe hM hX' hs hv ha' hA hb ht
    obtain ⟨Z,hZ,hZ',eZ⟩ := crossing_probe hM hX' hs hv ha' hA hc ht'
    have hi := ih hX hY' hY hZ' hZ ((norm_nonneg _).trans hY.norm)
    exact (transfer_scalar eY eZ (fraction_lt hM).le hi).trans (losses hM hL k m)

end Mbl.Heisenberg.Thermal
