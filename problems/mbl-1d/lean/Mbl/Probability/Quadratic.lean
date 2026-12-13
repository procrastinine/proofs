module

public import Mbl.Probability.SmoothFill
public import Mbl.Probability.JetPhysical

/-!
# Higher responses of subset sums for a Hermitian family

Passing to the space of occupation configurations costs dimension 2ⁿ for
an n-dimensional system. All choices of the occupation pattern are then
tested at once. There is no assumption on coincidences among subset sums,
on the phases in the matrix, or on its sparsity pattern.
-/

@[expose] public section
noncomputable section

open Finset Matrix Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal Matrix.Norms.L2Operator

namespace Mbl.Probability

open Jet Memory.Ising Mbl.Localization

universe u

namespace Occupied

variable {I α ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]

/-- Choose an ordering to build the occupation representation. -/
def index (i : ι) : ℤ := (Fintype.equivFin ι i).val

omit [DecidableEq ι] in
lemma index_injective : Injective (index (ι := ι)) := by
  intro i j h
  unfold index at h
  exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast h :
    (Fintype.equivFin ι i).val = (Fintype.equivFin ι j).val))

def algebra (ι : Type*) [Fintype ι] [DecidableEq ι] : CAR ι (Spin.Operator ι) :=
  Spin.fermions index_injective

lemma vacuum : (algebra ι).Vacuum (Spin.vacuum ι) :=
  ⟨Spin.vacuum_unit, Spin.vacuum_empty index_injective⟩

/-- A common linear shift, whose value need not be small. Constant
shifts are included by changing the center of the tested interval. -/
def scalar (r x : I → ℝ) := ∑ i, x i * r i

lemma scalar_line (r x : I → ℝ) (i : I) (t : ℝ) :
    scalar r (update x i t) = scalar r x + (t - x i) * r i := by
  rw [← sub_eq_iff_eq_add', scalar, scalar, ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ _), update_self, sub_mul]
  intro j _ hj
  rw [update_of_ne hj, sub_self]

def operator (H : Matrix ι ι ℂ) (c : ℝ) : Spin.Operator ι :=
  (algebra ι).complexLift H + (c : ℂ) • (1 : Spin.Operator ι)

lemma operator_hermitian {H : Matrix ι ι ℂ} (h : H.IsHermitian) (c : ℝ) :
    (operator H c).IsHermitian := by
  change star (operator H c) = _
  rw [operator, star_add, CAR.complexLift_star, h.eq, star_smul, star_one,
    Complex.star_def, Complex.conj_ofReal]

lemma operator_line (H B : Matrix ι ι ℂ) (c b t : ℝ) :
    operator (H + (t : ℂ) • B) (c + t * b) =
      operator H c + (t : ℂ) • operator B b := by
  simp only [operator, CAR.complexLift_add, CAR.complexLift_smul, Complex.ofReal_add,
    Complex.ofReal_mul, add_smul, smul_add, mul_smul]
  abel

variable (L : SpectralBlock I ι) (r : I → ℝ)

def energy (x : I → ℝ) (T : Finset ι) := (∑ i ∈ T, L.levels x i) + scalar r x

def hamiltonian (x : I → ℝ) := operator (L.H x) (scalar r x)

def slope (i : I) := operator (L.B i) (r i)

lemma continuous : Continuous (hamiltonian L r) := by
  have hc := L.continuous
  unfold hamiltonian operator CAR.complexLift scalar
  fun_prop

lemma hermitian (x : I → ℝ) : (hamiltonian L r x).IsHermitian :=
  operator_hermitian (L.hermitian x) _

omit [Fintype I] in
lemma slope_hermitian (i : I) : (slope L r i).IsHermitian :=
  operator_hermitian (L.slope_hermitian i) _

lemma line (x : I → ℝ) (i : I) (t : ℝ) :
    hamiltonian L r (update x i t) = hamiltonian L r x + ((t - x i : ℝ) : ℂ) • slope L r i := by
  rw [hamiltonian, L.line, scalar_line, operator_line]
  rfl

variable {L} {x : I → ℝ} {T : Finset ι}

theorem smooth (hs : ∀ i ∈ T, L.SimpleAt x i) {n : ℕ∞ω} (hn : n ≠ 0) :
    ContDiffAt ℝ n (fun y => energy L r y T) x ∧
    ∃ v : (I → ℝ) → Bits ι → ℂ,
      (∀ i, ContDiffAt ℝ n (fun y => v y i) x) ∧
      (∀ᶠ y in 𝓝 x, star (v y) ⬝ᵥ v y = 1) ∧
      ∀ y, hamiltonian L r y *ᵥ v y = (energy L r y T : ℂ) • v y := by
  obtain ⟨he,v,hv,hu,hg⟩ := HasLevels.smooth_fill (algebra ι) vacuum L.spectrum
    (L.contDiffAt_entry _ x) hn T (fun i _ => (L.continuous_levels i).continuousAt) hs
  refine ⟨he.add ?_,v,hv,hu,fun y => ?_⟩
  · unfold scalar
    fun_prop
  · rw [hamiltonian, operator, add_mulVec, hg, smul_mulVec, one_mulVec, energy,
      Complex.ofReal_add, add_smul]

variable [Fintype α] [LinearOrder α] [Nonempty α]

theorem jet (d : α → I) (hs : ∀ i ∈ T, L.SimpleAt x i) :
    ∃ p : JetState (affine (hamiltonian L r x) (fun a => slope L r (d a))),
      ∀ S, p.energy S = mixed (axes d) (fun y => energy L r y T) S x := by
  have hn : (Fintype.card α : ℕ∞ω) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨he,v,hv,hu,ha⟩ := smooth r hs hn
  have hl (a : α) (y : I → ℝ) (t : ℝ) : hamiltonian L r (y + t • axes d a) =
      hamiltonian L r y + (t : ℂ) • slope L r (d a) := by
    rw [axes_line, line, add_sub_cancel_right]
  exact ⟨JetState.of_mixed hl he hv hu (Eventually.of_forall ha), fun _ => rfl⟩



variable {τ : Type*} [Fintype τ] {J : τ → Type u} [∀ a, Fintype (J a)]
    [∀ a, DecidableEq (J a)] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞}

omit [Nonempty α] in
/-- All subset sums in all factors at once. Frequencies may include a
linear term in the same disorder coordinates as the Hamiltonians. -/
theorem subset_mixed_measure (P : ∀ a, SpectralBlock I (J a)) (b : τ → ℝ)
    (r : τ → I → ℝ) (d : α → I) (S : Finset α) (hS : S.Nonempty)
    (hμ : ∀ j ∈ S, ConditionalBound μ (d j) q) (c : ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | ∃ T : ∀ a, Finset (J a), (∀ a i, i ∈ T a → (P a).SimpleAt x i) ∧
      |(∑ a, b a * energy (P a) (r a) x (T a)) - c| ≤ δ ∧
      η ≤ |mixed (axes d) (fun y => ∑ a, b a * energy (P a) (r a) y (T a)) S x|} ≤
      2 * totalCost (2 ^ ∑ a, Fintype.card (J a)) S.card *
        q (8 * (δ / η) ^ (S.card : ℝ)⁻¹) := by
  let : Nonempty α := hS.to_subtype.map Subtype.val
  have hn : (Fintype.card α : ℕ∞ω) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (∏ a, Fintype.card (Bits (J a))) = 2 ^ ∑ a, Fintype.card (J a) := by
    simp [Bits, prod_pow_eq_pow_sum]
  rw [← hc]
  refine (measure_mono ?_).trans (jet_sum_detected_measure
    (H := fun a => hamiltonian (P a) (r a)) (C := fun a j => slope (P a) (r a) (d j))
    (fun a => continuous _ _) (fun a => hermitian _ _) (fun a j => slope_hermitian _ _ _)
    d S hS hμ (fun a j _ x => line _ _ x (d j)) b c hδ hη)
  rintro x ⟨T,hs,hg,hr⟩
  choose p hp using fun a => jet (r a) d (hs a)
  rw [mixed_weighted (u := fun a y => energy (P a) (r a) y (T a)) (axes d) S b
    (fun a => (smooth (r a) (hs a) hn).1)] at hr
  exact ⟨p,by simpa only [hp, mixed_empty] using hg,by simpa only [hp] using hr⟩

end Occupied

end Mbl.Probability
