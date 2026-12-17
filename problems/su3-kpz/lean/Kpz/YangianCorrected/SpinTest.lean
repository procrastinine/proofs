import Kpz.YangianCorrected.Cartesian

/-!
# Finite spin tests in Cartesian coordinates

For any spin representation we reduce the rank-one relation for
`J = -i Z` to finite choices of local coefficients on short intervals.
Here `Z` is the sum of all ordered cross products and the correction terms.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

open Axis Finset Complex
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι A : Type*} [Ring A] [Algebra ℂ A]
namespace Cartesian


def Q (S : ℕ → Cartesian A) (m n : ℕ) := ∑ x ∈ Ico m n, S x

def pairs (S : ℕ → Cartesian A) (m n : ℕ) :=
  ∑ y ∈ Ico m n, ∑ x ∈ Ico m y, cross (S x) (S y)

omit [Algebra ℂ A] in
theorem twist_sum_left (q : Triple A) (s : Finset ι) (u : ι → Triple A) :
    twist (∑ i ∈ s, u i) q = ∑ i ∈ s, twist (u i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    cases i <;> simp [twist]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, twist_add_left, ih]

theorem double_pairs (S : ℕ → Cartesian A) (m n : ℕ) :
    double (pairs S m n) = ordered (fun i => basis (S i)) m n := by
  unfold pairs ordered total
  simp only [double_sum, double_cross, twist_sum_left]

/-- Locality and spin covariance of the actual Cartesian observables. -/
structure Family (ι A : Type*) [Ring A] [Algebra ℂ A] where
  S : ℕ → Cartesian A
  z : ι → Cartesian A
  lo : ι → ℕ
  hi : ι → ℕ
  support : ∀ i, lo i < hi i
  spin : ∀ x, Vector (S x) (S x)
  separate : ∀ x y, x < y → ∀ a b, ⁅S x a, S y b⁆ = 0
  local_site : ∀ i x, x < lo i ∨ hi i ≤ x → ∀ a b, ⁅z i a, S x b⁆ = 0
  local_term : ∀ i j, hi i ≤ lo j → ∀ a b, ⁅z i a, z j b⁆ = 0
  vector : ∀ i, Vector (Q S (lo i) (hi i)) (z i)

namespace Family
variable (C : Family ι A) {m n r : ℕ} {s : Finset ι}

def encoded : Chain ι A where
  site x := basis (C.S x)
  term i := double (C.z i)
  lo := C.lo
  hi := C.hi
  support := C.support
  spin x := (C.spin x).basis_cov
  separate x y h := basis_apart (C.separate x y h)
  local_site i x h := by
    have v := (basis_apart (C.local_site i x h)).symm.smul (-I)
    exact (v.add v).symm
  local_term i j h := by
    have v := (basis_apart (C.local_term i j h)).smul (-I)
    have u := (v.add v).symm.smul (-I)
    exact (u.add u).symm
  vector i := by
    have u := (C.vector i).double_cov
    rw [Q, basis_sum] at u
    exact u


theorem Q_one (x : ℕ) : Q C.S x (x+1) = C.S x := by
  rw [Q, sum_Ico_succ_top le_rfl, Ico_self, sum_empty, zero_add]

/-- Single-site perturbations with freely chosen coefficients can be
included among the local corrections, even if some sites are spin singlets. -/
def withShifts : Family (ι ⊕ ℕ) A where
  S := C.S
  z := Sum.elim C.z C.S
  lo := Sum.elim C.lo id
  hi := Sum.elim C.hi Nat.succ
  support
    | .inl i => C.support i
    | .inr i => Nat.lt_succ_self i
  spin := C.spin
  separate := C.separate
  local_site
    | .inl i, x, hp => C.local_site i x hp
    | .inr i, x, hp => by
      rcases hp with hp | hp
      · intro a b
        rw [← lie_skew]
        exact neg_eq_zero.mpr (C.separate x i hp b a)
      · exact C.separate i x hp
  local_term
    | .inl i, .inl j, hp => C.local_term i j hp
    | .inl i, .inr j, hp => C.local_site i j (.inr hp)
    | .inr i, .inl j, hp => by
      intro a b
      rw [← lie_skew]
      exact neg_eq_zero.mpr (C.local_site j i (.inl hp) b a)
    | .inr i, .inr j, hp => C.separate i j hp
  vector
    | .inl i => C.vector i
    | .inr i => by
      change Vector (Q C.S i (i+1)) (C.S i)
      rw [C.Q_one]
      exact C.spin i

variable [Algebra ℝ A] [SMulCommClass ℂ ℝ A]

def Z (m n : ℕ) (s : Finset ι) (c : ι → ℝ) :=
  pairs C.S m n + ∑ i ∈ s, c i • C.z i

def test (m n : ℕ) (s : Finset ι) (c : ι → ℝ) : Prop :=
  let J := level (C.Z m n s c)
  let T := basis (Q C.S m n)
  ⁅⁅J e,J f⁆,J h⁆ = (T f * J e - J f * T e) * T h

theorem test_iff (m n : ℕ) (s : Finset ι) (c : ι → ℝ) :
    C.test m n s c ↔ (C.encoded.vary c).Passes m n s := by
  change (⁅⁅_,_⁆,_⁆ = _) ↔ _
  rw [← residual_iff, Chain.passes_vary, Q, basis_sum, Z]
  have u : ∀ X Y : Cartesian A, double (X+Y) = double X + double Y := doubleHom.map_add
  simp only [u, double_pairs, double_sum, double_smul]
  rfl

/-- All real perturbations of a corrected spin charge follow from the
four samples on each of at most three corrections. Every interior cut in
a tested interval is crossed by at least one of the chosen corrections. -/
theorem finite_test (hmn : m ≤ n) (hs : ∀ i ∈ s, m ≤ C.lo i ∧ C.hi i ≤ n)
    (hw : ∀ i ∈ s, C.hi i - C.lo i ≤ r)
    (ht : ∀ a b, m ≤ a → a ≤ b → b ≤ n → b-a ≤ 3*(r-1)+1 →
      ∀ t ⊆ s, (∀ i ∈ t, a ≤ C.lo i ∧ C.hi i ≤ b) → t.card ≤ 3 →
      (∀ k, a < k → k < b → ∃ i ∈ t, C.lo i < k ∧ k < C.hi i) →
      ∀ c : ι → ℝ, (∀ i ∈ t, Sample (c i)) → C.test a b t c)
    (c : ι → ℝ) : C.test m n s c := by
  rw [C.test_iff]
  apply C.encoded.samples hmn hs hw _ c
  intro a b hma hab hbn hlen t hts hi hcard hc d hd
  rw [← C.test_iff]
  apply ht a b hma hab hbn hlen t hts hi hcard _ d hd
  intro k hak hkb
  obtain ⟨i,hit,hk⟩ := mem_biUnion.mp (hc (mem_Ioo.mpr ⟨hak,hkb⟩))
  exact ⟨i,hit,mem_Ioo.mp hk⟩

end Family
end Cartesian

end Kpz.Yangian.Corrected

