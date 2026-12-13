module

public import Mbl.Jacobi.Poles
public import Mbl.Probability.JetReal

/-!
# Residues and mixed spectral derivatives

Work over a commutative real algebra with resolvent factors at the
base eigenvalues. Contract a differentiated row of the inverse with
one column of a differentiated spectral projection. Every derivative
of the energy in the denominator introduces a higher pole and hence
vanishes under the residue functional.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace Mbl.Jacobi

open Probability Probability.Jet

variable {I R α : Type*} [Fintype I] [DecidableEq α] [CommRing R] [Algebra ℝ R]

local notation "ι" => algebraMap ℝ R

/-- The differentiated left inverse identity, for a single row y and
the requested sets of derivative labels. -/
def InverseRow (z : R) (H : Finset α → Matrix I I ℝ) (y : I) (T : Finset α)
    (r : Finset α → (I → ℝ) →ₗ[ℝ] R) : Prop :=
  ∀ S ⊆ T, ∀ v : I → ℝ,
    z * r S v - pair (fun U V => r U (H V *ᵥ v)) S = if S = ∅ then ι (v y) else 0

namespace InverseRow

variable {H : Finset α → Matrix I I ℝ} {y : I} {T : Finset α}
    {r : Finset α → (I → ℝ) →ₗ[ℝ] R} {Q : Finset α → I → ℝ} {E : Finset α → ℝ}
    {z : R}

/-- Contract a row with a column using the full mixed product rule. -/
def contract (r : Finset α → (I → ℝ) →ₗ[ℝ] R) (Q : Finset α → I → ℝ) :=
  pair (fun U V => r U (Q V))

private lemma transfer (hr : InverseRow z H y T r) {S : Finset α} (hs : S ⊆ T)
    (Q : Finset α → I → ℝ) :
    z * contract r Q S - pair (fun U V => r U (pair (fun A B => H A *ᵥ Q B) V)) S = ι (Q S y) := by
  have hh : pair (fun U V => r U (pair (fun A B => H A *ᵥ Q B) V)) S =
      pair (fun W B => pair (fun U A => r U (H A *ᵥ Q B)) W) S := by
    rw [Jet.assoc S (fun U A B => r U (H A *ᵥ Q B))]
    simp only [pair, map_sum]
  rw [hh, contract, pair_mul, pair_sub, ← pair_left_zero S (fun V => ι (Q V y))]
  exact pair_congr fun U hu V _ => hr U (hu.trans hs) (Q V)

lemma spectral (hr : InverseRow z H y T r)
    (hq : ∀ S, pair (fun A B => H A *ᵥ Q B) S = pair (fun A B => E A • Q B) S)
    {S : Finset α} (hs : S ⊆ T) :
    z * contract r Q S = ι (Q S y) + pair (fun A B => ι (E A) * contract r Q B) S := by
  have hh := hr.transfer hs Q
  simp_rw [hq] at hh
  rw [sub_eq_iff_eq_add] at hh
  rw [hh]
  congr 1
  have hh' := Jet.swap S (fun U A B => ι (E A) * r U (Q B))
  have hs (x : ℝ) (w : R) : x • w = ι x * w := Algebra.smul_def x w
  simpa only [contract, pair, map_sum, map_smul, hs, mul_sum] using hh'

variable {e d : I → ℝ} (P : Poles e d R)

lemma regular (hr : InverseRow P.z H y T r)
    (hq : ∀ S, pair (fun A B => H A *ᵥ Q B) S = pair (fun A B => E A • Q B) S)
    (i : I) (he : E ∅ = e i) {S : Finset α} (hs : S ⊆ T) :
    (P.z - ι (e i)) * contract r Q S = ι (Q S y) +
      ∑ U ∈ S.powerset.erase ∅, ι (E U) * contract r Q (S \ U) := by
  rw [sub_mul, hr.spectral hq hs, pair, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),
    sdiff_empty, he]
  ring

lemma residue (hr : InverseRow P.z H y T r)
    (hq : ∀ S, pair (fun A B => H A *ᵥ Q B) S = pair (fun A B => E A • Q B) S)
    (i : I) (he : E ∅ = e i) {S : Finset α} (hs : S ⊆ T) (k : ℕ) :
    P.L (P.g i ^ k * contract r Q S) = if k = 0 then d i * Q S y else 0 := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    have ht : P.g i ^ k * contract r Q S =
        P.g i ^ (k+1) * ((P.z - ι (e i)) * contract r Q S) := by
      rw [pow_succ, mul_assoc (P.g i ^ k), ← mul_assoc (P.g i), mul_comm (P.g i),
        P.inv, one_mul]
    rw [ht, hr.regular P hq i he hs, mul_add, map_add, Finset.mul_sum, map_sum,
      sum_eq_zero, add_zero]
    · rw [mul_comm, P.scalar]
      cases k with
      | zero => rw [pow_one, P.simple, ite_eq_left rfl, mul_comm]
      | succ k => rw [P.higher, mul_zero, ite_eq_right (Nat.succ_ne_zero k)]
    · intro U hU
      obtain ⟨hn,hu⟩ := mem_erase.mp hU
      have hlt := sdiff_ssubset (mem_powerset.mp hu) (nonempty_iff_ne_empty.mpr hn)
      rw [mul_left_comm, P.scalar, ih _ hlt (sdiff_subset.trans hs) (k+1),
        ite_eq_right (Nat.succ_ne_zero k), mul_zero]


variable [DecidableEq I]

private lemma contraction_sum {Q : I → Finset α → I → ℝ}
    (h : ∀ U, ∑ i, Q i U = if U = ∅ then Pi.single y 1 else 0) (S : Finset α) :
    (∑ i, contract r (Q i) S) = r S (Pi.single y 1) := by
  have hh : (∑ i, contract r (Q i) S) =
      pair (fun U V => r U (∑ i, Q i V)) S := by
    simp only [contract, pair, map_sum]
    exact sum_comm
  rw [hh, ← pair_right_zero S (fun U => r U (Pi.single y 1))]
  refine pair_congr fun U _ V _ => ?_
  rw [h]
  split <;> simp

/-- The residue of the tested diagonal entry of the resolvent gives
the mixed derivative of the signed energy with one extra derivative
at the selected site. -/
theorem energy {A : Matrix I I ℝ} {C : α → Matrix I I ℝ}
    (p : I → JetState (affine (A.map Complex.ofReal) (fun a => (C a).map Complex.ofReal)))
    (hr : InverseRow P.z (affine A C) y T r)
    (hA : (A.map Complex.ofReal).IsHermitian) (hC : ∀ a, ((C a).map Complex.ofReal).IsHermitian)
    (hs : Function.Injective e) (he : ∀ i, (p i).energy ∅ = e i)
    {a : α} (ha : a ∉ T) (hy : (C a).map Complex.ofReal = Matrix.single y y 1) :
    ∑ i, d i * (p i).energy (insert a T) = P.L (r T (Pi.single y 1)) := by
  have he' : Function.Injective fun i => (p i).energy ∅ := by
    intro i j hij
    exact hs (by simpa only [he] using hij)
  let Q (i : I) := (p i).realColumn y
  have hc : ∀ S, ∑ i, Q i S = if S = ∅ then Pi.single y 1 else 0 :=
    JetState.real_column_complete (affine_hermitian hA hC) he' y
  rw [← contraction_sum (r := r) hc T, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh := hr.residue P ((p i).real_column_eigen (affine_real A C) y) i (he i)
    (Subset.refl T) 0
  rw [pow_zero, one_mul, ite_eq_left rfl] at hh
  rw [(p i).energy_column hA hC ha hy]
  exact hh.symm

end InverseRow

end Mbl.Jacobi
