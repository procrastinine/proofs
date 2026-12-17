import Kpz.ThermalState.BlockStationary

/-!
# Stationary averages for general local observables

A local matrix may be given as an arbitrary finite linear combination
of tensor products. Each contraction of this sum uses a single common
choice of the block through the first site. Taking a product basis
also gives a formula for an arbitrary matrix, without a specified
decomposition.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows
variable (η : Bond d) (β : ℝ) (S : Scale (Z η β)) {x : Word d}

theorem continuation_mass (hx : Stops x n) :
    HasSum (fun j => ((law η β S).w j:ℂ) * contracted η β x (0,j)) (continuation η β x) := by
  have hs : Summable (fun j => ((law η β S).w j:ℂ) * contracted η β x (0,j)) := by
    apply Summable.of_norm_bounded
      ((law η β S).normalized.summable.mul_right (wordBound x n * substringBound x n))
    intro j
    rw [norm_mul, Complex.norm_of_nonneg ((law η β S).wpos _).le]
    exact mul_le_mul_of_nonneg_left (norm_contracted η β hx _) ((law η β S).wpos _).le
  have e : continuation η β x = ∑' j, ((law η β S).w j:ℂ) * contracted η β x (0,j) := by
    rw [continuation_step η β S hx]
    simp only [contracted, part, zero_add, mul_assoc]
  rw [e]
  exact hs.hasSum

variable {ι : Type*} (s : Finset ι) (z : ι → ℂ) (u : ι → Word d)

theorem continuation_mixture (hx : ∀ i ∈ s, Stops (u i) n) :
    HasSum (fun j => ((law η β S).w j:ℂ) * ∑ i ∈ s, z i * contracted η β (u i) (0,j))
      (∑ i ∈ s, z i * continuation η β (u i)) := by
  refine (hasSum_sum (s := s) (fun i hi =>
    (continuation_mass η β S (hx i hi)).mul_left (z i))).congr_fun fun j => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem bulkValue_mixture (A : ι → Obs d (n+1)) :
    bulkValue η β (∑ i ∈ s, z i • A i) = ∑ i ∈ s, z i * bulkValue η β (A i) := by
  apply tendsto_nhds_unique (window_tendsto η β _)
  have h := tendsto_finsetSum s fun i _ => (window_tendsto η β (A i)).const_mul (z i)
  exact h.congr' (Eventually.of_forall fun m => by
    simp only [openWindow, map_sum, map_smul, gibbs_sum, gibbs_smul])

theorem stationary_mixture (hx : ∀ i ∈ s, Stops (u i) (n+1)) :
    HasSum (fun p => ((law η β S).joint p:ℂ) * ∑ i ∈ s, z i * contracted η β (u i) p)
      (bulkValue η β (∑ i ∈ s, z i • word (u i) 0 (n+1))) := by
  rw [bulkValue_mixture]
  refine (hasSum_sum (s := s) (fun i hi =>
    (stationary_mass η β S (hx i hi)).mul_left (z i))).congr_fun fun p => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Extend an interval basis word by the identity to the right. -/
def basisWord (v : Fin n → Lt d) : Word d := fun j => if h : j < n then fL (v ⟨j,h⟩) else 1

omit [NeZero d] in
theorem basisWord_stops (v : Fin n → Lt d) : Stops (basisWord v) n :=
  fun _ hj => dite_eq_right (not_lt.mpr hj)

omit [NeZero d] in
theorem basisWord_eq (v : Fin n → Lt d) : word (basisWord v) 0 n = Fv v := by
  simp [word, Fv, basisWord]

theorem decompose_words (A : Obs d n) : ∑ v, cf v A • word (basisWord v) 0 n = A := by
  simp_rw [basisWord_eq]
  exact complete A

/-- The conditional expectation for any local matrix at fixed margins
of its first block. -/
def conditional (A : Obs d n) (p : ℕ × ℕ) : ℂ :=
  ∑ v, cf v A * contracted η β (basisWord v) p

theorem stationary_matrix (A : Obs d (n+1)) :
    HasSum (fun p => ((law η β S).joint p:ℂ) * conditional η β A p) (bulkValue η β A) := by
  have h := stationary_mixture η β S univ (fun v => cf v A) basisWord
    (fun v _ => basisWord_stops v)
  rw [decompose_words] at h
  exact h

end Kpz.ThermalState.Block
