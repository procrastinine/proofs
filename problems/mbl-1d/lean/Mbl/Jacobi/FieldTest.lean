module

public import Mbl.Probability.JetIsolation
public import Mbl.Jacobi.EnergyJets

/-!
# Detecting a Jacobi summand by physical field derivatives

Two field directions select two sites. Other terms in the tested
frequency may depend on all the same fields as long as each misses at
least one of these two directions. A further direction can then probe
any diagonal or hopping in the selected Jacobi matrix.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ContDiff

namespace Mbl.Jacobi

open Probability Probability.Jet

variable {n : ℕ} {A : Chain n} {I : Type*} [Fintype I] [DecidableEq I]

/-- The sum of absolute coordinate coefficients of a direction. -/
def fieldSize (v : I → ℝ) := ∑ i, |v i|

/-- The physical directions needed for the site and hopping tests. -/
structure FieldTest (P : SpectralBlock I (Fin n)) (x y : Fin n) (u v : I → ℝ) (K : ℝ) : Prop where
  one : 1 ≤ K
  first : P.direction u = (Matrix.single x x (1:ℝ)).map Complex.ofReal
  second : P.direction v = (Matrix.single y y (1:ℝ)).map Complex.ofReal
  first_size : fieldSize u ≤ K
  second_size : fieldSize v ≤ K
  potential : ∀ i : Fin n, ∃ w : I → ℝ, fieldSize w ≤ K ∧
    P.direction w = (Matrix.single i i (1:ℝ)).map Complex.ofReal
  hopping : ∀ i j : Fin n, site j = site i + 1 → ∃ w : I → ℝ, fieldSize w ≤ K ∧
    P.direction w = (Matrix.single i j (1:ℝ) + Matrix.single j i 1).map Complex.ofReal

/-- Agreement of mixed derivatives that use both selected directions. -/
def Isolated (P : SpectralBlock I (Fin n)) (d : Fin n → ℝ)
    (u v ξ : I → ℝ) (F : (I → ℝ) → ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → I → ℝ, (∃ i, w i = u) → (∃ i, w i = v) →
    mixed w F univ ξ = ∑ i, d i * mixed w (fun z => P.levels z i) univ ξ

/-- Coordinate derivatives of orders two through q+2. -/
def Flat (F : (I → ℝ) → ℝ) (ξ : I → ℝ) (q : ℕ) (b : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ q+2 → ∀ a : Fin k → I, |mixed (axes a) F univ ξ| ≤ b

variable {P : SpectralBlock I (Fin n)} {d : Fin n → ℝ} {u v ξ : I → ℝ} {F : (I → ℝ) → ℝ}
    {K b : ℝ} {q k : ℕ} {x y : Fin n} {S : Modes A}

lemma isolate_sum {τ : Type*} [Fintype τ] {m : τ → ℕ} (B : ∀ a, SpectralBlock I (Fin (m a)))
    (a : τ) (r : τ → I → ℝ) {c : ∀ a, Fin (m a) → ℝ} (hc : Occupied.Regular B c ξ)
    (ho : ∀ j, j ≠ a → (B j).direction u = 0 ∨ (B j).direction v = 0) :
    Isolated (B a) (c a) u v ξ (Occupied.combination B r c) := by
  intro k hk w hw hw'
  refine Occupied.isolated B r hc w (by simpa using hk) a fun j hj => ?_
  rcases ho j hj with hu | hv
  · obtain ⟨i, hi⟩ := hw
    exact ⟨i, by rw [hi, hu]⟩
  · obtain ⟨i, hi⟩ := hw'
    exact ⟨i, by rw [hi, hv]⟩

/-- At the tested point every directional derivative of the selected
summand is computed using differentiated eigenvectors of the real
Jacobi matrix. -/
lemma FieldTest.jets (h : FieldTest P x y u v K)
    (hA : P.H ξ = A.matrix.map Complex.ofReal) (he : P.levels ξ = S.e)
    (hs : Function.Injective S.e) (ho : Isolated P d u v ξ F)
    (hf : ContDiffAt ℝ (↑(q+2 : ℕ)) F ξ) (hb : 0 ≤ b) (ht : Flat F ξ q b)
    (hk : 2 ≤ k) (hk' : k ≤ q+2)
    (w : Fin k → I → ℝ) (hu : ∃ i, w i = u) (hv : ∃ i, w i = v)
    (hw : ∀ i, fieldSize (w i) ≤ K) (C : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ i, P.direction (w i) = (C i).map Complex.ofReal) :
    ∃ p : Fin n → JetState (affine (A.matrix.map Complex.ofReal) (fun a => (C a).map Complex.ofReal)),
      (∀ i, (p i).energy ∅ = S.e i) ∧
      (∀ i, ((C i).map Complex.ofReal).IsHermitian) ∧
      |∑ i, d i * (p i).energy univ| ≤ K ^ (q+2) * b := by
  have : NeZero k := ⟨by omega⟩
  have hsimple (i : Fin n) : P.SimpleAt ξ i := by
    intro j hj
    rw [he]
    exact hs.ne hj
  choose p hp using fun i => P.jet_at w (hsimple i) hA hC
  refine ⟨p, fun i => ?_, fun i => ?_, ?_⟩
  · rw [hp, mixed_empty, he]
  · rw [← hC]
    exact P.direction_hermitian _
  · simp_rw [hp]
    rw [← ho k hk w hu hv]
    exact (direction_bound_uniform (hf.of_le (by exact_mod_cast hk')) hb (ht k hk hk') hw).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one hk') hb)

end Mbl.Jacobi
