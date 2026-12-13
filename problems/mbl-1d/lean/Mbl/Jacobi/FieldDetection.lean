module

public import Mbl.Jacobi.Detection
public import Mbl.Jacobi.FieldJet
public import Mbl.Jacobi.Laurent

/-!
# Detecting a weighted sum of Jacobi eigenvalues

The order is at most twice the size of the coefficient alphabet.
The price of realizing the directions by physical coordinates is an
explicit power of their coefficient bound. Neither quantity depends on
the number of sites in the box.
-/

@[expose] public section
noncomputable section

open Finset
open scoped ContDiff

namespace Mbl.Jacobi

open Probability Probability.Jet

variable {n : ℕ} {A : Chain n} {I : Type*} [Fintype I] [DecidableEq I]
    {P : SpectralBlock I (Fin n)} {d : Fin n → ℝ} {u v ξ : I → ℝ} {F : (I → ℝ) → ℝ}
    {K M L D U w V b : ℝ} {s : Finset ℝ} {q : ℕ} {x y : Fin n} {S : Modes A}

/-- Inverse lower bound on a physical mixed derivative. -/
def fieldCost (m n q : ℕ) (M L D U w V K : ℝ) :=
  Modes.detectionCost m n q M L D U w V * (M * K^(q+2))

/-- A local test on one of the summands. The two restrictions defining
the cross-spectrum gap can overlap. -/
structure Prepared (P : SpectralBlock I (Fin n)) (d : Fin n → ℝ)
    (ξ : I → ℝ) (S : Modes A) (x y : Fin n) (s : Finset ℝ)
    (M L D U w V : ℝ) : Prop where
  matrix : P.H ξ = A.matrix.map Complex.ofReal
  levels : P.levels ξ = S.e
  bound : Bounded A M
  product_nonneg : 0 ≤ L
  product : ∀ a, 1 ≤ L * |S.separation a|
  coefficient_nonneg : 0 ≤ D
  coefficient : ∀ i, |d i| ≤ D
  inverse_nonneg : 0 ≤ U
  gap : A.WindowGap (above n (site x)) (below n (site y)) U
  order : site x < site y
  diameter_nonneg : 0 ≤ w
  visibility_nonneg : 0 ≤ V
  letters : ∀ i, d i ∈ s
  diameter : ∀ i, ∀ a ∈ s, |d i - a| ≤ w
  visible : Hermite.Visible d (fun i => S.projection (site x) (site y) i ^ 2) s V

theorem FieldTest.detect (h : FieldTest P x y u v K)
    (hp : Prepared P d ξ S x y s M L D U w V) (ho : Isolated P d u v ξ F)
    (hf : ContDiffAt ℝ (↑(q+2 : ℕ)) F ξ) (hq : q + 2 = 2 * s.card)
    (hb : 0 ≤ b) (hc : fieldCost s.card n q M L D U w V K * b ≤ 1) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ q+2 ∧ ∃ a : Fin k → I, b < |mixed (axes a) F univ ξ| := by
  by_contra! ht
  have hs := (S.separated hp.bound hp.product_nonneg hp.product).injective
  let G := Poles.laurent hs d
  have hK := zero_le_one.trans h.one
  have hm := zero_le_one.trans hp.bound.one
  have hh := S.response_test G hp.bound hp.product_nonneg hp.product hp.coefficient_nonneg
    hp.coefficient hp.inverse_nonneg hp.gap (site_mem x).1 hp.order (site_mem y).2
    hp.diameter_nonneg hp.visibility_nonneg hp.letters hp.diameter hp.visible hq
    (by positivity : 0 ≤ M * (K^(q+2) * b))
    (h.tested G hp.matrix hp.levels hs ho hf hb ht hp.bound)
  unfold fieldCost at hc
  rw [mul_assoc, mul_assoc] at hc
  exact hh.not_ge hc

variable {τ : Type*} [Fintype τ] {m : τ → ℕ} (B : ∀ a, SpectralBlock I (Fin (m a)))
    {c : ∀ a, Fin (m a) → ℝ}

/-- Some block can be tested at this point. The block and the two
sites may depend on the realization and on the coefficients. -/
def Selectable (c : ∀ a, Fin (m a) → ℝ) (s : Finset ℝ) (q : ℕ) (b : ℝ) (ξ : I → ℝ) : Prop :=
  ∃ (a : τ) (A : Chain (m a)) (S : Modes A) (x y : Fin (m a))
    (u v : I → ℝ) (M L D U w V K : ℝ),
    FieldTest (B a) x y u v K ∧
    (∀ j, j ≠ a → (B j).direction u = 0 ∨ (B j).direction v = 0) ∧
    Prepared (B a) (c a) ξ S x y s M L D U w V ∧
    fieldCost s.card (m a) q M L D U w V K * b ≤ 1

theorem Selectable.detect (r : τ → I → ℝ) (hc : Occupied.Regular B c ξ)
    (h : Selectable B c s q b ξ) (hq : q + 2 = 2 * s.card) (hb : 0 ≤ b) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ q+2 ∧
      ∃ a : Fin k → I, b < |mixed (axes a) (Occupied.combination B r c) univ ξ| := by
  obtain ⟨a,A,S,x,y,u,v,M,L,D,U,w,V,K,ht,ho,hp,hw⟩ := h
  have hn : (↑(q+2 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : q+2 ≠ 0)
  exact ht.detect hp (isolate_sum B a r hc ho) (Occupied.combination_smooth B r hc hn) hq hb hw

end Mbl.Jacobi
