import Kpz.ThermalRegister.BraidBlocks

/-!
# Comparing orders of vanishing in a crossed braid

A common denominator allows all eigenvalues on the auxiliary pair
to be polynomial. At the crossing point, a block from a higher
order of vanishing to a lower order vanishes. For equal orders
one obtains a weighted adjoint identity.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Filter Topology

variable {A B} {J : Type} [Fintype J]
  {S : PairSpectrum A (contra A) J} {d : ℕ}

theorem cancel_order {n m : ℕ} (hn : n ≤ m)
    {f g : ℝ → Mat α} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t : ℝ, ((t:ℂ)^n) • f t = ((t:ℂ)^m) • g t) :
    f 0 = (0:ℂ)^(m-n) • g 0 := by
  have hg' : Continuous (fun t : ℝ => ((t:ℂ)^(m-n)) • g t) := by fun_prop
  have hl := hf.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)
  have hr := hg'.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)
  rw [← Complex.ofReal_zero]
  refine tendsto_nhds_unique_of_eventuallyEq hl hr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' := (show 0 < t from ht).ne'
  apply smul_right_injective _ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht'))
  dsimp only
  rw [he, smul_smul, ← pow_add, Nat.add_sub_of_le hn]

theorem polyContinuous {f : ℂ → Mat α} (h : PolyMatrix f) : Continuous f := by
  apply continuous_matrix
  intro i j
  obtain ⟨p,hp⟩ := h i j
  exact p.continuous.congr (fun z => (hp z).symm)

/-- Polynomial labels and their orders after moving a distance
i C_adj t/4 from the crossing point. -/
structure Leading (S : PairSpectrum A (contra A) J) (d : ℕ) where
  z : ℂ → J → ℂ
  poly : ∀ j, PolyScalar (fun u => z u j)
  ratio : ∀ u : ℝ, S.Ratio u (z u)
  order : J → ℕ
  bound : ∀ j, order j ≤ d
  regular : J → ℝ → ℝ
  cont : ∀ j, Continuous (regular j)
  nonzero : ∀ j, regular j 0 ≠ 0
  factor : ∀ j (t : ℝ),
    z (Complex.I * G.Cadj/4 * t + Complex.I * G.Cadj/4) j =
      ((t:ℂ)^(order j)) * regular j t

namespace Leading

variable (L : Leading S d)

/-- A grade is large when the order of vanishing is small. -/
def grade (j : J) := d - L.order j

def D (j : J) := L.regular j 0

theorem poly_op : PolyMatrix (fun z => S.op (L.z z)) := by
  intro a b
  simp only [PairSpectrum.op, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact PolyScalar.sum univ (fun i z => L.z z i * S.P i a b)
    (fun i => (L.poly i).mul (PolyScalar.const _))

theorem compare {γ : Type} [Fintype γ] [DecidableEq γ] {i j : J} {f g : ℝ → Mat γ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t : ℝ, L.z (Complex.I * G.Cadj/4 * t + Complex.I * G.Cadj/4) j • f t =
      L.z (Complex.I * G.Cadj/4 * t + Complex.I * G.Cadj/4) i • g t) :
    (L.grade i < L.grade j → f 0 = 0) ∧
    (L.grade i = L.grade j → (L.D j:ℂ) • f 0 = (L.D i:ℂ) • g 0) := by
  have hj := L.bound j
  have hi := L.bound i
  have h (hle : L.order j ≤ L.order i) :
      (L.D j:ℂ) • f 0 = (0:ℂ)^(L.order i-L.order j) • ((L.D i:ℂ) • g 0) := by
    refine cancel_order (f:=fun t => (L.regular j t:ℂ) • f t)
      (g:=fun t => (L.regular i t:ℂ) • g t) hle
      ((Complex.continuous_ofReal.comp (L.cont j)).smul hf)
      ((Complex.continuous_ofReal.comp (L.cont i)).smul hg) ?_
    intro t
    simpa only [L.factor, mul_smul] using he t
  unfold grade
  constructor
  · intro hlt
    have he' := h (by omega)
    rw [zero_pow (by omega), zero_smul] at he'
    exact (smul_eq_zero.mp he').resolve_left (Complex.ofReal_ne_zero.mpr (L.nonzero j))
  · intro heq
    have he' := h (by omega)
    rwa [show L.order i - L.order j = 0 by omega, pow_zero, one_smul] at he'

end Leading

end Kpz.ThermalRegister
