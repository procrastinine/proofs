import Kpz.ThermalCurrent.VertexGenerator
import Kpz.Yangian.RootSpectrum
import Kpz.Yangian.AdjointNode
import Kpz.Yangian.LoweringSpan

/-!
# A highest column determines the quadratic Casimir

The tensor identity for an orthonormal root basis fixes the trace
norm of each root operator. Evaluating its contraction on a highest
column then gives the usual formula in terms of the half sum of
positive roots.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerWords

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

variable {u ρ : I → ℝ}

lemma trace_root (hf : ∀ j, R.E j ≠ 0)
    (hi : Function.Injective R.rootWeight) (hu : ∀ j, 0 < R.values u j) (j : J) :
    ntr (R.F j * R.E j) = (V.cT:ℂ) := by
  classical
  have hw := R.adjoint_raise j
  have he := R.lie_expansion (R.root j)
  have hh (a : I) : ntr (R.H a * R.E j) = 0 := by
    apply hw.orthogonal (R.adjoint_cartan a)
    obtain ⟨b,hb⟩ := R.nonzero j
    rw [neg_zero]
    exact fun h => hb (congrFun h b)
  have hp (k : J) : ntr (R.E k * R.E j) = 0 := by
    apply hw.orthogonal (R.adjoint_raise k)
    intro e
    have h : R.values u j = -R.values u k := by
      change u ⬝ᵥ R.rootWeight j = -(u ⬝ᵥ R.rootWeight k)
      rw [e,dotProduct_neg]
    linarith [hu j,hu k]
  have hm (k : J) (hk : k ≠ j) : ntr (R.F k * R.E j) = 0 := by
    apply hw.orthogonal (R.adjoint_lower k)
    rw [neg_neg]
    exact hi.ne hk.symm
  simp only [hh,hp,zero_smul,sum_const_zero,zero_add,add_zero] at he
  rw [Finset.sum_eq_single j] at he
  · exact smul_left_injective ℂ (hf j) he.symm
  · intro k _ hk
    rw [hm k hk,zero_smul]
  · simp

lemma coroot (hf : ∀ j, R.E j ≠ 0)
    (hi : Function.Injective R.rootWeight) (hu : ∀ j, 0 < R.values u j)
    (hV : V.cT ≠ 0) (j : J) :
    adM (R.E j) (R.F j) = R.linearH (R.rootWeight j) := by
  have he := R.coroot_formula j
  rw [trace_root hf hi hu] at he
  exact smul_right_injective _ (by exact_mod_cast hV : (V.cT:ℂ) ≠ 0) he

lemma contracted [NeZero d] (R : RootBasis V I J) :
    (((N:ℝ)*V.cT:ℝ):ℂ) • (1 : One d) = (∑ a, R.H a * R.H a) +
      ∑ i, (R.E i * R.F i + R.F i * R.E i) := by
  have he := congrArg contractPair R.dual_basis
  simp only [coupling,map_sum,map_add,contractPair_kron,generator_casimir] at he
  exact he


lemma highest_eigenvalue {D D' : Type} [Fintype D] [DecidableEq D]
    {H : I → Matrix D D ℂ} {E F : J → Matrix D D ℂ} {X : Matrix D D' ℂ}
    {c : ℝ} {w : J → I → ℝ} (hn : X ≠ 0)
    (hc : ((∑ a, H a * H a) + ∑ i, (E i * F i + F i * E i)) * X = (c:ℂ) • X)
    (hh : ∀ a, H a * X = (ν a:ℂ) • X)
    (he : ∀ i, E i * X = 0)
    (hf : ∀ i, adM (E i) (F i) = ∑ a, (w i a:ℂ) • H a)
    (hr : (∑ j, w j) = (2:ℝ) • ρ) :
    c = ν ⬝ᵥ ν + 2 * (ρ ⬝ᵥ ν) := by
  have hw (i : J) : (E i * F i + F i * E i) * X = ((w i ⬝ᵥ ν:ℝ):ℂ) • X := by
    have ha := congrArg (fun M => M * X) (hf i)
    simp only [ad_apply,Matrix.sub_mul,Matrix.mul_assoc (F i),he,Matrix.mul_zero,
      sub_zero,Matrix.sum_mul,Matrix.smul_mul,hh,smul_smul,← Finset.sum_smul] at ha
    rw [Matrix.add_mul,Matrix.mul_assoc (F i),he,Matrix.mul_zero,add_zero,ha]
    simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
  have ht : (∑ i, w i ⬝ᵥ ν) = 2 * (ρ ⬝ᵥ ν) := by
    rw [← sum_dotProduct,hr,smul_dotProduct,smul_eq_mul]
  refine Complex.ofReal_injective (smul_left_injective ℂ hn (hc.symm.trans ?_))
  rw [Matrix.add_mul,Matrix.sum_mul,Matrix.sum_mul]
  simp only [hw,Matrix.mul_assoc,hh,Matrix.mul_smul,smul_smul,← Finset.sum_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,← add_smul,← Complex.ofReal_add,ht]
  rfl

theorem casimir [NeZero d] (hx : R.HighestColumn ν x)
    (hf : ∀ j, R.E j ≠ 0) (hi : Function.Injective R.rootWeight)
    (hu : ∀ j, 0 < R.values u j) (hV : V.cT ≠ 0)
    (hr : (∑ j, R.rootWeight j) = (2:ℝ) • ρ) :
    (N:ℝ)*V.cT = ν ⬝ᵥ ν + 2 * (ρ ⬝ᵥ ν) := by
  exact highest_eigenvalue (F:=R.F) (w:=R.rootWeight) hx.nonzero
    (by rw [← contracted R,Matrix.smul_mul,Matrix.one_mul])
    hx.cartan hx.raised (coroot hf hi hu hV) hr

end PowerWords
end Kpz.ThermalCurrent
