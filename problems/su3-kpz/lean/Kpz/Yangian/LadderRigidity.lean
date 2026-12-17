import Kpz.Yangian.LadderReverse

/-!
# Infinitesimal rigidity and interchange of quadratic ladders

Each neighboring pair has opposite scalar coefficients on its two
orientations. Summing the coefficients along the ladder produces an
auxiliary matrix acting by scalars on levels. Its commutator is the
whole variation. The general exchange theorem then supplies a unitary
interchange at every rapidity, for every length of the two ladders.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalRegister.Casimir
open scoped Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.ShortRoot.Ladder

open Quadratic Reduction PairSpectrum

variable {N d s i j : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    {α : Type} [Fintype α] [DecidableEq α]

variable (T : Ladder V h)

variable (R : Slices α T.base s)

def potential (c : ℕ → ℂ) : Mat α := R.diag (fun j => c j • 1)

lemma potential_comm (c : ℕ → ℂ) (a : Fin N) :
    Commute (T.potential R c) ((T.create R).T a) := by
  apply R.ext_right
  intro j _
  change R.diag (fun j => c j • 1) * R.total T.A a * R.put j =
    R.total T.A a * R.diag (fun j => c j • 1) * R.put j
  rw [Matrix.mul_assoc,R.total_put,← Matrix.mul_assoc,R.diag_put,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_assoc (R.total _ _),R.diag_put,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,R.total_put]

lemma potential_tensor (c : ℕ → ℂ) :
    auxHom α (Fin d) (T.potential R c) = (R.tensor d).diag (fun j => c j • 1) := by
  rw [auxHom_apply,potential,R.tensor_diag]
  simp only [smul_kronecker,one_kronecker_one]

lemma potential_part (c : ℕ → ℂ) (Z : PairM α (Fin d)) (i j : ℕ) :
    T.part R (adM (auxHom α _ (T.potential R c)) Z) i j =
      (c i - c j) • T.part R Z i j := by
  rw [part,ad_apply,T.potential_tensor,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,
    (R.tensor d).diag_row,Matrix.mul_assoc (T.column R i)ᴴ (Z * _),
    Matrix.mul_assoc Z,(R.tensor d).diag_put]
  simp only [part,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc,sub_smul]

theorem rigid : (T.create R).Rigid := by
  intro Z hc hw hy
  have step (j : ℕ) : ∃ b : ℂ, j < s → T.part R Z (j+1) j = b • T.F s j := by
    by_cases hj : j < s
    · obtain ⟨b,hb⟩ := T.part_step R hc hw hj
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose b hb using step
  let c := fun j => ∑ i ∈ range j, b i
  have he (j : ℕ) : c (j+1) - c j = b j := by
    unfold c
    rw [sum_range_succ,add_sub_cancel_left]
  refine ⟨T.potential R c,T.potential_comm R c,?_⟩
  apply T.ext_parts R
  intro i j hi hj
  rw [T.potential_part]
  by_cases h₁ : i = j+1
  · subst i
    rw [he,T.charge_up R hi,hb j hi]
  by_cases h₂ : j = i+1
  · subst j
    rw [← neg_sub (c (i+1)),he,T.charge_down R hj,T.reverse_scalar R hw hy hj (hb i hj)]
  rw [T.remote _ (T.part_anti R hw i j) h₁ h₂,
    T.remote _ (T.part_anti R (T.create R).anti i j) h₁ h₂,smul_zero]

theorem register_rigid (s : ℕ) : (T.register s).Rigid := T.rigid (T.slices s)

theorem interchange [NeZero d] (Q : RationalSquare V) (s t : ℕ) (u v : ℝ) :
    ∃ M : PairM (T.Carrier s) (T.Carrier t), Mᴴ * M = 1 ∧ M * Mᴴ = 1 ∧
      (∀ a, Commute M (auxHom _ _ ((T.register s).T a) + siteHom _ _ ((T.register t).T a))) ∧
      ∀ z : ℝ, emb12 M * emb13 ((T.register s).L (u+z)) * emb23 ((T.register t).L (v+z)) =
        emb23 ((T.register t).L (v+z)) * emb13 ((T.register s).L (u+z)) * emb12 M :=
  (T.register s).auxiliary_exchange (T.register t) T.positive Q
    (T.register_rigid s) (T.register_rigid t) u v

end Kpz.ThermalCurrent.ShortRoot.Ladder
