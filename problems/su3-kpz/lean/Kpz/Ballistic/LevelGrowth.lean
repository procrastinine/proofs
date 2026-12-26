import Kpz.Ballistic.MeanLimit
import Kpz.Ballistic.LevelPath
import Kpz.ThermalCurrent.VertexPowerNilpotent
import Kpz.ThermalCurrent.VertexQuadraticConcave
import Kpz.ThermalCurrent.VertexQuadraticAssembly

/-!
# Growth of the exceptional levels

The Casimir formula yields quadratic bounds for each level. Its
highest column gives a polynomial dimension bound by counting
lowering words. Monotonicity of the dimensions bounds the size of
the whole register.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps
open Kpz.ThermalCurrent.ShortRoot

variable {h c C : ℝ} (T : Ladder V h) {s j : ℕ}
open Kpz.ThermalRegister.Casimir

lemma level_size (j : ℕ) (hj : 1 ≤ j) :
    (j:ℝ)^2 ≤ (N:ℝ)*(T.A j).cT ∧ (N:ℝ)*(T.A j).cT ≤ 2*(1+h)*(j:ℝ)^2 := by
  have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hh := T.pos
  rw [show (N:ℝ)*(T.A j).cT = _ from T.size j,levelCas]
  constructor
  · nlinarith
  calc
    _ ≤ 2*(j:ℝ)*((1+h)*j) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    _ = _ := by ring

include T in
lemma number_pos : 0 < (N:ℝ) := by
  have h := (level_size T 1 le_rfl).1
  by_contra! hn
  have hz := le_antisymm hn (Nat.cast_nonneg N)
  norm_num [hz] at h

lemma level_growth :
    ∃ l u : ℝ, 0 < l ∧ ∀ᶠ j : ℕ in atTop,
      l*(j:ℝ)^2 ≤ (T.A j).cT ∧ (T.A j).cT ≤ u*(j:ℝ)^2 := by
  have hp := number_pos T
  refine ⟨1/N,2*(1+h)/N,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,div_le_iff₀ hp,le_div_iff₀ hp,
    mul_comm (T.A j).cT]
  exact level_size T j hj

variable {L J : Type} [Fintype L] [Fintype J] {U : RootBasis V L J}
    {ρ θ ν τ : L → ℝ} {C₀ : Kpz.ThermalCurrent.ShortRoot.Chain U ρ θ ν τ h}

lemma level_dim (hT : C₀.Generated T.toTower) :
    ∀ᶠ j : ℕ in atTop, (T.level j).n ≤ (j+1)^(2*Fintype.card J) := by
  have hp := number_pos T
  refine PowerWords.columns_dimension (C:=2*(1+h)) (V:=T.A) (w:=U.rootWeight) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    obtain ⟨ha,hb⟩ := level_size T j hj
    have hpos : 0 < (j:ℝ) := by exact_mod_cast hj
    have he := (sq_pos_of_pos hpos).trans_le ha
    exact ⟨right_ne_zero_of_mul he.ne',he.le,hb⟩
  exact .of_forall fun j => ⟨_,_,_,rfl,hT.tops j⟩

lemma full_dim (hT : C₀.Generated T.toTower) :
    ∃ k : ℕ, ∀ᶠ s in atTop, Fintype.card (T.Carrier s) ≤ (s+1)^k := by
  refine ⟨2*Fintype.card J+1,?_⟩
  filter_upwards [level_dim T hT] with s hs
  unfold Ladder.Carrier Quadratic.Slices.Space
  rw [Fintype.card_sigma,pow_succ,mul_comm]
  simp only [Ladder.base,Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (s+1), (s+1)^(2*Fintype.card J) :=
      sum_le_sum fun i _ => (T.toTower.monotone (Nat.le_of_lt_succ i.isLt)).trans hs
    _ = _ := by simp

end Gaps

end Kpz.Ballistic
