import Kpz.Yangian.DiagramClassical

/-!
# Roots along the axes of a classical path

Each axis, with the scale of the isolated simple root, is a positive
root by a succession of simple reflections. All differences in the
positive direction are roots by the root addition test.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {p q k l : K} {u w : I → ℝ}

variable {x y : ℕ → K} {m n a₀ b₀ : ℕ}

namespace ClassicalPath

variable {r : ℝ} (P : D.ClassicalPath p x n r)

include P

lemma center_scale : r⁻¹ • axis D p x r 0 = D.node p := by
  rw [axis,inv_smul_smul₀ P.pos.ne']

lemma node_difference (a : ℕ) : D.node (x a) = axis D p x r (a+1) - axis D p x r a := by
  rw [axis,add_sub_cancel_left]

lemma axis_root (fr : RootFrame R ρ) (a : ℕ) (ha : a ≤ n) :
    ∃ j, R.rootWeight j = r⁻¹ • axis D p x r a := by
  induction a with
  | zero => exact ⟨D.α p,P.center_scale.symm⟩
  | succ a ih =>
    obtain ⟨j,hj⟩ := ih (by omega)
    obtain ⟨l,hl,hw⟩ := reflect_root fr (D.α (x a)) j
    change 2 * (D.node (x a) ⬝ᵥ R.rootWeight j) = l * D.sq (x a) at hl
    rw [dotProduct_comm,hj,smul_dotProduct,smul_eq_mul,P.axis_arm a a (by omega) ha,
      ite_eq_left rfl,mul_neg,inv_mul_cancel₀ P.pos.ne',P.norm _ ha] at hl
    have he : (l:ℝ) = -r⁻¹ := by
      apply mul_right_cancel₀ P.pos.ne'
      rw [neg_mul,inv_mul_cancel₀ P.pos.ne']
      linarith
    have hne : j ≠ D.α (x a) := by
      intro h
      have ht : D.sq (x a) = -1 := by
        calc
          _ = R.rootWeight j ⬝ᵥ D.node (x a) := by rw [h];rfl
          _ = _ := by
            rw [hj,smul_dotProduct,smul_eq_mul,P.axis_arm a a (by omega) ha,
              ite_eq_left rfl,mul_neg,inv_mul_cancel₀ P.pos.ne']
      linarith [D.sq_pos (x a)]
    obtain ⟨b,hb⟩ := D.reflect_other fr hne hw
    exact ⟨b,by rw [hb,hj,he,neg_smul,sub_neg_eq_add,axis,smul_add];rfl⟩

lemma difference (fr : RootFrame R ρ) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    ∃ j, R.rootWeight j = axis D p x r b - axis D p x r a := by
  have : Nonempty J := ⟨D.θ⟩
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : a = b
    · exact ⟨D.α (x b),by subst a;exact P.node_difference b⟩
    obtain ⟨j,hj⟩ := ih (by omega) (by omega)
    have ht : R.values (R.rootWeight j) (D.α (x b)) < 0 := by
      change R.rootWeight j ⬝ᵥ D.node (x b) < 0
      rw [hj,sub_dotProduct,P.axis_arm b b (by omega) hb,P.axis_arm a b (by omega) hb]
      split_ifs <;> first | omega | linarith [P.pos]
    obtain ⟨k,hk⟩ := RootBasis.add_of_negative fr.positive (fr.faithful j)
      (fr.faithful (D.α (x b))) ht
    refine ⟨k,?_⟩
    rw [RootBasis.weight_add hk,hj,show axis D p x r (b+1) = axis D p x r b + D.node (x b) from rfl,sub_add_eq_add_sub]
    rfl

lemma total (full : Kpz.ThermalRegister.Casimir.FullRank R.rootWeight)
    (z : I → ℝ) (hz : ∀ a, a ≤ n → z ⬝ᵥ axis D p x r a = 0) : z = 0 := by
  have hi (k : K) : z ⬝ᵥ D.node k = 0 := by
    rcases P.cover k with rfl|⟨a,ha,rfl⟩
    · rw [← P.center_scale,dotProduct_smul,hz _ (by omega),smul_zero]
    rw [P.node_difference a,dotProduct_sub,hz _ ha,hz a (by omega),sub_self]
  refine full z fun j => ?_
  rw [D.coordinates,dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [dotProduct_smul]
  exact smul_eq_zero_of_right _ (hi i)

end ClassicalPath

end Kpz.Yangian.SimpleRoots

