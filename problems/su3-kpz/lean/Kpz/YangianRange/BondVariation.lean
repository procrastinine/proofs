import Kpz.YangianRange.ProbeMatch

/-!
# A two-site selection rule for every nonconstant hierarchy interaction

The longest surviving term is proportional to an iterated commutator.
This transfers the three-site obstruction to any finite interaction
which commutes with the invariant bond in the interior.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Filter

variable {h X : Obs d 2} {A : Obs d (m+1)} {F : ∀ L, Obs d L}

theorem Rigid.leading (r : Rigid V h) (hn : ¬ Ends F)
    (hc : InteriorCommutes F (interval h)) (hf : Full X)
    (hv : InteriorCommutes F (interval X))
    (ha : SpinInvariant V A) (ht : ntr A = 0)
    (he : Ends (fun L => F L - interval A L)) :
    ∃ n, Balanced X (highest h n) := by
  induction m with
  | zero =>
    rw [scalar_one ha,ht,zero_smul] at he
    exact (hn (he.congr (Eventually.of_forall fun _ => by rw [interval_zero,sub_zero]))).elim
  | succ m ih =>
    have hb := balanced_of_interior r.full he hc
    obtain ⟨z,hz⟩ := r.unique (topPart_full A) (spin_top ha) hb
    by_cases h₀ : z = 0
    · rw [h₀,zero_smul] at hz
      apply ih (spin_shorter ha) ((shorter_trace A).trans ht)
      apply (he.add (shorter_ends A)).congr
      exact Eventually.of_forall fun L => by rw [hz,interval_zero,sub_zero]; abel
    have hX := balanced_of_interior hf he hv
    rw [hz,Balanced,map_smul,map_smul] at hX
    exact ⟨m,smul_right_injective _ h₀ hX⟩

theorem Rigid.variation (r : Rigid V h) (hn : ¬ Ends F)
    (hc : InteriorCommutes F (interval h)) {Y : Two d}
    (hf : Full (toCfg Y)) (hv : InteriorCommutes F (interval (toCfg Y)))
    (ha : SpinInvariant V A) (ht : ntr A = 0)
    (he : Ends (fun L => F L - interval A L))
    (hy : Tensor.diagonalCas V Y = ((2:ℂ)*G.Cadj) • Y) : Y = 0 := by
  obtain ⟨n,hz⟩ := r.leading hn hc hf hv ha ht he
  apply (reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
  rw [map_zero]
  exact Tensor.balanced_zero r hf hz hy

end Kpz.Yangian.Range
