module

public import Quench.Three.Characters.MomentLimit
public import Quench.Three.Characters.RankOne

/-!
# The physical specialization of the two-temperature identity

Opposite twists give complex-conjugate characters. We keep a
coefficient for each family in order to distinguish colour sectors
without changing the convergence proof.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

open FourPhase
open scoped ComplexConjugate

variable {u y : ℝ}

def shape (u y : ℝ) : ℂ := (u:ℂ) + y * Complex.I

theorem shape_im (u y : ℝ) : (shape u y).im = y := by simp [shape]

theorem twisted_turn (x u y : ℝ) :
    turn x (shape (-u) y) = conj (turn x (shape u y)) := by
  simp only [turn,shape,← Complex.exp_conj,map_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I,map_ofNat,Complex.ofReal_neg]
  congr 1
  ring

theorem twisted_character (i : Index) (u : ℝ) (hy : 0 < y) :
    f i (shape (-u) y) = conj (f i (shape u y)) := by
  have hn := (character_expansion i (shape (-u) y) (by rwa [shape_im])).tsum_eq
  have hp := (character_expansion i (shape u y) (by rwa [shape_im])).tsum_eq
  have he : normalized i (shape (-u) y) = conj (normalized i (shape u y)) := by
    rw [← hn,← hp,Complex.conj_tsum]
    simp only [twisted_turn,map_mul,map_natCast]
  rw [normalized,normalized,map_div₀,twisted_turn] at he
  exact (div_left_inj₀ (by simp [turn,← Complex.exp_conj])).mp he

theorem mode_identity (u y : ℝ) (a : Label) :
    levelMoment (fun _ => 1) 0 0 u y a = mode a (shape u y) (shape (-u) y) := by
  simp only [levelMoment,modeMoment,pow_zero,one_mul,mode,mul_assoc,turn,
    ← Complex.exp_add]
  congr 2
  rw [a.energy,a.shift,shape,shape]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

def characterSum (d : Index → ℂ) (u y : ℝ) : ℂ :=
  ∑ i, d i * ((weight i:ℂ) * (‖f i (shape u y)‖:ℂ)^2)

theorem physical_series (d : Index → ℂ) (u : ℝ) (hy : 0 < y) :
    seriesMoment (fun a => d a.family) 0 0 u y = characterSum d u y := by
  have hp : 0 < (shape u y).im := by rwa [shape_im]
  have hn : 0 < (shape (-u) y).im := by rwa [shape_im]
  have hh (i : Index) : (weight i:ℂ) * (‖f i (shape u y)‖:ℂ)^2 =
      group i (shape u y) (shape (-u) y) := by
    rw [family_identity i hp hn,twisted_character i u hy,← Complex.mul_conj',mul_assoc]
  simp only [characterSum,hh,group,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f := fun i a => d i * groupMode i a (shape u y) (shape (-u) y))
    (fun i _ => (group_summable i hp hn).mul_left (d i))]
  refine tsum_congr fun a => ?_
  simp only [groupMode,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← mode_identity,levelMoment]
  ring

end Quench.Potts.Three.Modular
end
