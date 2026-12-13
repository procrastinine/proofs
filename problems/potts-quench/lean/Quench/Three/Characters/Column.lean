module

public import Quench.Three.Characters.Candidate
public import Quench.Potts.ModularVanishing

/-!
# Uniqueness of a modular column from a single leading coefficient

After cancelling the leading term in the first component, every
component decays. The positive invariant form then lets the scalar
maximum modulus principle determine the entire column.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

variable {G : Index → ℂ → ℂ} {a : ℂ} {z : ℂ}

structure Column (G : Index → ℂ → ℂ) : Prop where
  T : ∀ i z, 0 < z.im → G i (z+1) = phases.z i * G i z
  S : ∀ i z, 0 < z.im → G i (-(1/z)) = ∑ j, entry i j * G j z
  diff : ∀ i z, 0 < z.im → DifferentiableAt ℂ (G i) z
  cusp : ∀ i, ∃ c, Lead (G i) c

theorem character_column : Column f :=
  ⟨f_T,f_S,f_diff,fun i => ⟨_,character_lead i⟩⟩

theorem Column.subtract (h : Column G) (a : ℂ) :
    Column (fun i z => G i z - a*f i z) := by
  constructor
  · intro i z hz
    rw [h.T i z hz,f_T i z hz]
    ring
  · intro i z hz
    rw [h.S i z hz,f_S i z hz,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · exact fun i z hz => (h.diff i z hz).sub ((f_diff i z hz).const_mul a)
  intro i
  obtain ⟨c,hc⟩ := h.cusp i
  exact ⟨_,hc.sub ((character_lead i).mul a)⟩

theorem Column.zero (h : Column G) (h₀ : Lead (G 0) 0) (i : Index) (hz : 0 < z.im) :
    G i z = 0 := by
  have he (j : Index) : Tendsto (G j) ∞ᵢ (𝓝 0) := by
    rcases eq_or_ne j 0 with rfl|hj
    · exact h₀.decay
    obtain ⟨c,hc⟩ := h.cusp j
    rw [hc.eigen hj (h.T j)] at hc
    exact hc.decay
  refine ModularMaximum.vanish weight G weight_pos ?_ ?_ h.diff he i hz
  · intro t ht
    simpa only [ModularMaximum.size,fun j => h.T j t ht] using invariant_T (fun j => G j t)
  intro t ht
  simpa only [ModularMaximum.size,act,fun j => h.S j t ht] using invariant (fun j => G j t)

theorem Column.unique (h : Column G) (ha : Lead (G 0) a) (i : Index) (hz : 0 < z.im) :
    G i z = a*f i z := by
  apply sub_eq_zero.mp
  apply (h.subtract a).zero _ i hz
  simpa only [ite_true,mul_one,sub_self] using ha.sub ((character_lead 0).mul a)

end Quench.Potts.Three.Modular
end
