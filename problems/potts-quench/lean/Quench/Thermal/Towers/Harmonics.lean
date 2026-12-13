module

public import Quench.Thermal.Towers.Blocks

/-!
# From spacelike harmonics to the product law

The same-offset positive frequency vanishes. Thus the antisymmetric
equation isolates one family at a time. The symmetric equation at the
upper offset gives the signed source in the lower family. These are
all the matrix identities used by the rigidity argument.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

variable {o : Offsets} {ν μ : Matrix} {v u : ℝ}

namespace Offsets

theorem odd_same (o : Offsets) (hν : Positive ν) (a : ℝ) (j r : ℕ) :
    o.oddBlock ν a a j r = 0 := by
  rw [oddBlock,pos_same,pos_same,(o.weight_positive hν).pair_symm
    (o.negColumn a a j),pair_zero_left,pair_zero_left,sub_self]

theorem odd_lower (o : Offsets) (hν : Positive ν) (j r : ℕ) :
    o.oddBlock ν o.β o.α j r = push o.P (o.weight ν) r j - push o.P (o.weight ν) j r := by
  have he : o.β+o.α=o.B := by unfold B;ring
  rw [oddBlock,o.neg_cross he,o.neg_cross he,o.pos_lower,o.pos_lower,
    (o.weight_positive hν).pair_symm (spike j),pair_last,pair_last]

theorem odd_upper (o : Offsets) (hμ : Positive μ) (j r : ℕ) :
    o.oddBlock μ o.α o.β j r = push o.Q (o.weight μ) j r - push o.Q (o.weight μ) r j := by
  have he : o.α+o.β=o.B := rfl
  rw [oddBlock,o.neg_cross he,o.neg_cross he,o.pos_upper,o.pos_upper,
    (o.weight_positive hμ).pair_symm (spike j),pair_minus,pair_minus,pair_last,pair_last]
  ring

theorem even_lower (o : Offsets) (ν : Matrix) (j r : ℕ) :
    o.evenBlock ν o.β o.α j r =
      o.weight ν j r - transport o.P (o.weight ν) j r := by
  have he : o.β+o.α=o.B := by unfold B;ring
  rw [evenBlock,o.neg_cross he,o.neg_cross he,o.pos_lower,o.pos_lower,pair_spike]
  rfl

theorem even_upper (o : Offsets) (μ : Matrix) (j r : ℕ) :
    o.evenBlock μ o.β o.β j r = transport o.E (o.weight μ) j r := by
  rw [evenBlock,o.neg_upper,o.neg_upper,o.pos_same,pair_zero_left,sub_zero]
  rfl

end Offsets

theorem Samples.compatible (h : Samples o ν μ v) (hf : Harmonics o ν μ) :
    Compatible o (o.weight ν) (o.weight μ) := by
  refine ⟨o.weight_positive h.lower,o.weight_positive h.upper,fun j r => ?_,
    fun j r => ?_,fun j r => ?_⟩
  · have hu := (h.blocks hf o.high j r).2
    rw [o.odd_lower h.lower,o.odd_same h.upper,add_zero] at hu
    exact (sub_eq_zero.mp hu).symm
  · have hu := (h.blocks hf o.low j r).2
    rw [o.odd_same h.lower,o.odd_upper h.upper,zero_add] at hu
    exact sub_eq_zero.mp hu
  have hu := (h.blocks hf o.high j r).1
  rw [o.even_lower,o.even_upper] at hu
  linarith

theorem Samples.of_growth (hν : Positive ν) (hμ : Positive μ)
    (hu : u < min (2*o.p) o.B) (h₁ : Growth ν u) (h₂ : Growth μ u) :
    ∃ v, Samples o ν μ v ∧ v < min (2*o.p) o.B := by
  obtain ⟨v,hv,hv'⟩ := exists_between
    (max_lt (lt_min (mul_pos (by norm_num : (0:ℝ) < 2) o.p_pos) o.B_mem.1) hu)
  obtain ⟨hp,ht⟩ := max_lt_iff.mp hv
  exact ⟨v,⟨hν,hμ,⟨hp,(lt_min_iff.mp hv').2⟩,h₁.summable hν hp ht,
    h₂.summable hμ hp ht⟩,hv'⟩

theorem harmonics_rigidity (hν : Positive ν) (hμ : Positive μ)
    (hu : u < min (2*o.p) o.B) (h₁ : Growth ν u) (h₂ : Growth μ u)
    (h : Harmonics o ν μ) : ProductLaw o ν μ := by
  obtain ⟨_,hs,hv⟩ := Samples.of_growth hν hμ hu h₁ h₂
  exact weighted_rigidity hν hμ hv hs.lowerSum hs.upperSum (hs.compatible h)

end Quench.Tower
end
