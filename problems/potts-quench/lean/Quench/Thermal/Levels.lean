module

public import Quench.Thermal.TransferUniqueness
public import Quench.Thermal.Towers.Locality

/-!
# The geometry of two transfer offsets

A phase condition and a one-sided threshold constrain both half-wave
frequencies to nonnegative integer translates of a common offset.
The threshold may be imposed pointwise almost everywhere, with no
uniform margin.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Quench.Tower

def level (a : ℝ) (p : ℕ × ℕ) : Transfer :=
  (Real.toNNReal ((p.1:ℝ) + p.2 + 2*a), (p.1:ℤ) - p.2)

def levelMass (τ : Measure Transfer) (a : ℝ) (i j : ℕ) := τ.real {level a (i,j)}

def TwoOffsets (τ : Measure Transfer) (o : Offsets) : Prop :=
  ∀ᵐ p ∂τ, |(p.2:ℝ)| - 2*(1-o.β) < p.1 ∧ (ClassAt (2*o.α) p ∨ ClassAt (2*o.β) p)

variable {τ : Measure Transfer} {a b ε : ℝ} {o : Offsets} {p : Transfer}

theorem TwoOffsets.of_threshold (he : ε < 2*(1-o.β))
    (h : ∀ᵐ p ∂τ, |(p.2:ℝ)| - ε ≤ p.1 ∧ (ClassAt (2*o.α) p ∨ ClassAt (2*o.β) p)) :
    TwoOffsets τ o := h.mono fun _ hp => ⟨(sub_lt_sub_left he _).trans_le hp.1,hp.2⟩

theorem level_height (ha : 0 ≤ a) (p : ℕ × ℕ) :
    ((level a p).1:ℝ) = (p.1:ℝ) + p.2 + 2*a := Real.coe_toNNReal _ (by positivity)

theorem level_spin (a : ℝ) (p : ℕ × ℕ) :
    ((level a p).2:ℝ) = (p.1:ℝ) - p.2 := by simp [level]

theorem level_reverse (a : ℝ) (i j : ℕ) :
    reverseLevel (level a (i,j)) = level a (j,i) := by
  simp [level,reverseLevel,add_comm]

theorem level_injective (ha : 0 ≤ a) : Function.Injective (level a) := by
  intro i j h
  have hh := congrArg (fun p : Transfer => (p.1:ℝ)) h
  have hs := congrArg (fun p : Transfer => (p.2:ℝ)) h
  simp only [level_height ha] at hh
  simp only [level_spin] at hs
  apply Prod.ext
  · exact_mod_cast (show (i.1:ℝ) = j.1 by linarith)
  · exact_mod_cast (show (i.2:ℝ) = j.2 by linarith)

theorem level_class (ha : 0 ≤ a) (i : ℕ × ℕ) : ClassAt (2*a) (level a i) := by
  refine ⟨i.2,?_⟩
  rw [level_height ha,level_spin]
  push_cast
  ring

theorem level_threshold (ha : 0 ≤ a) (i : ℕ × ℕ) :
    |((level a i).2:ℝ)| + 2*a ≤ (level a i).1 := by
  rw [level_height ha,level_spin]
  exact add_le_add_left (abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.2],
    by linarith [Nat.cast_nonneg (α := ℝ) i.1]⟩) _

theorem ClassAt.exclusive (h : ClassAt (2*o.α) p) (g : ClassAt (2*o.β) p) : False := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  have hp : (n:ℝ) < m := by linarith [o.gap]
  have hl : n+1 ≤ m := by
    have : n < m := by exact_mod_cast hp
    omega
  have hd : (n:ℝ)+1 ≤ m := by exact_mod_cast hl
  linarith [o.upper,o.positive]

theorem ClassAt.level (h : ClassAt (2*a) p) (ha : 0 ≤ a)
    (ht : |(p.2:ℝ)| - 2*(1-a) < p.1) :
    p ∈ range (Thermal.level a) := by
  obtain ⟨n,hn⟩ := h
  have h₁ : 0 ≤ n := by
    by_contra! hh
    have : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [le_abs_self (p.2:ℝ)]
  have h₂ : 0 ≤ n + p.2 := by
    by_contra! hh
    have : (n:ℝ) + p.2 ≤ -1 := by exact_mod_cast (show n+p.2 ≤ -1 by omega)
    linarith [neg_le_abs (p.2:ℝ)]
  refine ⟨((n+p.2).toNat,n.toNat),Prod.ext (NNReal.eq ?_) ?_⟩
  · rw [level_height ha]
    have hcast (k : ℤ) (hk : 0 ≤ k) : (k.toNat:ℝ) = k := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hk]
    rw [hcast _ h₂,hcast _ h₁]
    push_cast
    linarith
  · simp [Thermal.level,Int.toNat_of_nonneg h₂,Int.toNat_of_nonneg h₁]

theorem TwoOffsets.cover (h : TwoOffsets τ o) :
    ∀ᵐ p ∂τ, p ∈ range (level o.α) ∪ range (level o.β) := by
  filter_upwards [h] with p hp
  rcases hp.2 with hα|hβ
  · exact Or.inl (hα.level o.positive.le (by linarith [hp.1,o.gap]))
  · exact Or.inr (hβ.level o.β_pos.le hp.1)

theorem level_disjoint (o : Offsets) : Disjoint (range (level o.α)) (range (level o.β)) := by
  rw [disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  exact (level_class o.positive.le i).exclusive (hj ▸ level_class o.β_pos.le j)

theorem levelMass_nonneg (τ : Measure Transfer) (a : ℝ) (i j : ℕ) :
    0 ≤ levelMass τ a i j := measureReal_nonneg

theorem TransferGrowth.positive (h : TransferGrowth τ b) {C : ℝ → ℝ → ℝ}
    (he : Represents (spatial τ) C) (a : ℝ) : Positive (levelMass τ a) := by
  refine ⟨levelMass_nonneg _ _,fun i j => ?_⟩
  have heq : (τ.map reverseLevel) {level a (i,j)} = τ {level a (i,j)} := by rw [h.symmetric he]
  rw [Measure.map_apply reverseLevel_measurable (measurableSet_singleton _),
    reverseLevel_singleton,level_reverse] at heq
  exact congrArg ENNReal.toReal heq.symm

end Quench.Thermal
end
