module

public import Quench.Protocol.Circle

/-!
# From equally spaced moments to pointwise bounds

The mark constants may depend on their labels. Even if all
coordinates have been displaced in complex time, it suffices for
each real part of a gap to retain half of its original lower bound.
The exponent does not change.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {X : κ → H →ₗ[ℂ] H}
    {b C : ℝ} {n : ℕ}

theorem wordTrace_bound {K : κ → ℝ} (h : ∀ a, ThermalCap ρ (X a) (K a) b)
    (l : Fin n → κ) (g : Angles n) (hg : ∀ j, g j ∈ Ioc (0:ℝ) 1)
    (z : Fin n → ℂ) (hm : n ≠ 0 → ∑ j, (z j).re = 1)
    (hz : ∀ j, g j/2 ≤ (z j).re) :
    ‖wordTrace ρ X l z‖ ≤ ∏ j, (K (l j) * 4^b *
      (min (g j) (g (finRotate n j)))^(-b)) := by
  by_cases hn : n = 0
  · subst n; simp [wordTrace]
  rw [wordTrace_split _ _ _ hn]
  let A := fun j => heatBlock ρ (X (l j)) (z (finRotate n j)/2) (z j/2)
  let r := fun j => (z (finRotate n j)/2).re + (z j/2).re
  have he (j) : TraceBound (A j) (r j)
      (K (l j) * 4^b * (min (g j) (g (finRotate n j)))^(-b)) := by
    apply (h (l j)).block (lt_min (hg _).1 (hg _).1) ((min_le_left _ _).trans (hg _).2)
    · rw [Complex.div_ofNat_re]
      linarith [min_le_right (g j) (g (finRotate n j)),hz (finRotate n j)]
    rw [Complex.div_ofNat_re]
    linarith [min_le_left (g j) (g (finRotate n j)),hz j]
  have hr : ∑ j, r j = 1 := by
    simp only [r,Complex.div_ofNat_re,Finset.sum_add_distrib,← Finset.sum_div]
    rw [Equiv.sum_comp (finRotate n) (fun j => (z j).re),hm hn]
    norm_num
  have ht := TraceBound.chronology he
  rw [hr] at ht
  exact ht.trace

structure ThermalFields (ρ : Density H) (X : κ → H →ₗ[ℂ] H) (C b : ℝ) : Prop where
  faithful : ρ.Faithful
  constant : 0 < C
  exponent : 0 ≤ b
  threshold : b < 1/2
  cap : ∀ a, ThermalCap ρ (X a) C b

open scoped Classical

def records (ρ : Density H) (X : κ → H →ₗ[ℂ] H) : Marks κ :=
  fun _ l x => if Ordered x then wordTrace ρ X l (fun j => circularGap x j) else 0

variable {x : Angles n}

theorem ThermalFields.complex_bound (h : ThermalFields ρ X C b)
    (l : Fin n → κ) (ho : Ordered x) (z : Fin n → ℂ)
    (hm : n ≠ 0 → ∑ j, (z j).re = 1) (hz : ∀ j, gaps n x j/2 ≤ (z j).re) :
    ‖wordTrace ρ X l z‖ ≤ (C*4^b)^n * gapProduct b (finRotate n) x := by
  have hg (j) : gaps n x j ∈ Ioc (0:ℝ) 1 :=
    ⟨ho.gaps_pos j,(ho.circularGap_ge _).trans (ho.circularGap_le _)⟩
  apply (wordTrace_bound h.cap l _ hg z hm hz).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem ThermalFields.pointwise (h : ThermalFields ρ X C b)
    (l : Fin n → κ) (ho : Ordered x) :
    ‖records ρ X n l x‖ ≤ (C*4^b)^n * gapProduct b (finRotate n) x := by
  rw [records,ite_eq_left ho]
  apply h.complex_bound l ho
  · intro hn; simp only [ofReal_re,circularGap_sum x hn]
  intro j
  rw [ofReal_re]
  exact (half_le_self (ho.gaps_pos _).le).trans (ho.circularGap_ge _)

end Quench.Protocol
end
