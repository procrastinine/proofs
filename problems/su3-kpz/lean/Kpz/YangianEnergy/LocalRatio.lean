import Kpz.ThermalState.Embedding
import Kpz.YangianEnergy.OpenCut

/-!
# A local replacement for the Gibbs correction at the seam

At radius p the correction acts on the first and last p sites
only. Its approximation error is geometric, uniformly over bonds
in a bounded set. The inverse partition-function ratio has the
same volume-independent bound as the reverse correction.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

namespace Seam

open Amplification

variable {n d p : ℕ} [NeZero d] {h : Two d} (hL : 4 ≤ n+1)

def endsOnly (p : ℕ) (X : Obs d (n+1)) :=
  Avoid (fun i => p ≤ i.val ∧ i.val < n+1-p) X

omit [NeZero d] in
lemma end_link (h : Two d) {i : Fin (n+1)} (hi : i ∈ front n p) :
    endsOnly p (link hL h i) := by
  rw [mem_front, distance] at hi
  intro k hk a b
  have h₁ : k ≠ i := by rintro rfl; omega
  have h₂ : k ≠ i+1 := by
    intro e
    subst k
    rw [Fin.val_add_one] at hk
    split at hk
    · subst i
      simp only [Fin.val_last] at hi
      omega
    · omega
  rw [siteMU_E]
  exact (loc_pair _ h₁ h₂ _ _).symm.eq

def adjustment (h : Two d) (β : ℝ) (p : ℕ) : Obs d (n+1) :=
  weight (partialEnergy (unwrapped hL h) p) (-β) * weight (partialEnergy (link hL h) p) β

omit [NeZero d] in
theorem adjustment_local (h : Two d) (β : ℝ) (p : ℕ) :
    endsOnly p (adjustment hL h β p) := by
  have h₁ : endsOnly p (partialEnergy (link hL h) p) :=
    Avoid.sum _ _ fun _ hi => end_link hL h hi
  have h₂ : endsOnly p (partialEnergy (unwrapped hL h) p) := by
    refine Avoid.sum _ _ fun i hi => ?_
    unfold unwrapped
    split
    · exact Avoid.zero
    · exact end_link hL h hi
  exact Avoid.mul (Avoid.boltzmann h₂ _) (Avoid.boltzmann h₁ _)

omit [NeZero d] in
lemma adjust_corner (h : Two d) (β : ℝ) (p : ℕ) :
    imaginary (direct (window (unwrapped hL h) (link hL h) (-β) p))
      1 (corner (1 : Obs d (n+1))) = corner (adjustment hL h β p) := by
  rw [imaginary_corner, Matrix.mul_one]
  simp only [window, Bool.false_eq_true, ite_false, ite_true, adjustment, weight,
    ← smul_neg, neg_smul, one_smul, neg_neg]

lemma adjustment_full (hh : hᴴ = h) (β : ℝ) :
    adjustment hL h β (n+1) =
      weight (bondEnergy (openBond hh) (univ : Finset (Fin n))) (-β) *
        weight (hamiltonian hL h) β := by
  rw [adjustment, partial_full, partial_full, open_sum hL hh, hamiltonian]

theorem adjustment_estimate (h : Two d) {K : ℝ} (hk : ‖h‖ ≤ K) (β : ℝ)
    (hp : p ≤ n+1) :
    ‖adjustment hL h β p‖ ≤ factor K β ∧
    ‖adjustment hL h β (n+1) - adjustment hL h β p‖ ≤ factor K β * (1/2)^p := by
  have hm : ∀ i, i ≠ Fin.last n → unwrapped hL h i = link hL h i :=
    fun _ hi => ite_eq_right hi
  have he := ratio_layers _ _ (-β) ((norm_nonneg _).trans hk)
    (unwrap_band hL h) (link_band hL h h) (fun i => (unwrap_norm hL h i).trans hk)
    (fun i => (link_norm hL h i).trans hk) hm
  have hz : window (unwrapped hL h) (link hL h) (-β) 0 = 0 := by
    funext b
    rw [window, partial_zero, smul_zero, Pi.zero_apply]
  have hb := he.bounded p
  have ht := he.truncation hp
  rw [hz, map_zero, norm_zero, mul_zero, zero_add, adjust_corner, corner_norm, corner_norm,
    norm_one, one_mul, abs_neg] at hb
  rw [hz, map_zero, norm_zero, mul_zero, zero_add, adjust_corner, adjust_corner,
    corner_sub, corner_norm, corner_norm, norm_one, one_mul, abs_neg] at ht
  refine ⟨hb, ht.trans ?_⟩
  unfold factor
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_left
  · positivity
  · norm_num

omit [NeZero d] in
lemma adjustment_identity {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H O : Mat ι} (hh : Hᴴ = H) (ho : Oᴴ = O) (A : Mat ι) (β : ℝ) :
    gibbs H β A - gibbs O β A = gibbs H β (weight H (-β) * weight O β) *
      connected O β (weight O (-β) * weight H β) A := by
  rw [connected, gibbs, gibbs, gibbs, gibbs, gibbs, ← mul_assoc (weight H β),
    ← mul_assoc (weight O β), ← mul_assoc (weight O β), weight_mul_neg, weight_mul_neg,
    one_mul, one_mul]
  rw [← partition, ← partition]
  have hp := partition_ne_zero H β hh
  have hq := partition_ne_zero O β ho
  field_simp

lemma reverse_cost (hh : hᴴ = h) {K β : ℝ} (hk : ‖h‖ ≤ K) :
    ‖weight (hamiltonian hL h) (-β) *
      weight (bondEnergy (openBond hh) (univ : Finset (Fin n))) β‖ ≤ factor K β := by
  rw [← open_sum hL hh]
  have he := ratio _ _ (-β) ((norm_nonneg _).trans hk) (link_band hL h h)
    (unwrap_band hL h) (fun i => (link_norm hL h i).trans hk)
    (fun i => (unwrap_norm hL h i).trans hk) (fun i hi => (ite_eq_right hi).symm)
  rw [neg_neg, factor, abs_neg] at he
  exact he

theorem seam_cost (hh : hᴴ = h) {K β : ℝ} (hk : ‖h‖ ≤ K) (A : Obs d (n+1)) :
    ‖gibbs (hamiltonian hL h) β A -
      gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) β A‖ ≤
      factor K β * ‖connected (bondEnergy (openBond hh) (univ : Finset (Fin n))) β
        (adjustment hL h β (n+1)) A‖ := by
  have hh' := hamiltonian_star hL hh
  have ho := bondEnergy_herm (openBond hh) (univ : Finset (Fin n))
  rw [adjustment_identity hh' ho, norm_mul, adjustment_full hL hh]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_gibbs_le _ _ _ hh').trans ?_
  exact reverse_cost hL hh hk

end Seam

open Kpz.Setting

variable {d L : ℕ} [NeZero d] [NeZero L] {h : Two d} {f : One d}

/-- The Gibbs exponent on a ring, with the sign convention of the free interval. -/
def ringEnergy (hL : 4 ≤ L) (h : Two d) (β : ℝ) (f : One d) :=
  β • hamiltonian hL h - charge f

omit [NeZero d] in
lemma ringEnergy_herm (hL : 4 ≤ L) (hh : hᴴ = h) (β : ℝ) (hf : fᴴ = f) :
    (ringEnergy hL h β f)ᴴ = ringEnergy hL h β f := by
  simp [ringEnergy,hamiltonian_star hL hh,charge_star hf]

lemma open_conserves (hh : hᴴ = h) :
    (openBond hh).Conserves f ↔ Commute h (total f) := by
  have he : Function.Injective (toCfg (n:=d)) := (reindex (cfgEquiv d) (cfgEquiv d)).injective
  rw [commute_iff_eq,← he.eq_iff,toCfg_mul,toCfg_mul]
  change _ ↔ toCfg h * toCfg (f ⊗ₖ 1 + 1 ⊗ₖ f) = toCfg (f ⊗ₖ 1 + 1 ⊗ₖ f) * toCfg h
  rw [toCfg_add,toCfg_kron_one,toCfg_one_kron]
  rfl

namespace Seam

/-- The field cancels from the ratio because it commutes with both energies. -/
lemma cancel_field {ι : Type} [Fintype ι] [DecidableEq ι]
    {H O Q : Mat ι} (hc : Commute H Q) (ho : Commute O Q) (β : ℝ) :
    weight (β • H - Q) (-1) * weight (β • O - Q) 1 = weight H (-β) * weight O β := by
  have ha : weight (β • H - Q) (-1) = weight H (-β) * weight Q 1 := by
    simp only [weight,neg_smul,one_smul,smul_neg,neg_neg,sub_eq_add_neg]
    exact Matrix.exp_add_of_commute _ _ ((hc.smul_left β).neg_right)
  have hb : weight (β • O - Q) 1 = weight Q (-1) * weight O β := by
    rw [weight,one_smul,neg_sub, sub_eq_add_neg, weight, neg_smul, one_smul, neg_neg,weight,smul_neg]
    exact Matrix.exp_add_of_commute _ _ ((ho.symm.smul_right β).neg_right)
  rw [ha,hb,Matrix.mul_assoc,← Matrix.mul_assoc (weight Q 1),weight_mul_neg,one_mul]

theorem field_cost {n : ℕ} (hL : 4 ≤ n+1) (hh : hᴴ = h) {K β : ℝ}
    (hk : ‖h‖ ≤ K) (hf : (openBond hh).Conserves f) (hf' : fᴴ = f) (A : Obs d (n+1)) :
    ‖gibbs (ringEnergy hL h β f) 1 A - gibbs (fieldEnergy (openBond hh) β f n) 1 A‖ ≤
      factor K β * ‖connected (fieldEnergy (openBond hh) β f n) 1
        (adjustment hL h β (n+1)) A‖ := by
  have he := ringEnergy_herm hL hh β hf'
  have ho := fieldEnergy_herm (openBond hh) β hf' n
  have hq := hamiltonian_charge hL ((open_conserves hh).mp hf)
  have hc : Commute (bondEnergy (openBond hh) (univ : Finset (Fin n))) (charge f) := by
    rw [← HZ_all]
    exact (openBond hh).HZ_comm_total hf 0 (n+1)
  have ht : fieldEnergy (openBond hh) β f n =
      β • bondEnergy (openBond hh) (univ : Finset (Fin n)) - charge f := by
    rw [fieldEnergy,HZ_all,charge]
  rw [adjustment_identity he ho,norm_mul,adjustment_full hL hh]
  refine mul_le_mul (le_trans (norm_gibbs_le _ _ _ he) ?_) ?_ (norm_nonneg _) ((norm_nonneg _).trans (reverse_cost hL hh (β:=β) hk))
  · rw [ringEnergy,ht,cancel_field hq hc]
    exact reverse_cost hL hh hk
  · rw [ht,ringEnergy,cancel_field hc hq]

end Seam

end Kpz.Yangian.Periodic
