import Kpz.YangianBoundary.CutApproximation

/-!
# Exponential clustering without translation invariance

For an arbitrary sequence of Hermitian interactions of common
range and norm bound, the cost of restoring any cut is uniform.
The oscillation estimate for positive observables then gives an
exponential bound independent of the volume and the local dimension.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

namespace FiniteRange

variable {d n w a b t : ℕ} [NeZero d] {K β : ℝ}
    {A : Fin n → Obs d n} (h : FiniteRange A w K)

include h

lemma factored {k p : ℕ} (hk : k ≤ p) (hp : p ≤ n) (β : ℝ) :
    ThermalCut p (∑ i, tail w A k i) (∑ i, head w A k p i) (∑ i, tail w A p i) β
      (relative w p (tail w A k) (gap w A k p) (β/2) n) where
  full := (h.tail_range k).total_herm
  left := (h.head_range k p).total_herm
  right := (h.tail_range p).total_herm
  before := h.head_before k p
  after := h.tail_after p
  factor := by
    have hc := commute_separate (h.head_before k p) (h.tail_after p)
    rw [relative_full _ _ h.positive hp, Matrix.mul_assoc _ (weight (∑ i, head w A k p i) _),
      ← weight_split hc, h.gap_eq hk]
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    rw [Matrix.mul_assoc,weight_neg_mul,Matrix.mul_one]

theorem cuts (ht : |β/2| ≤ 1) :
    Cuts (fun k => ∑ i, tail w A k i) β (limitCost w K) where
  herm k := (h.tail_range k).total_herm
  cut k p hk hp := by
    have hs := h.tail_range k
    have hu := h.gap_range k p
    have he := tail_gap p k A w
    exact ⟨{
      L := _
      E := _
      piece := restore w p (tail w A k) (gap w A k p) (β/2)
      cut := h.factored hk.le hp.le _
      one_le := h.large_cost
      controlled := restore_control hs hu he ht _
      piece_control := fun r => restore_control hs hu he ht (count w n r)
      piece_left := fun r => (restore_local hs hu hp.le (β/2) r).1
      piece_right := fun r => (restore_local hs hu hp.le (β/2) r).2
      piece_error := restore_error hs hu he ht
      piece_full := restore_full .. }⟩

theorem decay (B : Buffer (limitCost w K)) {X Y : Obs d n}
    (hx : Before a X) (hy : After b Y) (hb : b ≤ n) (ht : t = 0 ∨ a+2*t+1 ≤ b) :
    ‖connected (∑ i, A i) 1 X Y‖ * B.q^t ≤ B.coeff * ‖X‖ * ‖Y‖ := by
  by_cases hz : t = 0
  · rw [hz,pow_zero,mul_one]
    have hq := B.two_le
    exact (norm_connected _ _ h.total_herm X Y).trans (by gcongr)
  have he := B.connected_decay (h.cuts (β := 1) (by norm_num)) hy hb
    (t := t) (p := a+1) (k := 0) (by omega) (by omega) (by omega) (hx.weaken (by omega))
  rwa [tail_zero] at he

omit h [NeZero d] in
lemma sufficient (hw : 1 ≤ w) (hk : 0 ≤ K) : 1 ≤ limitCost w K := by
  have hc : 1 ≤ boundCost w K := Real.one_le_exp (by unfold layerCost; positivity)
  exact le_trans (by linarith : 1 ≤ 2 * boundCost w K) (cost_le hw _)

omit h [NeZero d] in
theorem exponential (hw : 1 ≤ w) (hk : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {d n : ℕ} [NeZero d] {A : Fin n → Obs d n}, FiniteRange A w K →
      ∀ {a b : ℕ} {X Y : Obs d n}, Before a X → After b Y → b ≤ n →
      ‖connected (∑ i, A i) 1 X Y‖ ≤ C * ρ^(b-a) * ‖X‖ * ‖Y‖ := by
  obtain ⟨B⟩ := buffer_exists (sufficient hw hk)
  have hq := B.rate
  have hp := B.qpos
  have hc := B.coeff_pos
  refine ⟨B.coeff*B.q, (Real.sqrt B.q)⁻¹, by positivity,by positivity,
    inv_lt_one_of_one_lt₀ (by simpa using Real.sqrt_lt_sqrt (by norm_num) hq), ?_⟩
  intro d n _ A h a b X Y hx hy hb
  let t := (b-a-1)/2
  have ht : t = 0 ∨ a+2*t+1 ≤ b := by unfold t; omega
  have hs := h.decay B hx hy hb ht
  have hq' : 1 < Real.sqrt B.q := by simpa using Real.sqrt_lt_sqrt (by norm_num) hq
  have e : (Real.sqrt B.q)^(b-a) ≤ B.q * B.q^t := by
    calc
      _ ≤ (Real.sqrt B.q)^(2*(t+1)) := pow_le_pow_right₀ hq'.le (by unfold t; omega)
      _ = _ := by rw [pow_mul,Real.sq_sqrt hp.le,pow_succ']
  rw [inv_pow, ← div_eq_mul_inv,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖connected (∑ i, A i) 1 X Y‖ * (B.q * B.q^t) := by gcongr
    _ = ‖connected (∑ i, A i) 1 X Y‖ * B.q^t * B.q := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs hp.le).trans_eq (by ring)

omit h [NeZero d] in
theorem thermal (hw : 1 ≤ w) (hk : 0 ≤ K) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {d n : ℕ} [NeZero d] {A : Fin n → Obs d n}, FiniteRange A w K →
      ∀ {β : ℝ}, |β| ≤ T → ∀ {a b : ℕ} {X Y : Obs d n},
      Before a X → After b Y → b ≤ n →
      ‖connected (∑ i, A i) β X Y‖ ≤ C * ρ^(b-a) * ‖X‖ * ‖Y‖ := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := exponential hw (mul_nonneg hT hk)
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro d n _ A h β hβ a b X Y hx hy hb
  have hh := he ((h.scale β).widen le_rfl (mul_le_mul_of_nonneg_right hβ hk)) hx hy hb
  have hw' : weight (∑ i, (β • A) i) 1 = weight (∑ i, A i) β := by
    simp only [Pi.smul_apply,← Finset.smul_sum,weight,one_smul,smul_neg]
  simpa only [connected,gibbs,partition,hw'] using hh

end FiniteRange
end Kpz.ThermalState
