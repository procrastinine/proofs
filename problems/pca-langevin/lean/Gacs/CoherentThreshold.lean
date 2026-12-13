import Gacs.CoherentWalk

/-!
# Uniform stability of NEC for coherent perturbations at every power above one

The hypothesis is the per-site, per-stage bound on the sum of the operator
norm changes of gates whose supports have at least a given size. The
conclusion concerns the Born probability of the incorrect output. The
bound is independent of the depth, space and environment of the circuit.
-/

open Real Gacs.Toom Gacs.Smooth Gacs.Hybrid.Power Filter Topology

noncomputable section

namespace Gacs.Hybrid.Coherent

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
  {w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep)} (e : Experiment w (fun _ => true))
  {p ρ : ℝ} {B K : ℕ}

/-- Keep a finite initial group of sizes for the direct, first-order bound.
The remaining groups have a summable majorant independent of the strength. -/
theorem output (h : Tail e.records p ρ)
    (hB : 16 ≤ B) (hb : growth B ≤ (B:ℝ)^p) (hp : 1 < p) (hρ : 0 ≤ ρ)
    (hK : 1 ≤ K) (hc : 1732*(64*B:ℝ)*(K*ρ*growth B) ≤ 1)
    (hk : 16 * B * coeff B K 0 * (B+1:ℝ) ≤ 1)
    (M t : ℕ) (x : ℤ × ℤ) (ht : w.active t x) :
    ‖select {a | w.record t x a = false} e.output‖ ≤
      (24*(B:ℝ)^M)^3 * ρ + decay B ^ M * (1-decay B)⁻¹ := by
  let A := {a | w.record t x a = false}
  let E := Dense e.records (t,x) (8*B^M) 1
  let f := fun j => Dense e.records (t,x) (length B (B^M) j) (B^M*B^j)
  have h₂ : 2 ≤ B := by omega
  have hN : 1 ≤ B^M := Nat.one_le_pow _ _ (by omega)
  have he : ∀ a ∈ A, a ∈ E ∨ a ∈ ⋃ j, f j := by
    intro a ha
    have he' : w.history (fun _ => true) a (t+1) x = false :=
      (w.history_record _ _ ht).trans ha
    rcases bad_cover e.records h₂ hN t x a (fun _ => rfl) Set.Subset.rfl he'
      with h' | ⟨j,h'⟩
    · exact Or.inl h'
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,h'⟩)
  refine (select_subadditive e.output A E _ he).trans (add_le_add ?_ ?_)
  · have hh := first h hρ (show 1 ≤ 8*B^M by omega) (t,x)
    change ‖select E e.output‖ ≤ (3*(↑(8*B^M:ℕ):ℝ))^3 * ρ at hh
    push_cast at hh
    exact hh.trans_eq (by ring)
  · have hd := decay_range h₂
    have hg := (summable_geometric_of_lt_one hd.1.le hd.2).mul_left (decay B^M)
    refine (select_count e.output f _ hg ?_).trans_eq ?_
    · intro j
      have hh := dense e h hB hb hp hρ hK hc hk (M+j) (t,x)
      have hl : length B 1 (M+j) = length B (B^M) j := by
        unfold Power.length
        rw [Nat.add_assoc, pow_add]
        ring
      rw [hl, pow_add, pow_add] at hh
      exact hh
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hd.1.le hd.2]

theorem params (hB : 16 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K M : ℕ) (ρ : ℝ), 1 ≤ K ∧ 0 < ρ ∧
      1732*(64*B:ℝ)*(K*ρ*growth B) ≤ 1 ∧
      16 * B * coeff B K 0 * (B+1:ℝ) ≤ 1 ∧
      (24*(B:ℝ)^M)^3 * ρ + decay B ^ M * (1-decay B)⁻¹ ≤ δ := by
  have h₂ : 2 ≤ B := by omega
  obtain ⟨K,hK,ε,hε,hk⟩ := choose_params h₂
  have hd := decay_range h₂
  have hlim : Tendsto (fun m : ℕ => decay B^m * (1-decay B)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hd.1.le hd.2).mul_const ((1-decay B)⁻¹)
  obtain ⟨M,hM⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ/2))).exists
  let C := 1732*(64*B:ℝ)*(K*growth B)
  let R := (24*(B:ℝ)^M)^3
  have hg := growth_pos B
  have hC : 0 < C := by unfold C; positivity
  have hR : 0 < R := by unfold R; positivity
  let ρ := min (1/C) (δ/2/R)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨K,M,ρ,hK,hρ,?_,?_,?_⟩
  · have hh : C*ρ ≤ 1 := (le_div_iff₀' hC).mp (min_le_left _ _)
    unfold C at hh
    linarith
  · have hx : coeff B K 0 ≤ coeff B K ε := by
      unfold coeff
      exact add_le_add_right (mul_le_mul_of_nonneg_left hε.le (by positivity)) _
    exact le_trans (by gcongr) hk
  · have hh : R*ρ ≤ δ/2 := (le_div_iff₀' hR).mp (min_le_right _ _)
    change decay B ^ M * (1-decay B)⁻¹ < δ/2 at hM
    exact (add_le_add hh hM.le).trans_eq (add_halves δ)

/-- All powers strictly above one suffice for arbitrary weak coherent gates
in the two-bank implementation, in update coordinates. -/
theorem local_threshold {δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω]
      (w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep))
      (e : Experiment w (fun _ => true)), LocalTail e.records p ρ →
      ∀ t x, w.active t x → ‖select {a | w.record t x a = false} e.output‖ ^ 2 ≤ δ := by
  obtain ⟨B,hB,hb⟩ := choose_growth hp
  obtain ⟨K,M,ρ,hK,hρ,hc,hk,ht⟩ := params hB (Real.sqrt_pos.mpr hδ)
  refine ⟨ρ,hρ,?_⟩
  rintro Ω _ _ w e ⟨s,hs,hu⟩ t x ha
  have h : Tail e.records p ρ := ⟨s,hs,hu⟩
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((output e h hB hb hp hρ.le hK hc hk M t x ha).trans ht) 2).trans_eq (Real.sq_sqrt hδ.le)

/-- A sufficient power above one in physical gate coordinates, allowing
a persistent bath, arbitrary distances, and arbitrary ordering of the gates
within a stage. -/
theorem site_threshold {δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω]
      (w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep))
      (e : Experiment w (fun _ => true)), NECInputs w → SiteTail e p ρ →
      ∀ t x, w.active t x → ‖select {a | w.record t x a = false} e.output‖ ^ 2 ≤ δ := by
  obtain ⟨u,hu,hh⟩ := local_threshold hp hδ
  refine ⟨u / (4*4^p), by positivity, ?_⟩
  intro Ω _ _ w e hi hs
  have ha := charge_sites e hi (by linarith : 0 ≤ p) (by positivity) hs
  rw [show 4 * (u / (4*4^p)) * 4^p = u by field_simp] at ha
  exact hh Ω w e ha

end Gacs.Hybrid.Coherent
