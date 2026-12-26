import Kpz.ThermalCorrected.StageCurrent

/-!
# The inputs of the induction for blocks on separated scales

The weights of the blocks, the amplitudes and the exchange relations satisfy the hypotheses of the induction over the blocks once the base is large.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.ThermalCurrent.Laurent.Powers (copies spacing)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {d e A b M : ℕ} [NeZero d] {γ : ℝ}

/-- Registers of different blocks have sizes that differ at least by a factor of two. -/
theorem blocks_double {K : ℕ} (hb : 2 ≤ b) {i j : Fin M × Fin K} (h : i.1 < j.1) : 2*blockSize A b i ≤ blockSize A b j := by
  have h' : i.1.val < j.1.val := h
  calc _ ≤ b*blockSize A b i := Nat.mul_le_mul_right _ hb
    _ = b^((A+2)*(i.1.val+2)+1) := by rw [blockSize,pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem base_le_size {K : ℕ} (hb : 1 ≤ b) (i : Fin M × Fin K) : b ≤ blockSize A b i := Nat.le_self_pow (by positivity) b

theorem size_le_top {K : ℕ} (hb : 1 ≤ b) (i : Fin M × Fin K) : blockSize A b i ≤ b^((A+2)*(M+1)) :=
  Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by have := i.1.isLt; omega))

theorem component_op (a : Fin 3) : ‖component a‖ ≤ 1 := by
  have h₁ : (HalfSpin.sigma a)ᴴ*HalfSpin.sigma a = 1 := by
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [HalfSpin.sigma,Matrix.mul_apply,Fin.sum_univ_two]
  have h₂ : ‖HalfSpin.basis a‖ ≤ 1 := by
    rw [HalfSpin.basis,norm_smul]
    have := norm_isometry h₁
    calc _ ≤ ‖(2:ℂ)⁻¹‖*1 := by gcongr
      _ ≤ 1 := by norm_num
  exact (Kpz.Experiment.norm_loc_op_le _ _).trans h₂

/-- The hypotheses of the induction over the blocks. -/
theorem blocks_inputs (hb : 2 ≤ b) {R : Registers Ω (Fin M × Fin (copies A b))} (hR : R.size = blockSize A b) (P : RegisterRows R d e γ) {τ : Fin M × Fin (copies A b) → ℝ}
    {V : Network HalfSpin.rows} {a : Fin 3} {h n p ρ k s N : ℕ} {z χ t C D ν ζ ε C₁ : ℝ} (hχ : 1 ≤ χ) (hC : 0 ≤ C) (hz : 0 < z) (h₂ : z ≤ C) (hγ : 2*γ ≤ C) (hD : 0 ≤ D)
    (hτ : ∀ i, 2*τ i ≤ D/(R.size i:ℝ)^p) (hsmall : χ^2*(C*M/(b:ℝ)^3) ≤ 1) (ht : M*(b:ℝ)^(2*A+1)*(D/(b:ℝ)^p)+χ*((n+1:ℕ)^2*(2*(C*M/(b:ℝ)^3)^(h+1))) ≤ t)
    (hC₁ : 0 ≤ C₁) (hamp : ∀ L, L <:+ blocks M (copies A b) → ∀ i l, normalizedHS (R.amplitude V (component a) L i l) ≤ C₁/(b:ℝ)^(A*L.length))
    (hν : C*C₁*M*(b:ℝ)^A/(b:ℝ)^(A*M) ≤ ν) (hs : s+N+k ≤ n+2) (hε : 0 ≤ ε)
    (hex : ∀ i j : Fin M × Fin (copies A b), i.1 < j.1 → ∀ x ≤ n+1, Exchanged (V.link (R.slot i) (R.slot j)) (liftRow (R.put j) (P.steps j (n+1)) 0 x : Joint Ω d (n+1))
      (liftRow (R.put i) (P.steps i (n+1)) 0 x : Joint Ω d (n+1)) ε)
    (hζ : (M*(b:ℝ)^(2*A+1))^2*ε ≤ ζ) :
    LevelInputs P n τ z V (component a) h ρ k s N χ 1 ν t ζ (blockWeight A b M C) (fun i => C₁/(b:ℝ)^(A*i)) (blocks M (copies A b)) := by
  have hb₁ : 1 ≤ b := by omega
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb₁
  have hsmall' : C*M/(b:ℝ)^3 ≤ 1 := le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hχ)) hsmall
  have hcard : ((blocks M (copies A b)).flatten.length:ℝ) = M*(b:ℝ)^(2*A+1) := by
    have h₁ : (blocks M (copies A b)).flatten.length = M*copies A b := by
      rw [List.length_flatten,List.map_congr_left (g:=fun _ => copies A b) fun T hT => blocks_width hT,List.map_const',List.sum_replicate,blocks_length,smul_eq_mul]
    rw [h₁,copies]
    push_cast
    ring
  refine ⟨fun T hT hh => ?_,fun T L hL => ?_,fun i hi => ?_,fun L hL i l => ?_,hamp,fun T L hL T' hT' x => ?_⟩
  · have h₁ := blocks_width hT
    rw [hh,List.length_nil,copies] at h₁
    exact absurd h₁ (Nat.pow_pos (by omega)).ne
  · exact blocks_bounds hb₁ hR P (by linarith) hC hz h₂ hγ hD hτ hsmall' ht hL
  · rw [blocks_length] at hi
    obtain ⟨w₁,w₂⟩ := blockWeight_le (A:=A) hb₁ hi hC
    refine ⟨w₁,?_,(blockWeight_mul hb₁ hi hC hC₁).trans hν⟩
    rw [← Real.sqrt_sq (by linarith : 0 ≤ χ),← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_one.mpr ?_
    exact (mul_le_mul_of_nonneg_left w₂ (sq_nonneg _)).trans hsmall
  · refine (amplitude_norm R V (component a) (blocks_nodup.sublist hL.sublist.flatten) i l).trans (component_op a)
  · obtain ⟨hTn,hLn,hd⟩ := List.nodup_append.mp (blocks_nodup.sublist (hL.sublist.flatten : (T::L).flatten.Sublist _) : (T++L.flatten).Nodup)
    have hord := (List.pairwise_cons.mp (blocks_order.sublist hL.sublist)).1
    have k₁ := list_exchange P (W:=V) (n:=n+1) (l:=0) (k:=s+x+k-1-ρ) (ε:=ε) hLn (hTn.sublist hT'.sublist) (fun i hi hi' => hd i (hT'.subset hi) i hi' rfl) fun i hi j hj => by
      obtain ⟨T₂,h₃,h₄⟩ := List.mem_flatten.mp hj
      exact hex i j (hord T₂ h₃ i (hT'.subset hi) j h₄) _ (by have := x.isLt; omega)
    refine le_trans k₁ (le_trans ?_ hζ)
    have h₅ : (T'.length:ℝ) ≤ M*(b:ℝ)^(2*A+1) := by
      rw [← hcard]
      exact_mod_cast hT'.length_le.trans ((List.sublist_append_left T L.flatten).trans (hL.sublist.flatten : (T::L).flatten.Sublist _)).length_le
    have h₆ : (L.flatten.length:ℝ) ≤ M*(b:ℝ)^(2*A+1) := by
      rw [← hcard]
      exact_mod_cast ((List.sublist_append_right T L.flatten).trans (hL.sublist.flatten : (T::L).flatten.Sublist _)).length_le
    calc _ ≤ (M*(b:ℝ)^(2*A+1))*((M*(b:ℝ)^(2*A+1))*ε) := by gcongr
      _ = _ := by ring

end Kpz.ThermalCorrected
