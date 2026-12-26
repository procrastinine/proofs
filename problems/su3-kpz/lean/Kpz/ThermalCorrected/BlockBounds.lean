import Kpz.ThermalCorrected.RegisterBlocks

/-!
# Total weights of the blocks

The sums of the inverse sizes over the last blocks are bounded by the first of these blocks. Together with the decay of the amplitudes this bounds the inputs of the induction over
the blocks by one power of the base.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.ThermalCurrent.Laurent.Powers (copies spacing)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A sum over registers in the last blocks. -/
theorem blocks_sum {M K A b j : ℕ} (hb : 1 ≤ b) {L : List (Fin M × Fin K)} (hL : L.Nodup) (hj : ∀ i ∈ L, j ≤ i.1.val) {f : Fin M × Fin K → ℝ} {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hf : ∀ i ∈ L, f i ≤ C/(blockSize A b i:ℝ)^p) : (L.map f).sum ≤ M*K*(C/((b:ℝ)^((A+2)*(j+2)))^p) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hl : (L.length:ℝ) ≤ M*K := by
    have := hL.length_le_card
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at this
    exact_mod_cast this
  have h₁ : (L.map f).sum ≤ L.length*(C/((b:ℝ)^((A+2)*(j+2)))^p) := by
    have h₀ := List.sum_le_card_nsmul (L.map f) (C/((b:ℝ)^((A+2)*(j+2)))^p) ?_
    · rwa [List.length_map,nsmul_eq_mul] at h₀
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    refine (hf i hi).trans ?_
    have h₂ : (b:ℝ)^((A+2)*(j+2)) ≤ (blockSize A b i:ℝ) := by
      rw [blockSize,Nat.cast_pow]
      exact pow_le_pow_right₀ hb' (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hj i hi) 2))
    gcongr
  exact h₁.trans (mul_le_mul_of_nonneg_right hl (by positivity))

/-- The bound on the weight of the blocks from a given one on. -/
def blockWeight (A b M : ℕ) (C : ℝ) (i : ℕ) : ℝ := C*(M*(b:ℝ)^(2*A+1)/(b:ℝ)^((A+2)*(M+1-i)))

theorem blockWeight_le {A b M i : ℕ} (hb : 1 ≤ b) (hi : i < M) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ blockWeight A b M C i ∧ blockWeight A b M C i ≤ C*M/(b:ℝ)^3 := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith
  refine ⟨by unfold blockWeight; positivity,?_⟩
  have h₁ : (b:ℝ)^(2*A+1)*(b:ℝ)^3 ≤ (b:ℝ)^((A+2)*(M+1-i)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hb' (by have : 2 ≤ M+1-i := by omega
                                    nlinarith)
  rw [blockWeight,mul_div_assoc,show C*(M:ℝ)/(b:ℝ)^3 = C*(M*(1/(b:ℝ)^3)) by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)) hC
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h₁

/-- The weight of the blocks and the size of the amplitudes balance. -/
theorem blockWeight_mul {A b M i : ℕ} (hb : 1 ≤ b) (hi : i < M) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) : blockWeight A b M C i*(D/(b:ℝ)^(A*i)) ≤ C*D*M*(b:ℝ)^A/(b:ℝ)^(A*M) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith
  have h₁ : (b:ℝ)^(2*A+1)*(b:ℝ)^(A*M) ≤ (b:ℝ)^A*((b:ℝ)^((A+2)*(M+1-i))*(b:ℝ)^(A*i)) := by
    rw [← pow_add,← pow_add,← pow_add]
    refine pow_le_pow_right₀ hb' ?_
    obtain ⟨k,rfl⟩ : ∃ k, M = i+1+k := ⟨M-i-1,by omega⟩
    rw [show i+1+k+1-i = k+2 by omega]
    nlinarith
  rw [blockWeight,show C*(M*(b:ℝ)^(2*A+1)/(b:ℝ)^((A+2)*(M+1-i)))*(D/(b:ℝ)^(A*i)) = C*D*M*((b:ℝ)^(2*A+1)/((b:ℝ)^((A+2)*(M+1-i))*(b:ℝ)^(A*i))) by
    field_simp,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact h₁

/-- The bounds for the lists of registers in the last blocks. -/
theorem blocks_bounds {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {d e A b M h n p : ℕ} [NeZero d] {γ z χ t C D : ℝ} (hb : 1 ≤ b) {R : Registers Ω (Fin M × Fin (copies A b))} (hR : R.size = blockSize A b)
    (P : RegisterRows R d e γ) {τ : Fin M × Fin (copies A b) → ℝ} (hχ : 0 ≤ χ) (hC : 0 ≤ C) (hz : 0 < z) (h₂ : z ≤ C) (hγ : 2*γ ≤ C) (hD : 0 ≤ D) (hτ : ∀ i, 2*τ i ≤ D/(R.size i:ℝ)^p)
    (h₁ : C*M/(b:ℝ)^3 ≤ 1) (ht : M*(b:ℝ)^(2*A+1)*(D/(b:ℝ)^p)+χ*((n+1:ℕ)^2*(2*(C*M/(b:ℝ)^3)^(h+1))) ≤ t)
    {T : List (Fin M × Fin (copies A b))} {L : List (List (Fin M × Fin (copies A b)))} (hL : T::L <:+ blocks M (copies A b)) :
    ListBounds P n τ z h χ (blockWeight A b M C L.length) t (T++L.flatten) := by
  refine ⟨fun B hB hBD => ?_⟩
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hLM : L.length < M := by
    have := hL.length_le
    rw [blocks_length,List.length_cons] at this
    omega
  have hj (i) (hi : i ∈ B) : M-1-L.length ≤ i.1.val := by
    have := suffix_level hL (i:=i) (hBD i hi)
    rw [List.length_cons] at this
    omega
  have hs (i) : (1:ℝ) ≤ R.size i := by
    rw [hR,blockSize]
    exact_mod_cast Nat.one_le_pow _ _ hb
  have hw₀ := blockWeight_le (A:=A) hb hLM hC
  have hK : (copies A b:ℝ) = (b:ℝ)^(2*A+1) := by rw [copies,Nat.cast_pow]
  have key {f : Fin M × Fin (copies A b) → ℝ} (hf : ∀ i ∈ B, f i ≤ C/R.size i) : (B.map f).sum ≤ blockWeight A b M C L.length := by
    have k := blocks_sum (A:=A) hb hB hj hC (p:=1) (f:=f) fun i hi => by rw [pow_one,← hR]; exact hf i hi
    refine k.trans (le_of_eq ?_)
    rw [hK,pow_one,blockWeight,show M-1-L.length+2 = M+1-L.length by omega]
    ring
  have k₁ : P.load B ≤ blockWeight A b M C L.length := key (f:=fun i => 2*(γ/R.size i)) fun i _ => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hγ (Nat.cast_nonneg _)
  have k₂ : R.weight z B ≤ blockWeight A b M C L.length := key fun i _ =>
    (rate_size hz (by exact_mod_cast hs i)).2.trans (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg _))
  have k₃ : 2*(B.map τ).sum ≤ M*(b:ℝ)^(2*A+1)*(D/(b:ℝ)^p) := by
    have k := blocks_sum (A:=A) (j:=0) hb hB (fun _ _ => Nat.zero_le _) hD (p:=p) (f:=fun i => 2*τ i) fun i _ => by rw [← hR]; exact hτ i
    rw [hK,List.sum_map_mul_left] at k
    refine k.trans ?_
    have : (b:ℝ) ≤ (b:ℝ)^((A+2)*(0+2)) := le_self_pow₀ hb' (by positivity)
    gcongr
  refine ⟨k₁.trans (hw₀.2.trans h₁),k₂,?_⟩
  refine le_trans (add_le_add k₃ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hχ)) ht
  rw [two_mul]
  exact add_le_add (pow_le_pow_left₀ (P.load_nonneg B) (k₁.trans hw₀.2) _) (pow_le_pow_left₀ (R.weight_nonneg z B) (k₂.trans hw₀.2) _)

end Kpz.ThermalCorrected
