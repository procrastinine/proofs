import Kpz.YangianCorrected.Rotor

/-!
# Commutators at other rapidities

The commutators of an operator with the entries of the matrix at one
rapidity control those at every bounded rapidity. The crossing relation
moves the rapidity by units of -i, up to the inverse square root of the
small number, and interpolation from these points gives all others.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Pencil
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {K δ : ℝ} (G : Rotor α K δ)

theorem drift_chain (hδ : 0 ≤ δ) (hK : 0 ≤ K) (F : Mat α) (j : ℕ) (hj : δ*(j:ℝ)^2 ≤ 1/4) :
    drift F (G.at' (node j)) ≤ Real.exp ((K+4)*(δ*(j:ℝ)^2))*drift F (G.at' 0) := by
  induction j with
  | zero => simp [node]
  | succ j ih =>
    have hj₁ : (j:ℝ) ≤ ((j+1:ℕ):ℝ)^2 := by push_cast; nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hj₂ : (j:ℝ)^2 ≤ ((j+1:ℕ):ℝ)^2 := by push_cast; nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have he : node (j+1) = node j-Complex.I := by simp only [node]; push_cast; ring
    have h := G.drift_step hδ F (node j)
      (by rw [norm_node]; exact (mul_le_mul_of_nonneg_left hj₁ hδ).trans hj)
    rw [he]
    refine h.trans ?_
    rw [norm_node]
    calc _ ≤ Real.exp ((K+4)*(δ*(1+j)))*(Real.exp ((K+4)*(δ*(j:ℝ)^2))*drift F (G.at' 0)) := by
          gcongr
          exact ih ((mul_le_mul_of_nonneg_left hj₂ hδ).trans hj)
      _ ≤ _ := by
          rw [← mul_assoc,← Real.exp_add,← mul_add,← mul_add]
          have := drift_nonneg F (G.at' 0)
          gcongr
          push_cast
          nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem hs_scalar (F : Mat α) :
    normalizedHS (flatten (Fundamental.scalar F)) = normalizedHS F := by
  rw [← sq_eq_sq₀ (normalizedHS_nonneg _) (normalizedHS_nonneg _),hs_flatten]
  have hz : normalizedHS (0 : Mat α) = 0 := by simp [normalizedHS,hn]
  simp only [Fin.sum_univ_two,Fundamental.scalar]
  simp [hz]
  ring

theorem drift_trivial (F : Mat α) (X : Block (Mat α)) :
    drift F X ≤ 2*(‖flatten X‖*normalizedHS F) := by
  have hs := hs_scalar F
  rw [drift,Ring.lie_def,map_sub,map_mul,map_mul,two_mul]
  refine (Kpz.Profile.Scatter.hs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← hs]
    exact hs_mul_left _ _
  · rw [← hs,mul_comm]
    exact hs_mul_right _ _

/-- A choice of the distance between the interpolation points. -/
theorem exists_spacing {ρ δ : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 < δ) (hs : ρ*Real.sqrt δ ≤ 1/2) :
    ∃ R : ℕ, 1 ≤ R ∧ ρ*R*δ ≤ Real.sqrt δ ∧ ρ*R*δ ≤ 1/2 ∧ δ*(ρ*R)^2 ≤ 1/4 ∧
      (R:ℝ)⁻¹ ≤ 4*ρ*Real.sqrt δ := by
  have hq := Real.sqrt_pos.mpr hδ
  have hq₂ := Real.sq_sqrt hδ.le
  let x := (2*ρ*Real.sqrt δ)⁻¹
  have hx₁ : 1 ≤ x := (one_le_inv₀ (by positivity)).mpr (by linarith)
  have hx : ρ*x*Real.sqrt δ = 1/2 := by simp only [x]; field_simp
  have h₁ : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by linarith)
  have h₂ : x < ⌊x⌋₊+1 := Nat.lt_floor_add_one x
  have h₃ : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx₁
  have h₄ : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h₃
  have h₅ : ρ*⌊x⌋₊*Real.sqrt δ ≤ 1/2 := by rw [← hx]; gcongr
  have h₆ : ρ*⌊x⌋₊*δ = ρ*⌊x⌋₊*Real.sqrt δ*Real.sqrt δ := by rw [mul_assoc _ (Real.sqrt δ),← sq,hq₂]
  have h₇ : Real.sqrt δ ≤ 1/2 := (le_mul_of_one_le_left hq.le hρ).trans hs
  have h₈ : ρ*⌊x⌋₊*δ ≤ 1/2*Real.sqrt δ := by rw [h₆]; gcongr
  refine ⟨⌊x⌋₊,h₃,by linarith,by linarith,?_,?_⟩
  · calc δ*(ρ*⌊x⌋₊)^2 = (ρ*⌊x⌋₊*Real.sqrt δ)^2 := by rw [mul_pow _ (Real.sqrt δ),hq₂]; ring
      _ ≤ (1/2)^2 := by gcongr
      _ = 1/4 := by norm_num
  · rw [inv_le_comm₀ (by positivity) (by positivity)]
    have : (4*ρ*Real.sqrt δ)⁻¹ = x/2 := by simp only [x]; field_simp; norm_num
    rw [this]
    linarith

/-- Commutators at a bounded rapidity from those at zero. -/
theorem drift_shift (hK : 0 ≤ K) (W : ℝ) (h : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α]
    [DecidableEq α] [Nonempty α] {δ : ℝ} (G : Rotor α K δ) (F : Mat α) (w : ℂ),
    0 < δ → δ ≤ 1 → ‖w‖ ≤ W →
    drift F (G.at' w) ≤ C*(drift F (G.at' 0) + δ^h*normalizedHS F) := by
  let ρ : ℝ := |W|+2*h+1
  have hρ₁ : 1 ≤ ρ := by simp only [ρ]; have := abs_nonneg W; have : (0:ℝ) ≤ h := by positivity
                         linarith
  have hρ : 0 < ρ := by linarith
  have hb (k : ℕ) (hk : k < 2*h) : ‖node k‖ ≤ ρ := by
    rw [norm_node]
    have h₁ : (k:ℝ) ≤ 2*h := by exact_mod_cast hk.le
    simp only [ρ]
    linarith [abs_nonneg W]
  obtain ⟨D,hD,hi⟩ := interpolation node_injective (2*h) hρ hb
  obtain ⟨D',hD',hw'⟩ := weight_bound node (2*h) ρ
  let C₁ := D'*Real.exp (K+4)+2*D
  let C₂ := 2*Real.exp (|W|)*(4*ρ^2)^h
  refine ⟨C₁+C₂,by positivity,fun {α} _ _ _ {δ} G F w hδ hδ₁ hw => ?_⟩
  have hF := normalizedHS_nonneg F
  have h₀ := drift_nonneg F (G.at' 0)
  have hq₂ := Real.sq_sqrt hδ.le
  have hwW : ‖w‖ ≤ |W| := hw.trans (le_abs_self W)
  suffices hh : drift F (G.at' w) ≤ C₁*(drift F (G.at' 0) + δ^h*normalizedHS F) ∨
      drift F (G.at' w) ≤ C₂*(drift F (G.at' 0) + δ^h*normalizedHS F) by
    have hc₁ : 0 ≤ C₁ := by positivity
    have hc₂ : 0 ≤ C₂ := by positivity
    have hn : 0 ≤ drift F (G.at' 0) + δ^h*normalizedHS F := by positivity
    rw [add_mul]
    rcases hh with hh | hh <;> nlinarith [mul_nonneg hc₁ hn,mul_nonneg hc₂ hn]
  by_cases hs : ρ*Real.sqrt δ ≤ 1/2
  · left
    obtain ⟨R,hR,hr₁,hr₂,hr₃,hr₄⟩ := exists_spacing hρ₁ hδ hs
    have hR₀ : (R:ℂ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
    have hR₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
    have hz : ‖w/R‖ ≤ ρ := by
      rw [norm_div,Complex.norm_natCast]
      refine (div_le_self (norm_nonneg _) hR₁).trans (hwW.trans ?_)
      simp only [ρ]
      linarith [(by positivity : (0:ℝ) ≤ h)]
    have he (n : ℕ) : driftSeminorm F (G.coefficient n) ≤ 2*normalizedHS F*δ^n := by
      refine (drift_trivial F _).trans ?_
      have : ‖flatten (G.coefficient n)‖ ≤ δ^n :=
        (G.decay n).trans (div_le_self (by positivity) (by exact_mod_cast n.factorial_pos))
      nlinarith
    have hv := hi _ (driftSeminorm F) G.coefficient G.degree R (2*normalizedHS F) δ (w/R)
      (by positivity) hδ.le (by positivity) hr₂ hz he
    rw [Complex.ofReal_natCast,mul_div_cancel₀ w hR₀] at hv
    have hc (k : ℕ) (hk : k < 2*h) :
        drift F (G.at' ((R:ℂ)*node k)) ≤ Real.exp (K+4)*drift F (G.at' 0) := by
      have hn : (R:ℂ)*node k = node (R*k) := by simp only [node]; push_cast; ring
      have hk' : (k:ℝ) ≤ ρ := by simpa [norm_node] using hb k hk
      have hj : δ*((R*k:ℕ):ℝ)^2 ≤ 1/4 := by
        refine le_trans ?_ hr₃
        push_cast
        rw [mul_comm ρ]
        gcongr
      rw [hn]
      refine (G.drift_chain hδ.le hK F _ hj).trans ?_
      gcongr
      nlinarith
    have hsum : driftSeminorm F (∑ k ∈ range (2*h), weight node (2*h) k (w/R) •
        value G.coefficient G.degree (R*node k)) ≤ D'*(Real.exp (K+4)*drift F (G.at' 0)) := by
      refine (map_sum_le_sum _ _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans
        (b:=∑ k ∈ range (2*h), ‖weight node (2*h) k (w/R)‖*(Real.exp (K+4)*drift F (G.at' 0))) ?_)
      · rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hc k (mem_range.mp hk)) (norm_nonneg _)
      · rw [← Finset.sum_mul]
        gcongr
        exact hw' _ hz
    have hrem : D*(2*normalizedHS F*(ρ*R*δ)^(2*h)) ≤ 2*D*(δ^h*normalizedHS F) := by
      have : (ρ*R*δ)^(2*h) ≤ δ^h := by
        calc _ ≤ (Real.sqrt δ)^(2*h) := by gcongr
          _ = δ^h := by rw [pow_mul,hq₂]
      calc _ ≤ D*(2*normalizedHS F*δ^h) := by gcongr
        _ = _ := by ring
    have ht : drift F (G.at' w) ≤ 2*D*(δ^h*normalizedHS F) +
        D'*(Real.exp (K+4)*drift F (G.at' 0)) := by
      have := map_add_le_add (driftSeminorm F) (value G.coefficient G.degree w -
        ∑ k ∈ range (2*h), weight node (2*h) k (w/R) •
          value G.coefficient G.degree (R*node k)) (∑ k ∈ range (2*h), weight node (2*h) k (w/R) •
          value G.coefficient G.degree (R*node k))
      rw [sub_add_cancel] at this
      exact this.trans (add_le_add (hv.trans hrem) hsum)
    refine ht.trans ?_
    have := mul_nonneg (pow_nonneg hδ.le h) hF
    simp only [C₁]
    nlinarith [mul_nonneg hD.le h₀,mul_nonneg (mul_nonneg hD'.le (Real.exp_nonneg (K+4))) this]
  · right
    have hs' : 1 ≤ 4*ρ^2*δ := by
      have : 1/2 ≤ ρ*Real.sqrt δ := (not_le.mp hs).le
      have h₂ := mul_self_le_mul_self (by norm_num) this
      nlinarith
    have hp : 1 ≤ (4*ρ^2)^h*δ^h := by rw [← mul_pow]; exact one_le_pow₀ hs'
    refine (drift_trivial F _).trans ?_
    have hn : ‖flatten (G.at' w)‖ ≤ Real.exp (|W|) := (G.at_norm hδ.le w).trans (by
      gcongr
      exact (mul_le_of_le_one_left (norm_nonneg _) hδ₁).trans hwW)
    calc _ ≤ 2*(Real.exp (|W|)*normalizedHS F)*1 := by rw [mul_one]; gcongr
      _ ≤ 2*(Real.exp (|W|)*normalizedHS F)*((4*ρ^2)^h*δ^h) := by gcongr
      _ = C₂*(δ^h*normalizedHS F) := by simp only [C₂]; ring
      _ ≤ _ := by gcongr; linarith

end Rotor
end Kpz.Yangian.Corrected
