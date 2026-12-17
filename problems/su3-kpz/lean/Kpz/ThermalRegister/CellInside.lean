import Kpz.ThermalRegister.CellMultiplet
import Kpz.ThermalRegister.CellBlocks
import Kpz.ThermalRegister.ArcInside

/-!
# Thermal interior bounds through cells of arbitrary width

Expanding a cell into m sites changes the size test by at most m⁵.
The thermal product expands into intervals with aligned endpoints, so
two marked sites still suffice in the activity bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse Kpz.ThermalTransport.Difference
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

open Kpz.Yangian.Cells

namespace Kpz.ThermalTransport.Difference

variable {d m r o L x l N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α]

open Real
variable {C D K θ : ℝ} {k J s : ℕ}

lemma expanded_scale (hm : 1 ≤ m) (hd : 0 ≤ D)
    (hh : D * (m:ℝ)^5 * ((1+J+l+k:ℕ):ℝ)^4 * sqrt r ≤ s) :
    D * ((1+J+m*l+k:ℕ):ℝ)^4 * sqrt (↑(m*r:ℕ):ℝ) ≤ s := by
  have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : ((1+J+m*l+k:ℕ):ℝ) ≤ (m:ℝ) * (↑(1+J+l+k:ℕ):ℝ) := by
    exact_mod_cast (show 1+J+m*l+k ≤ m*(1+J+l+k) from by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
      gcongr <;> exact Nat.le_mul_of_pos_left _ hm)
  rw [Nat.cast_mul,sqrt_mul (by positivity)]
  refine le_trans ?_ hh
  calc
    _ ≤ D * ((m:ℝ) * (↑(1+J+l+k:ℕ):ℝ))^4 * ((m:ℝ) * sqrt r) := by
      gcongr
      exact sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ ht (by decide)⟩
    _ = _ := by ring

variable [NeZero d] [NeZero m] {η : Bond (d^m)}

omit [NeZero m] in
lemma cellNorm [Nonempty α] (R : Gate α d) (P : Obs (d^m) r) (k : ℕ)
    (η : Bond (d^m)) (q : One d) (x : ℕ) :
    blockNorm P (((cellGate R m).TcU^[k]) (padL (d^m) 0 r x 2 (η.jcur2 (cellSpin q m)))) =
    blockNorm ((cellMap d m r).symm P) ((R.TcU^[k]) (cellCurrent η r x q)) := by
  have he := iterate_cellGate R (m:=m) (L:=r) (cellCurrent η r x q) k
  rw [cellCurrent_apply,AlgEquiv.apply_symm_apply] at he
  rw [blockNorm,blockNorm,moment_eq,moment_eq,he,← cellMap_ntr (m:=m) (L:=r),
    map_mul,map_mul,cellMap_star,AlgEquiv.apply_symm_apply,cellCurrent_apply]

theorem cell_inside_of_control (hc : ∀ i, η.Conserves (cellSpin (V.T i) m)) (v : Fin N → ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (ht : θ < 1) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (R : Gate α d) (s : ℕ), 1 ≤ s →
        (∀ {r x : ℕ}, x+2 ≤ r → ∀ J : ℕ, K*((1+J:ℕ):ℝ)^2 ≤ s →
          Control R (fun i => cellCurrent η r x (V.T i)) (sites (m*r) (m*x) (m*2))
            J θ (C*(1+(J:ℝ))/s)) →
        ∀ β : ℝ, InsideBound η β (cellSpin (V.act v) m) (cellGate R m) s D ρ 4 := by
  let M := ‖fun i => η.jcur2 (cellSpin (V.T i) m)‖
  let A := (∑ a, ‖(v a:ℂ)‖) * normConstant M
  let D := max (max 1 A) (max K (32*C/(1-θ)))
  have hm := NeZero.pos m
  have h₀ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  have h₁ : K ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 32*C/(1-θ) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have h₃ : A ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hr : 0 < rate θ := by unfold rate; linarith
  refine ⟨D*m^5,rate θ,by positivity,hr.le,rate_lt ht,?_⟩
  intro α _ _ _ R s hs hctrl β k J l r x _ _ hsize js hj hl hx
  obtain ⟨B,hp,ha⟩ := independent_cell hc β js hj hl
  obtain ⟨hp',hn⟩ := segment_state (chain η β js) ((chain_length _ _ _).trans hj)
  have hr' : 1 ≤ r := by omega
  have hn' := Nat.mul_pos hm hr'
  obtain ⟨hj',hw⟩ := interior_scale (p:=2) hK ht h₁ h₂ hn' hs
    (expanded_scale hm hD.le hsize)
  have hQ : ‖fun i => cellCurrent η r x (V.T i)‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
    exact (cellCurrent_norm η hx (V.T a)).trans
      (norm_le_pi_norm (fun b => η.jcur2 (cellSpin (V.T b) m)) a)
  have he := rate_linear_of_represented (cellMap_inv_positive hp')
    ((cellMap_inv_trace _).trans hn) hp (hctrl hx J hj') hθ ht (by positivity) hQ
    (ha.represented hx) hn' hw (fun a => (v a:ℂ))
  have he' : cellCurrent η r x (V.act v) = ∑ a, (v a:ℂ) • cellCurrent η r x (V.T a) := by
    simp only [Rep.act,map_sum,map_smul]
  rw [← he',← cellNorm] at he
  refine he.trans ?_
  rw [Nat.cast_mul]
  calc
    _ ≤ D * ((m:ℝ) * (rate θ ^ k + (r:ℝ)^2 / 2^J)) := by
      apply mul_le_mul h₃ _ (by positivity) hD.le
      rw [mul_add,← mul_div_assoc]
      exact add_le_add (le_mul_of_one_le_left (by positivity) h₀)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_self_pow₀ (by exact_mod_cast hr') (by decide)) (by positivity)) (by positivity))
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_self_pow₀ h₀ (by decide)

end Kpz.ThermalTransport.Difference

namespace Kpz.ThermalCurrent.Quadratic

open ShortRoot

variable {d m N : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)} {h Λ : ℝ}
    {η : Bond (d^m)}

theorem ladder_cell_inside (T : Ladder V h)
    (hv : 0 < V.cT) (hV : SingleSpin V) (hk : SpinSkew V) (b : Fin N)
    (hc : ∀ i, η.Conserves (cellSpin (V.T i) m)) (v : Fin N → ℝ) (hΛ : 0 < Λ) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ s : ℕ, 1 ≤ s → Rapid V s h (Λ*s) → ∀ β : ℝ,
        InsideBound η β (cellSpin (V.act v) m) (cellGate ((T.register s).gate (Λ*s)) m)
          s D ρ 4 := by
  have hh := (T.register 1).pos
  have hθ : 0 ≤ 1-allowance G Λ/2 := by
    unfold allowance
    linarith [min_le_left (1/2:ℝ) (G.Cadj/(192*N*Λ^2))]
  have ht : 1-allowance G Λ/2 < 1 := by linarith [allowance_pos b G hΛ]
  obtain ⟨D,ρ,hD,hρ,hρ',hh'⟩ := cell_inside_of_control hc v
    (gapCost_nonneg hv hh b hΛ (m*2)) (spreadCost_nonneg hv hh (m*2)) hθ ht
  refine ⟨D,ρ,hD,hρ,hρ',?_⟩
  intro s hs hr
  refine hh' _ _ s hs ?_
  intro r x hx J hsize
  exact (T.register s).adjoint_control hv hV hk b hs hΛ hr
    (ThermalRegister.Response.register_variance T s) (T.register_cubic s)
    (cellCurrent_adjoint hc hx) (fun _ => cellCurrent_support hx _)
    (sites_size _ _ _) hsize

end Kpz.ThermalCurrent.Quadratic
