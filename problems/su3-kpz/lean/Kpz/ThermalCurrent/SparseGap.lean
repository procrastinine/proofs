import Kpz.ThermalCurrent.SparseEigenvalue

/-!
# Uniform contraction on sparse spin multiplets

The one-site contraction and a bound for the commutators of the
register coefficients imply a contraction on an arbitrary set of
sites. For a two-eigenvalue family the auxiliary width need only
be a sufficiently large multiple of the square of the set size.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalTransport Kpz.Rows.Finite
namespace Sparse

open Turn
open scoped MatrixOrder ComplexOrder

variable {X : Fin N → Obs d n} {E : Finset (Fin n)} {M ε : ℝ}
  {H : Fin N → Matrix α α ℂ} {c : ℂ} {R : Gate α d}


theorem LocalForm.gap [Nonempty α] [NeZero d]
    (h : LocalForm V H c R.R) (hr : Turn.Valid R.R) (hv : 0 < V.cT)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (hε : 0 ≤ ε)
    {m : ℕ} {z : ℂ} {θ : ℝ}
    (hz : ∀ b, ptrA (R.Rᴴ * siteHom α _ (V.T b) * R.R) = z • V.T b)
    (hs : comparisonCost V * (1 + (m:ℝ))^2 * ε + ‖z‖ ≤ θ) :
    Gap R V m θ := by
  intro n E he X ha ho M hm hx b
  have hg (i : Fin n) : Turn.Valid (R.Rg i) := by
    refine ⟨?_,(R.Rg_unitary i).1⟩
    rw [Gate.Rg,← thA_conjTranspose,hr.1,map_neg]
  have hd := h.sweep_mode hr hg hv hc hε ha ho hm hx b (hz b)
  refine (norm_le_norm_sub_add _ (z • X b)).trans ((add_le_add hd
    ((norm_smul _ _).le.trans (mul_le_mul_of_nonneg_left (hx b) (norm_nonneg z)))).trans ?_)
  rw [← add_mul]
  have hb := comparisonCost_nonneg V
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hs) hm
  gcongr


open Filter

variable [NeZero d] {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
  {F : LaxData S ι} {B : FamilySize F} {s : ℕ}


theorem transfer_upper (h₁ : F.R1) (hs : 1 ≤ s) :
    spinFactor F s 0 ≤ S.𝔤.Cadj / (2 * N * S.V.cT) := by
  have hv := S.cV_pos
  have hn : 0 < (N:ℝ) := by exact_mod_cast S.N_pos
  have hw := (h₁ s hs).1
  rw [spinFactor,zero_pow (by decide : 2 ≠ 0),zero_add,div_le_div_iff₀ (by positivity) (by positivity)]
  have hl : F.κX^2 * (N:ℝ) * S.V.cT * (F.aux s).cT ≤ F.W s := by
    rw [width_identity F h₁ hs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ = S.𝔤.Cadj * (2 * (F.κX^2 * (N:ℝ) * S.V.cT * (F.aux s).cT)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr) S.𝔤.Cadj_pos.le

omit [NeZero d] [∀ j, Nonempty (ι j)] in
theorem transfer_lower (hb : B.Good s) :
    F.κX^2 * S.𝔤.Cadj * B.lo / (2 * B.hi) ≤ spinFactor F s 0 := by
  have hc := S.𝔤.Cadj_pos
  have hh := B.hi_pos
  have hl := B.pos
  have hw := (mul_pos hl (sq_pos_of_pos hb.size)).trans_le hb.wl
  rw [spinFactor,zero_pow (by decide : 2 ≠ 0),zero_add,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ F.κX^2 * S.𝔤.Cadj * B.lo * (2 * (B.hi * (s:ℝ)^2)) := by
      gcongr; exact hb.wu
    _ = F.κX^2 * S.𝔤.Cadj * (B.lo * (s:ℝ)^2) * (2 * B.hi) := by ring
    _ ≤ _ := by gcongr; exact hb.vl

theorem mode_bound (hx : F.κX ≠ 0) (h₁ : F.R1) (B : FamilySize F) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ s, B.Good s → |1 - spinFactor F s 0| ≤ ρ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast S.N_pos
  have hv := S.cV_pos
  have hc := S.𝔤.Cadj_pos
  have hh := B.hi_pos
  have hl := B.pos
  let r := F.κX^2 * S.𝔤.Cadj * B.lo / (2 * B.hi)
  let q := S.𝔤.Cadj / (2 * N * S.V.cT)
  have hr : 0 < r := by unfold r; positivity
  have hq : q < 2 := by
    unfold q
    rw [div_lt_iff₀ (by positivity)]
    linarith only [SpinCasimir.strict S.V ⟨0,S.N_pos⟩ hv]
  refine ⟨max 0 (max (1-r) (q-1)),le_max_left ..,max_lt zero_lt_one (max_lt
    (by linarith only [hr]) (by linarith only [hq])),fun s hb => ?_⟩
  have ha : spinFactor F s 0 ≤ q := transfer_upper h₁ hb.start
  have hb' : r ≤ spinFactor F s 0 := transfer_lower hb
  rw [abs_le]
  exact ⟨neg_le.mp ((by linarith only [ha] : -(1 - spinFactor F s 0) ≤ q-1).trans
    ((le_max_right ..).trans (le_max_right ..))),
    (sub_le_sub_left hb' 1).trans ((le_max_left ..).trans (le_max_right ..))⟩

/-- For a fixed contraction on one site, the same interval of
contraction applies to every set with quadratic size cost. -/
theorem lax_gap (hx : F.κX ≠ 0) (h₁ : F.R1) (h₈ : F.R8) :
    ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ᶠ s : ℕ in atTop, ∀ hs : 1 ≤ s, ∀ m : ℕ, C * ((1+m:ℕ):ℝ)^2 ≤ s →
        Gap (laxGate F h₁ s hs 0) S.V m θ := by
  obtain ⟨B⟩ := family_size F h₈
  obtain ⟨ρ,hρ,hρ',hmode⟩ := mode_bound hx h₁ B
  let δ := (1-ρ)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hρ')
  have hc := comparisonCost_nonneg S.V
  have hd := coeffCost_nonneg B
  let C := comparisonCost S.V * coeffCost B / δ
  refine ⟨1+C,by unfold C; positivity,ρ+δ,by positivity,by unfold δ; linarith,?_⟩
  filter_upwards [B.eventually_good] with s hb hs m hm
  refine (lax_form F h₁ hs).gap (lax_skew F h₁ hs) S.cV_pos
    (coefficient_comm hb) (div_nonneg hd (Nat.cast_nonneg _)) (lax_mode F h₁ hs 0) ?_
  rw [Complex.norm_real,Real.norm_eq_abs,add_comm ρ]
  refine add_le_add ?_ ?_
  · rw [← mul_div_assoc,div_le_iff₀ hb.size]
    have he : C * (1+(m:ℝ))^2 ≤ (s:ℝ) := by
      push_cast at hm
      exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (sq_nonneg _)) hm
    calc
      _ = δ * (C * (1+(m:ℝ))^2) := by unfold C; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left he hδ.le
  · exact hmode s hb

end Sparse
end Kpz.ThermalCurrent
