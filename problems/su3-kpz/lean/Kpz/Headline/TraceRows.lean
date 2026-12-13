import Kpz.Headline.TraceProducts
import Kpz.Profile.WaveLimits
import Kpz.Profile.WaveWindow

/-!
# The high-width limit of a fixed product of physical rows

For fixed labels one common lower bound on the widths and rapidity
separations works at all sufficiently large scales. Thus the product
cost tends to the classical plane cost before averaging over any list.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
    {m d : ℕ} {a : Fin m → Fin (d-1)} {r : Fin m → RowLabel} {L M : List (Fin m)}

lemma fixed_geometry (hr : Function.Injective fun i => (r i).v)
    (hw : ∀ i, (r i).r ≤ 1) : ∃ R : ℝ, ∀ᶠ N : ℝ in atTop, Geometry r R N := by
  have h₁ : ∀ᶠ R : ℝ in atTop, ∀ i, 1 ≤ R*(r i).r := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (1/(r i).r)] with R hR
    exact (div_le_iff₀ (r i).positive).mp hR
  have h₂ : ∀ᶠ R : ℝ in atTop, ∀ i j, i ≠ j → 1 ≤ R*|(r j).v-(r i).v| := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop (1/|(r j).v-(r i).v|)] with R hR h
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (hr.ne h.symm)))).mp hR
  obtain ⟨R,hR,hR₁,hR₂⟩ := ((eventually_ge_atTop (1:ℝ)).and (h₁.and h₂)).exists
  refine ⟨R,?_⟩
  filter_upwards [eventually_ge_atTop R] with N hN
  exact ⟨hR,hN,hw,hR₁,hR₂⟩

variable [NeZero d] {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {R N : ℝ}

/-- The common spectral multiplier of a rectangular row. -/
def rows (J : JointRows hS q Q κ) (N : ℝ) (p : ℝ × Ω)
    (a : Fin (d-1)) (z : ℝ × ℝ) :=
  J.F p (a,⌊N*z.1⌋₊-1) (N*z.2)

lemma rows_unit (J : JointRows hS q Q κ) (N : ℝ) (p : ℝ × Ω)
    (a : Fin (d-1)) (z : ℝ × ℝ) : ‖rows J N p a z‖ = 1 :=
  J.unit _ _ _

lemma rows_measurable (J : JointRows hS q Q κ) (N : ℝ) (a : Fin (d-1)) :
    Measurable (fun z : (ℝ × Ω) × (ℝ × ℝ) => rows J N z.1 a z.2) := by
  have hm : Measurable fun z : (ℝ × Ω) × (ℝ × ℝ) =>
      (z.1,((a,⌊N*z.2.1⌋₊-1),N*z.2.2)) := by fun_prop
  exact J.measurable.comp hm

lemma rows_diagonal (J : JointRows hS q Q κ) (a : Fin m → Fin (d-1))
    (hg : Geometry r R N) (i : Fin m) :
    Diagonal J.spectrum
      (physicalRow S hS (fun i => (height_lt (a i)).le) (fun i => height_pos (a i)) r N i)
      (fun p => rows J N p (a i) ((r i).r,(r i).v)) := by
  have hw : 1 ≤ width N (r i) := by
    exact Nat.le_floor (by simpa using hg.unrounded i)
  let I : RowIndex d := (a i,width N (r i)-1)
  let T (s : ℕ) := ((exteriorRectangle (height_lt (a i)).le s).realGate S hS
    (height_lt (a i)).le (height_pos (a i)) (N*(r i).v)).Trow
  have hi : T (width N (r i)) = rectangularRows S hS I (N*(r i).v) := by
    change T _ = T (width N (r i)-1+1)
    rw [Nat.sub_add_cancel hw]
  change Diagonal J.spectrum (T _) _
  rw [hi]
  exact J.diagonal I (N*(r i).v)

theorem rows_error (J : JointRows hS q Q κ) (a : Fin m → Fin (d-1))
    (hn : (L++M).Nodup) (hg : Geometry r R N) :
    Integrable (scaled (rows J N) a r L M N) (brillouin ⊗ₘ κ) ∧
      |(∫ p, scaled (rows J N) a r L M N p ∂brillouin ⊗ₘ κ) - 2*planeCost (height ∘ a) Q L M r| ≤
        2*costConstant Q*(1+(m:ℝ))^14*R^15*N^(-1/6:ℝ) :=
  scaled_error (fun i => (height_lt (a i)).le) J.hermitian J.traceless hn (rows_unit J N)
    (rows_diagonal J a hg) hg

theorem rows_limit (J : JointRows hS q Q κ) (a : Fin m → Fin (d-1))
    (hn : (L++M).Nodup) (hr : Function.Injective fun i => (r i).v)
    (hw : ∀ i, (r i).r ≤ 1) :
    Tendsto (fun N => ∫ p, scaled (rows J N) a r L M N p ∂brillouin ⊗ₘ κ) atTop
      (𝓝 (2*planeCost (height ∘ a) Q L M r)) := by
  obtain ⟨R,hg⟩ := fixed_geometry hr hw
  apply tendsto_of_power_rate (C := 2*costConstant Q*(1+(m:ℝ))^14*R^15)
    (by norm_num : (0:ℝ)<1/6)
  filter_upwards [hg] with N hN
  rw [← neg_div]
  exact (rows_error J a hn hN).2

end Kpz.Headline.Static
