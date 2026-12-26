import Kpz.ThermalPressure.KernelFusion
import Kpz.ThermalPressure.KernelSlit

/-!
# The rate of the fusion limit

The pair of rows at aperture `t` converges weakly to the combination of
neighbouring rows as `t` tends to one. On a vector whose overlap with the
pair continues analytically beyond the edge, with a bound `exp K`, the
convergence has a rate linear in `1 - t` and in `(1 + K)²`. The constants
depend only on the physical site and on the cell, not on the row.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

lemma limit_lower {k : ℕ} [NeZero k] {η : Bond k} {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] {A : Term α k} {K D : ℝ} (hk : ‖η.h‖ ≤ K) (hb : ‖A‖ ≤ D) (h : Aᴴ = A) :
    (ThermalDefect.cost K 1 D)⁻¹ ≤ (limit η 1 A).re :=
  ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (single_limit η 1 A))
    (Eventually.of_forall fun n => single_lower hk 1 hb h n)

section Path
open Complex

/-- The stretched rapidity above the axis, at aperture `T` around `x`. -/
def apex (x : ℝ) (T : ℂ) : ℂ := shrink ((x:ℂ) + I * (T/2))

/-- The stretched rapidity below the axis, at aperture `T` around `x`. -/
def nadir (x : ℝ) (T : ℂ) : ℂ := shrink ((x:ℂ) - I * (T/2))

lemma apex_real (x t : ℝ) : apex x t = shrink (Profile.Cut.Jet.Strip.edge x (t/2)) := by
  rw [apex,Profile.Cut.Jet.Strip.edge]; push_cast; ring_nf

lemma nadir_real (x t : ℝ) :
    nadir x t = shrink (conj (Profile.Cut.Jet.Strip.edge x (t/2))) := by
  rw [nadir,Profile.Cut.Jet.Strip.edge,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.conj_I]
  push_cast; ring_nf

lemma apex_one (x : ℝ) : apex x 1 = shrink (x + Fusion.tip) := by
  rw [apex,Fusion.tip]; ring_nf

lemma nadir_one (x : ℝ) : nadir x 1 = shrink (x - Fusion.tip) := by
  rw [nadir,Fusion.tip]; ring_nf

lemma apex_strip (x : ℝ) {T : ℂ} (hT : T ∈ ball (1:ℂ) (1/2)) : apex x T ∈ strip := by
  apply shrink_strip
  rw [mem_ball,Complex.dist_eq] at hT
  have h := (Complex.abs_re_le_norm (T-1)).trans_lt hT
  rw [Complex.sub_re,Complex.one_re] at h
  have : ((x:ℂ) + I * (T/2)).im = T.re/2 := by simp
  rw [this,abs_div,abs_two]
  have := abs_lt.mp h
  rw [div_lt_iff₀ two_pos,abs_lt]; constructor <;> linarith

lemma nadir_strip (x : ℝ) {T : ℂ} (hT : T ∈ ball (1:ℂ) (1/2)) : nadir x T ∈ strip := by
  apply shrink_strip
  rw [mem_ball,Complex.dist_eq] at hT
  have h := (Complex.abs_re_le_norm (T-1)).trans_lt hT
  rw [Complex.sub_re,Complex.one_re] at h
  have : ((x:ℂ) - I * (T/2)).im = -(T.re/2) := by simp
  rw [this,abs_neg,abs_div,abs_two]
  have := abs_lt.mp h
  rw [div_lt_iff₀ two_pos,abs_lt]; constructor <;> linarith

lemma path_differentiable {f : ℝ → ℝ → ℂ} (K : StripKernel f) (x : ℝ) :
    DifferentiableOn ℂ (fun T => K.K (apex x T) (nadir x T)) (ball 1 (1/2)) := by
  intro T hT
  have hp : AnalyticAt ℂ (fun T : ℂ => (apex x T,nadir x T)) T := by
    have hd : Differentiable ℂ (fun T : ℂ => (apex x T,nadir x T)) := by
      unfold apex nadir shrink; fun_prop
    exact hd.analyticAt T
  have hk : AnalyticAt ℂ (Function.uncurry K.K) (apex x T,nadir x T) :=
    kernel_analytic K (apex_strip x hT) (nadir_strip x hT)
  have h := AnalyticAt.comp (g:=Function.uncurry K.K) (f:=fun T : ℂ => (apex x T,nadir x T)) hk hp
  exact h.differentiableAt.differentiableWithinAt

lemma edge_strip (x : ℝ) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    Profile.Cut.Jet.Strip.edge x (t/2) ∈ strip := by
  change |(Profile.Cut.Jet.Strip.edge x (t/2)).im| < 1/2
  simp only [Profile.Cut.Jet.Strip.edge,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_zero,zero_add,mul_one]
  rw [abs_of_pos (by linarith)]
  linarith

end Path

lemma base_gap {d : ℕ} (i : Kpz.Profile.RowIndex d) : 1/(1+(d:ℝ)) ≤ 1 - Fusion.base i := by
  unfold Fusion.base Profile.Scatter.Cell.branch
  have ha : (Profile.Scatter.Cell.height i.1 : ℝ) < d := by
    exact_mod_cast Profile.Scatter.Cell.height_lt i.1
  have hs := Fusion.width_one i
  set a := (Profile.Scatter.Cell.height i.1 : ℝ)
  set s := Fusion.width i
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have h₁ : 0 < s + a := by linarith
  have h₂ : 0 < s + d - a := by linarith
  rw [one_sub_div (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : (0:ℝ) ≤ d),sq_nonneg (s+d-a-(s+a)),
    mul_pos h₁ h₂,mul_nonneg ha0 (sub_nonneg.mpr ha.le)]

section Constants
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site} {T : Fusion.AtomTable}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

omit [NeZero d] in
lemma gateCost_large (site : RowIndex d) : 1 ≤ gateCost site := one_le_pow₀ (by norm_num)

lemma extended_one {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {k : ℕ} [NeZero k]
    {M : ℝ} (hM : 1 ≤ M) : Extended (fun _ : ℂ => (1 : Term ι k)) M where
  large := hM
  smooth := differentiableOn_const _
  unit _ _ := isUnit_one
  bound _ _ := Strand.one_size.trans hM
  inverse _ _ := by rw [Ring.inverse_one]; exact Strand.one_size.trans hM

/-- Every row of the table has the same bounds, the trivial rows included. -/
lemma row_extended_all (hF : Canonical hS D F) (a s : ℕ) :
    Extended (F.row a s).U (gateCost site) := by
  by_cases h : a = 0 ∨ d ≤ a ∨ s = 0
  · rw [F.trivial a s h]; exact extended_one (gateCost_large site)
  obtain ⟨i,rfl,rfl⟩ : ∃ i : RowIndex d, a = i.1.val+1 ∧ s = i.2+1 :=
    ⟨(⟨a-1,by omega⟩,s-1),by simp; omega,by simp; omega⟩
  have he := row_extended (hS:=hS) (D:=D) (ι:=fun j => (F.row (j.1.val+1) (j.2+1)).Aux) (i:=i)
    (F.rep (i.1.val+1) (i.2+1) (Kernel.height_lt i).le)
  rw [hF _ _ (Kernel.height_lt i).le]
  exact he

variable (hS D m c) in
/-- The bound on the entering terms of all rows over one rectangular spin. -/
def entranceSize : ℝ :=
  chargeCost (square D hS (rank_bound site)) m c * (m.factorial * 16^m * (16*gateCost site^2))

variable (hS D hc) in
/-- The bound on the partition ratios of all rows near the real axis. -/
def ratioMax : ℝ :=
  ThermalDefect.cost ‖((square D hS (rank_bound site)).cellEnergy hc).h‖ 1 (entranceSize hS D m c)

lemma ratioMax_large : 1 ≤ ratioMax hS D hc := by
  unfold ratioMax ThermalDefect.cost
  have := Real.add_one_le_exp (2 * (|(1:ℝ)| * entranceSize hS D m c) +
    2 * max (4 * |(1:ℝ)| * ‖((square D hS (rank_bound site)).cellEnergy hc).h‖)
      (2 * (|(1:ℝ)| * entranceSize hS D m c)) *
    Real.exp (max (4 * |(1:ℝ)| * ‖((square D hS (rank_bound site)).cellEnergy hc).h‖)
      (2 * (|(1:ℝ)| * entranceSize hS D m c))))
  have h₀ : 0 ≤ entranceSize hS D m c := by
    unfold entranceSize
    exact mul_nonneg (chargeCost_nonneg c) (by positivity)
  have h₁ : 0 ≤ 2 * (|(1:ℝ)| * entranceSize hS D m c) +
    2 * max (4 * |(1:ℝ)| * ‖((square D hS (rank_bound site)).cellEnergy hc).h‖)
      (2 * (|(1:ℝ)| * entranceSize hS D m c)) *
    Real.exp (max (4 * |(1:ℝ)| * ‖((square D hS (rank_bound site)).cellEnergy hc).h‖)
      (2 * (|(1:ℝ)| * entranceSize hS D m c))) := by positivity
  linarith

lemma ratio_le (hF : Canonical hS D F) (a s : ℕ) {w : ℂ} (hw : |w.im| ≤ 3/4) :
    ‖ratio (F.row a s) hc w‖ ≤ ratioMax hS D hc :=
  limit_bound le_rfl ((row_extended_all hF a s).entrance_bound _ (Nat.le_of_succ_le hc) hw) 1

lemma ratio_ge (hF : Canonical hS D F) (a s : ℕ) (u : ℝ) :
    (ratioMax hS D hc)⁻¹ ≤ (ratio (F.row a s) hc u).re :=
  limit_lower le_rfl ((row_extended_all hF a s).entrance_bound _ (Nat.le_of_succ_le hc)
    (by simp; norm_num)) (input_herm _ m hc u)

lemma ratio_real (a s : ℕ) (u : ℝ) : (ratio (F.row a s) hc u).im = 0 :=
  (limit_pos _ 1 (input_herm _ m hc u)).2

/-- The combined weight at the fusion point is bounded below uniformly in the row. -/
lemma mass_large (hF : Canonical hS D F) (i : RowIndex d) (u : ℝ) :
    1/(1+(d:ℝ)) * (ratioMax hS D hc)⁻¹^2 ≤
      ‖verticalMass F hc i u + horizontalMass F hc i u‖ := by
  obtain ⟨x,hx,hxe⟩ := vertical_positive F hc i u
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re,hxe,Complex.ofReal_re,horizontalMass]
  have h₁ := ratio_ge (hc:=hc) hF (i.1.val+1) (i.2+2) u
  have h₂ := ratio_ge (hc:=hc) hF (i.1.val+1) i.2 u
  have hp : 0 ≤ (ratioMax hS D hc)⁻¹ := inv_nonneg.mpr (zero_le_one.trans ratioMax_large)
  have hb := base_gap i
  have he : ((1 - (Fusion.base i:ℂ)) * (ratio (F.row (i.1.val+1) (i.2+2)) hc u *
      ratio (F.row (i.1.val+1) i.2) hc u)).re = (1 - Fusion.base i) *
      ((ratio (F.row (i.1.val+1) (i.2+2)) hc u).re * (ratio (F.row (i.1.val+1) i.2) hc u).re) := by
    rw [Complex.mul_re,Complex.mul_re,ratio_real,ratio_real]
    simp
  rw [he]
  have h₃ : (ratioMax hS D hc)⁻¹^2 ≤ (ratio (F.row (i.1.val+1) (i.2+2)) hc u).re *
      (ratio (F.row (i.1.val+1) i.2) hc u).re := by
    rw [sq]; exact mul_le_mul h₁ h₂ hp (hp.trans h₁)
  have hd : 0 ≤ 1/(1+(d:ℝ)) := by positivity
  nlinarith [mul_le_mul hb h₃ (sq_nonneg _) (by linarith),sq_nonneg (ratioMax hS D hc)⁻¹]


variable (hS D hc) in
/-- The bound on the partition ratio of two stretched rows, and on its values near the axis. -/
def stretchedMass : ℝ :=
  max (2 * centrePrice ((square D hS (rank_bound site)).cellEnergy hc) (-1)
    (pairSize (square D hS (rank_bound site)) m c (gateCost site)
      ((square D hS (rank_bound site)).cellEnergy hc)) 2) (ratioMax hS D hc ^ 2)

/-- Vectors whose overlap with the pair at aperture `t` continues beyond the edge of the
strip, with bound `exp K`. -/
def Reach (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) (x : ℝ) (a : g.form.H)
    (K : ℝ) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 1 (1/2)) ∧
    (∀ T ∈ ball (1:ℂ) (1/2), ‖G T‖ ≤ Real.exp K) ∧
    ∀ t : ℝ, 1/2 < t → t < 1 → G t =
      ⟪a,Rows.double Y i (Profile.Cut.Jet.Strip.edge x (t/2))⟫_ℂ *
        (rowRatio hS D (registers F) hc i (Profile.Cut.Jet.Strip.edge x (t/2)) *
          rowRatio hS D (registers F) hc i (conj (Profile.Cut.Jet.Strip.edge x (t/2))))

namespace Rows
variable (X : FamilyRows hS D F hc g v)

lemma rowRatio_le (hF : Canonical hS D F) (i : RowIndex d) {z : ℂ} (hz : |z.im| ≤ 3/4) :
    ‖rowRatio hS D (registers F) hc i z‖ ≤ ratioMax hS D hc := by
  have h := ratio_le (hc:=hc) hF (i.1.val+1) (i.2+1) hz
  rwa [show F.row (i.1.val+1) (i.2+1) = rectangleRow hS D (registers F i) from
    canonical_row hF i] at h

include X in
/-- The partition ratio of the pair along the aperture, continued beyond the edge. -/
lemma mass_path (hF : Canonical hS D F) (hT : F.spectrum T)
    (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) {x : ℝ} (hx : x ≠ 0) :
    ∃ μ : ℂ → ℂ, DifferentiableOn ℂ μ (ball 1 (1/2)) ∧
      (∀ T ∈ ball (1:ℂ) (1/2), ‖μ T‖ ≤ stretchedMass hS D hc) ∧
      (∀ t : ℝ, 0 < t → t < 1 → μ t =
        rowRatio hS D (registers F) hc i (Profile.Cut.Jet.Strip.edge x (t/2)) *
          rowRatio hS D (registers F) hc i (conj (Profile.Cut.Jet.Strip.edge x (t/2)))) ∧
      μ 1 = verticalMass F hc i x + horizontalMass F hc i x := by
  have h₀ : Fits 0 (none : Option (Loc (p^m) × Loc (p^m))) := trivial
  obtain ⟨K₀,h₂⟩ := X.wide_kernel i h₀
  refine ⟨fun T => K₀.K (apex x T) (nadir x T),path_differentiable K₀ x,?_,?_,?_⟩
  · intro T hT
    refine le_of_tendsto (h₂ _ (apex_strip x hT) _ (nadir_strip x hT)).norm
      (Eventually.of_forall fun n => ?_)
    exact (wide_mass (R:=rectangleRow hS D (registers F i)) (T:=fun u => (X.cut i u).T)
      (row_extended (hS:=hS) (D:=D) (ι:=fun j => (F.row (j.1.val+1) (j.2+1)).Aux) (i:=i)
        (registers F i)) (X.moves i) (apex_strip x hT) (nadir_strip x hT) n).trans
      (le_max_left _ _)
  · intro t h0 h1
    change K₀.K (apex x t) (nadir x t) = _
    rw [apex_real,nadir_real,wide_inner Y i h₀ K₀ h₂ (edge_strip x h0 h1)]
    simp only [element',one_mul]
  · change K₀.K (apex x 1) (nadir x 1) = _
    rw [apex_one,nadir_one,X.wide_edge hF hT i hx h₀ K₀ h₂]
    simp only [element',one_mul]


lemma tendsto_left {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 1 (1/2))) :
    Tendsto (fun s : ℝ => f s) (𝓝[<] 1) (𝓝 (f 1)) := by
  have hc : ContinuousAt f 1 :=
    (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).continuousAt
  have h : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1))
    simpa using this
  exact hc.tendsto.comp h

/-- The weak limit of the pair at the fusion point has a rate on every vector in reach. -/
theorem pair_rate (hF : Canonical hS D F) (hT : F.spectrum T)
    (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d)
      {x : ℝ}, x ≠ 0 → ∀ {a : g.form.H} {K : ℝ}, 0 ≤ K → Reach Y i x a K →
      ∀ t : ℝ, t < 1 → 1 - t ≤ δ / (1+K)^2 →
        ‖⟪a,Rows.double Y i (Profile.Cut.Jet.Strip.edge x (t/2))⟫_ℂ - ⟪a,X.fused i x⟫_ℂ‖ ≤
          C * (‖a‖+1) * (1+K)^2 * (1-t) := by
  set R := ratioMax hS D hc
  have hR1 : 1 ≤ R := ratioMax_large
  set Sm := R^2 with hSmdef
  set M₀ := stretchedMass hS D hc
  set κ₀ := 1 + Real.log (M₀/Sm)
  set ml := 1/(1+(d:ℝ)) * R⁻¹^2
  have hS1 : 1 ≤ Sm := one_le_pow₀ hR1
  have hSM : Sm ≤ M₀ := le_max_right _ _
  have hκ₀ : 1 ≤ κ₀ :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div (by linarith)).mpr hSM))
  have hml : 0 < ml := by have : 0 < R := by linarith
                          positivity
  set δ := min (1/(72*κ₀^2)) (ml/(432*Sm*κ₀^2))
  set C := 2/ml * (216*Sm) * (1 + κ₀^2)
  refine ⟨C,δ,by positivity,by positivity,?_⟩
  intro Y i x hx a K hK hRe t ht1 htδ
  obtain ⟨G,hGd,hGb,hGe⟩ := hRe
  obtain ⟨μ,hμd,hμb,hμe,hμ1⟩ := X.mass_path hF hT Y i hx
  have hδ : δ ≤ 1/(72*κ₀^2) := min_le_left _ _
  have hδ' : δ ≤ ml/(432*Sm*κ₀^2) := min_le_right _ _
  have hκ1 : 1 ≤ κ₀^2 := one_le_pow₀ hκ₀
  have hK1 : 1 ≤ (1+K)^2 := one_le_pow₀ (by linarith)
  have ht0 : 1 - t ≤ δ := htδ.trans (div_le_self (by positivity) hK1)
  have h72 : 1/(72*κ₀^2) ≤ 1/72 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hthalf : 1/2 < t := by linarith
  have hpos : 0 < 1 - t := by linarith
  have hnt : ‖(t:ℂ) - 1‖ = 1 - t := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (by linarith)]; ring
  -- the ratios near the axis
  have hρ {z : ℂ} (hz : |z.im| ≤ 3/4) := rowRatio_le (hc:=hc) hF i hz
  have hedge (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
      |(Profile.Cut.Jet.Strip.edge x (s/2)).im| ≤ 3/4 ∧
        |(conj (Profile.Cut.Jet.Strip.edge x (s/2))).im| ≤ 3/4 := by
    have h : |(Profile.Cut.Jet.Strip.edge x (s/2)).im| < 1/2 := edge_strip x h0 h1
    rw [Complex.conj_im,abs_neg]
    exact ⟨by linarith,by linarith⟩
  have hμs (s : ℝ) (h0 : 0 < s) (h1 : s < 1) : ‖μ s‖ ≤ Sm := by
    rw [hμe s h0 h1,norm_mul,hSmdef,sq]
    obtain ⟨e₁,e₂⟩ := hedge s h0 h1
    exact mul_le_mul (hρ e₁) (hρ e₂) (norm_nonneg _) (by linarith)
  have hev : ∀ᶠ s : ℝ in 𝓝[<] 1, 1/2 < s ∧ s < 1 :=
    Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)
  have hμ1b : ‖μ 1‖ ≤ Sm :=
    le_of_tendsto (tendsto_left hμd).norm (hev.mono fun s hs => hμs s (by linarith) hs.2)
  -- the rate of the mass
  have hμr := slit_rate (G:=μ) (r:=1/2) (M:=M₀) (B:=Sm) (by norm_num) (by linarith) hSM hμd hμb
    (fun s hs hs' => by
      rcases hs'.lt_or_eq with h | h
      · exact hμs s (by linarith) h
      · rw [h]; exact_mod_cast hμ1b) (T:=t) (by
      rw [hnt]
      have e : 1/2/(18*κ₀^2) = 2 * (1/(72*κ₀^2)) := by field_simp; ring
      have p : 0 < 1/(72*κ₀^2) := by positivity
      rw [e]
      linarith [ht0.trans hδ])
  rw [hnt] at hμr
  have hμr' : ‖μ t - μ 1‖ ≤ 216 * Sm * κ₀^2 * (1-t) := by
    refine hμr.trans_eq ?_; ring
  have hm1 : ml ≤ ‖μ 1‖ := by rw [hμ1]; exact mass_large hF i x
  have hmt : ml/2 ≤ ‖μ t‖ := by
    have h₁ : 216 * Sm * κ₀^2 * (1-t) ≤ ml/2 := by
      have := mul_le_mul_of_nonneg_left (ht0.trans hδ') (by positivity : 0 ≤ 216 * Sm * κ₀^2)
      calc 216 * Sm * κ₀^2 * (1-t) ≤ 216 * Sm * κ₀^2 * (ml/(432*Sm*κ₀^2)) :=
            mul_le_mul_of_nonneg_left (ht0.trans hδ') (by positivity)
        _ = ml/2 := by field_simp; ring
    have h₂ := norm_sub_norm_le (μ 1) (μ t)
    rw [norm_sub_rev] at hμr'
    linarith
  -- the value of the continuation at the edge
  set f := X.fused i x
  set dd := fun s : ℝ => Rows.double Y i (Profile.Cut.Jet.Strip.edge x (s/2))
  have hG1 : G 1 = ⟪a,f⟫_ℂ * μ 1 := by
    have hprod := (X.edge_weak hF hT Y i hx a).mul (tendsto_left hμd)
    refine tendsto_nhds_unique (tendsto_left hGd) (hprod.congr' ?_)
    filter_upwards [hev] with s hs
    rw [hGe s hs.1 hs.2,hμe s (by linarith) hs.2]
  -- the rate of the overlap
  set BG := (‖a‖+1) * Sm
  set MG := max (Real.exp K) BG
  have hBG : 1 ≤ BG := one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg a]) hS1
  have hlog : Real.log (MG/BG) ≤ K := by
    have h₁ : MG/BG ≤ Real.exp K := by
      rw [div_le_iff₀ (by linarith)]
      refine max_le ?_ ?_
      · exact le_mul_of_one_le_right (Real.exp_pos K).le hBG
      · exact le_mul_of_one_le_left (by linarith) (Real.one_le_exp hK)
    calc Real.log (MG/BG) ≤ Real.log (Real.exp K) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le (by linarith) (le_max_right _ _))
            (by linarith)) h₁
      _ = K := Real.log_exp K
  have hl0 : 0 ≤ Real.log (MG/BG) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (le_max_right _ _))
  have hfa : ‖⟪a,f⟫_ℂ‖ ≤ ‖a‖ := by
    have h₁ := X.fused_norm i x
    rw [he] at h₁
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h₁)
  have hGs (s : ℝ) (hs : 1 - 1/2 < s) (hs' : s ≤ 1) : ‖G s‖ ≤ BG := by
    rcases hs'.lt_or_eq with h | h
    · have hG' : G s = ⟪a,dd s⟫_ℂ * μ s := by
        rw [hGe s (by linarith) h,hμe s (by linarith) h]
      have hd : ‖⟪a,dd s⟫_ℂ‖ ≤ ‖a‖ := by
        have h₁ := Rows.double_norm Y i (Profile.Cut.Jet.Strip.edge x (s/2))
        rw [he] at h₁
        exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h₁)
      rw [hG',norm_mul]
      exact (mul_le_mul hd (hμs s (by linarith) h) (norm_nonneg _) (norm_nonneg a)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    · rw [h]
      push_cast
      rw [hG1,norm_mul]
      exact (mul_le_mul hfa hμ1b (norm_nonneg _) (norm_nonneg a)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hGr := slit_rate (G:=G) (r:=1/2) (M:=MG) (B:=BG) (by norm_num) (by linarith)
    (le_max_right _ _) hGd (fun T hT => (hGb T hT).trans (le_max_left _ _)) hGs (T:=t) (by
      rw [hnt]
      have hk : (1 + Real.log (MG/BG))^2 ≤ (1+K)^2 := by gcongr
      calc 1 - t ≤ δ/(1+K)^2 := htδ
        _ ≤ (1/72)/(1+K)^2 := by gcongr; exact hδ.trans h72
        _ ≤ (1/72)/(1 + Real.log (MG/BG))^2 := by gcongr
        _ < 1/2/(18*(1 + Real.log (MG/BG))^2) := by
          have e : 1/2/(18*(1 + Real.log (MG/BG))^2) = 2 * ((1/72)/(1 + Real.log (MG/BG))^2) := by
            field_simp; ring
          have p : 0 < (1/72)/(1 + Real.log (MG/BG))^2 := by positivity
          rw [e]; linarith)
  rw [hnt] at hGr
  have hGr' : ‖G t - G 1‖ ≤ 216 * BG * (1+K)^2 * (1-t) := by
    refine hGr.trans ?_
    have hk : (1 + Real.log (MG/BG))^2 ≤ (1+K)^2 := by gcongr
    have : 108 * BG * (1 + Real.log (MG/BG))^2 * (1-t) / (1/2) =
        216 * BG * (1 + Real.log (MG/BG))^2 * (1-t) := by ring
    rw [this]
    gcongr
  -- the combination
  have hmt0 : μ t ≠ 0 := by
    intro h; rw [h,norm_zero] at hmt; linarith
  have hid : ⟪a,dd t⟫_ℂ - ⟪a,f⟫_ℂ = ((G t - G 1) + ⟪a,f⟫_ℂ * (μ 1 - μ t)) / μ t := by
    rw [hGe t hthalf ht1,← hμe t (by linarith) ht1,hG1]
    field_simp
    ring
  change ‖⟪a,dd t⟫_ℂ - ⟪a,f⟫_ℂ‖ ≤ _
  rw [hid,norm_div]
  have hnum : ‖(G t - G 1) + ⟪a,f⟫_ℂ * (μ 1 - μ t)‖ ≤
      216 * BG * (1+K)^2 * (1-t) + ‖a‖ * (216 * Sm * κ₀^2 * (1-t)) := by
    refine (norm_add_le _ _).trans (add_le_add hGr' ?_)
    rw [norm_mul,norm_sub_rev]
    exact mul_le_mul hfa hμr' (norm_nonneg _) (norm_nonneg _)
  rw [div_le_iff₀ (by linarith)]
  have hb : 216 * BG * (1+K)^2 * (1-t) + ‖a‖ * (216 * Sm * κ₀^2 * (1-t)) ≤
      216 * Sm * (1 + κ₀^2) * ((‖a‖+1) * (1+K)^2 * (1-t)) := by
    have h₂ : ‖a‖ ≤ (‖a‖+1)*(1+K)^2 :=
      le_trans (by linarith [norm_nonneg a]) (le_mul_of_one_le_right (by positivity) hK1)
    have h₃ : ‖a‖ * κ₀^2 ≤ (‖a‖+1)*(1+K)^2 * κ₀^2 :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    calc 216 * BG * (1+K)^2 * (1-t) + ‖a‖ * (216 * Sm * κ₀^2 * (1-t))
        = 216 * Sm * (1-t) * ((‖a‖+1)*(1+K)^2 + ‖a‖ * κ₀^2) := by simp only [BG]; ring
      _ ≤ 216 * Sm * (1-t) * ((‖a‖+1)*(1+K)^2 + (‖a‖+1)*(1+K)^2 * κ₀^2) := by gcongr
      _ = _ := by ring
  calc ‖(G t - G 1) + ⟪a,f⟫_ℂ * (μ 1 - μ t)‖ ≤ _ := hnum
    _ ≤ _ := hb
    _ = C * (‖a‖+1) * (1+K)^2 * (1-t) * (ml/2) := by
      simp only [C]; field_simp
    _ ≤ C * (‖a‖+1) * (1+K)^2 * (1-t) * ‖μ t‖ := by
      gcongr


end Rows

namespace Reach
variable {Y : DoubleRows hS D (registers F) hc g v} {i : RowIndex d} {x : ℝ} {a b : g.form.H}
  {K L : ℝ}

lemma mono (h : Reach Y i x a K) (hK : K ≤ L) : Reach Y i x a L := by
  obtain ⟨G,hd,hb,he⟩ := h
  exact ⟨G,hd,fun T hT => (hb T hT).trans (Real.exp_le_exp.mpr hK),he⟩

/-- Finite combinations of vectors in reach are in reach. -/
lemma sum {ι : Type*} (s : Finset ι) (f : ι → g.form.H) (c : ι → ℂ)
    (h : ∀ k ∈ s, Reach Y i x (f k) K) :
    Reach Y i x (∑ k ∈ s, c k • f k) (K + Real.log (1 + ∑ k ∈ s, ‖c k‖)) := by
  classical
  choose! G hd hb he using h
  refine ⟨fun T => ∑ k ∈ s, conj (c k) * G k T,?_,?_,?_⟩
  · exact DifferentiableOn.fun_sum fun k hk => (hd k hk).const_mul _
  · intro T hT
    have hn : 0 ≤ ∑ k ∈ s, ‖c k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.exp_add,Real.exp_log (by linarith)]
    calc ‖∑ k ∈ s, conj (c k) * G k T‖ ≤ ∑ k ∈ s, ‖c k‖ * Real.exp K := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_mul,Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (hb k hk T hT) (norm_nonneg _)
      _ = Real.exp K * ∑ k ∈ s, ‖c k‖ := by rw [← Finset.sum_mul,mul_comm]
      _ ≤ Real.exp K * (1 + ∑ k ∈ s, ‖c k‖) := by
          gcongr; linarith
  · intro t h₀ h₁
    rw [sum_inner,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [he k hk t h₀ h₁,inner_smul_left]
    ring

end Reach

namespace Rows
variable (X : FamilyRows hS D F hc g v)

lemma weight_large (hF : Canonical hS D F) (l : List (RowIndex d × ℝ)) :
    (ratioMax hS D hc)⁻¹ ^ l.length ≤ ‖weight (hS:=hS) (D:=D) (R:=registers F) (hc:=hc) l‖ := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    have h₁ := ratio_ge (hc:=hc) hF (a.1.1.val+1) (a.1.2+1) a.2
    rw [show F.row (a.1.1.val+1) (a.1.2+1) = rectangleRow hS D (registers F a.1) from
      canonical_row hF a.1] at h₁
    have h₂ : (ratioMax hS D hc)⁻¹ ≤ ‖ratio (rectangleRow hS D (registers F a.1)) hc a.2‖ :=
      h₁.trans (Complex.re_le_norm _)
    have hR : 0 ≤ (ratioMax hS D hc)⁻¹ := inv_nonneg.mpr (zero_le_one.trans ratioMax_large)
    rw [weight,List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ']
    exact mul_le_mul h₂ ih (pow_nonneg hR _) (norm_nonneg _)

/-- The size factor of a word applied to a local vector supported on `2r+1` sites. -/
def wordSize (p m : ℕ) (G : ℝ) (r : ℕ) (a b : ℝ) : ℝ :=
  ((G^m * G^m)^(r+1))^8 * ((2 * ((p^m:ℕ):ℝ)^(2*r+1) * a) * (2 * ((p^m:ℕ):ℝ)^(2*r+1) * b))

/-- Overlaps of two words of rows applied to a local vector are in reach, with a bound linear in
the lengths, in the width of the row and in the support, and logarithmic in the size. -/
theorem word_reach (hF : Canonical hS D F) (hv : v ≠ 0) (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) (u : ℝ)
      (x : Loc (p^m)) (r : ℕ), Supported x r →
      Supported (spinDensity (cellSpin ((spin hS D).act v) m)) r →
      ∀ l l' : List (RowIndex d × ℝ),
      Reach Y i u ((X.along l').adjoint (X.along l (g.form.embed x)))
        (C * ((1 + l.length + l'.length) * (i.2+1)) +
          (l.length + l'.length) * Real.log (ratioMax hS D hc) +
          Real.log (1 + wordSize p m (gateCost site) r ‖x‖
            ‖spinDensity (cellSpin ((spin hS D).act v) m)‖)) := by
  let q := spinDensity (cellSpin ((spin hS D).act v) m)
  obtain ⟨C,hC,hW⟩ := X.word_kernel
  refine ⟨C,hC,fun Y i u x r hx hq l l' => ?_⟩
  obtain ⟨K,hK⟩ := hW x q r hx hq l l' i
  set W := weight (hS:=hS) (D:=D) (R:=registers F) (hc:=hc) l *
    weight (hS:=hS) (D:=D) (R:=registers F) (hc:=hc) l'
  have hW0 : W ≠ 0 := mul_ne_zero (weight_ne l) (weight_ne l')
  have hR : 0 < ratioMax hS D hc := zero_lt_one.trans_le ratioMax_large
  have hWl : (ratioMax hS D hc)⁻¹ ^ (l.length + l'.length) ≤ ‖W‖ := by
    rw [pow_add,norm_mul]
    exact mul_le_mul (weight_large hF l) (weight_large hF l') (by positivity) (norm_nonneg _)
  set B := wordSize p m (gateCost site) r ‖x‖ ‖q‖
  have hB : 0 ≤ B := by unfold B wordSize gateCost; positivity
  refine ⟨fun T => K.K (apex u T) (nadir u T) / W,(path_differentiable K u).div_const W,?_,?_⟩
  · intro T hT
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hW0),Real.exp_add,Real.exp_add,
      Real.exp_log (by linarith)]
    refine (hK _ (apex_strip u hT) _ (nadir_strip u hT)).trans ?_
    have h₁ : 1 ≤ Real.exp (((l.length:ℝ) + l'.length) * Real.log (ratioMax hS D hc)) * ‖W‖ := by
      have h₂ : Real.exp (((l.length:ℝ) + l'.length) * Real.log (ratioMax hS D hc)) =
          (ratioMax hS D hc) ^ (l.length + l'.length) := by
        rw [← Real.rpow_natCast,Real.rpow_def_of_pos hR]; push_cast; ring_nf
      rw [h₂]
      calc (1:ℝ) = (ratioMax hS D hc) ^ (l.length + l'.length) *
            (ratioMax hS D hc)⁻¹ ^ (l.length + l'.length) := by
            rw [← mul_pow,mul_inv_cancel₀ hR.ne',one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left hWl (by positivity)
    have h₃ : B ≤ 1 + B := by linarith
    calc Real.exp (C * ((1 + l.length + l'.length) * (i.2+1))) * B
        ≤ Real.exp (C * ((1 + l.length + l'.length) * (i.2+1))) * (1 + B) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
      _ ≤ Real.exp (C * ((1 + l.length + l'.length) * (i.2+1))) * (1 + B) *
          (Real.exp (((l.length:ℝ) + l'.length) * Real.log (ratioMax hS D hc)) * ‖W‖) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring
  · intro t h₀ h₁
    have hz := edge_strip u (by linarith : (0:ℝ) < t) h₁
    change K.K (apex u t) (nadir u t) / W = _
    rw [apex_real,nadir_real,X.moving_value hv he Y x l l' i K hz,
      ContinuousLinearMap.adjoint_inner_left]
    field_simp
    ring

end Rows

end Constants

end Kpz.ThermalPressure.Kernel
