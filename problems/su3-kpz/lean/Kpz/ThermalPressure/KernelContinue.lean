import Kpz.ThermalPressure.KernelWord
import Kpz.ThermalPressure.KernelRoot
import Kpz.ThermalPressure.JointWindow
import Kpz.ThermalDefect.Hartogs

/-!
# Continuation of a pair of rows between words

Between two words of rows, a pair of rows at conjugate rapidities has the
matrix element of the corresponding unitary double row, multiplied by the
partition ratios. The kernel of the words is defined beyond the conjugate
distance one, where the double row is not.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.Profile
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Strip
variable {f : ℝ → ℝ → ℂ}

/-- A kernel on the strip is analytic in both rapidities together. -/
lemma kernel_analytic (K : StripKernel f) {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) :
    AnalyticAt ℂ (Function.uncurry K.K) (w,z) := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (strip_open.mem_nhds hw)
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (strip_open.mem_nhds hz)
  exact ThermalDefect.Cauchy.bidisk hr hs _ (K.continuous.mono (Set.prod_mono hr' hs'))
    (fun v hv => (K.left v (hs' hv)).mono hr') (fun u hu => (K.right u (hr' hu)).mono hs')

/-- The rapidity that becomes `z` after the stretching by three halves. -/
def shrink (z : ℂ) : ℂ := ((2/3:ℝ):ℂ)*z

lemma shrink_strip {z : ℂ} (hz : |z.im| < 3/4) : shrink z ∈ strip := by
  change |(((2/3:ℝ):ℂ)*z).im| < 1/2
  rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2/3)]
  linarith

lemma strip_shrink {z : ℂ} (hz : z ∈ strip) : shrink z ∈ strip :=
  shrink_strip (lt_trans (show |z.im| < 1/2 from hz) (by norm_num))

lemma shrink_real (x : ℝ) : shrink x = ((2/3*x:ℝ):ℂ) := (Complex.ofReal_mul _ _).symm

end Strip

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

variable (hS D R hc) in
/-- The partition ratio of one row, on the strip. -/
abbrev rowRatio (i : RowIndex d) (z : ℂ) : ℂ := ratio (rectangleRow hS D (R i)) hc z

namespace Rows
variable (X : Rows hS D R hc g v)

lemma ratio_real_ne (i : RowIndex d) (x : ℝ) : rowRatio hS D R hc i x ≠ 0 :=
  ratio_ne _ (rectangle_reflective hS D (R i)) hc (strip_real x)

lemma weight_ne (l : List (RowIndex d × ℝ)) : weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l ≠ 0 := by
  refine List.prod_ne_zero fun h => ?_
  obtain ⟨a,_,ha⟩ := List.mem_map.mp h
  exact ratio_real_ne a.1 a.2 ha

omit [NeZero d] [NeZero p] [∀ i, Nonempty (ι i)] [NeZero m] in
lemma star_commute {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U W : H →L[ℂ] H} (hu : U ∈ unitary (H →L[ℂ] H)) (h : Commute U W) : Commute (star U) W := by
  have h₁ : star U * U = 1 := hu.1
  have h₂ : U * star U = 1 := hu.2
  change star U * W = W * star U
  calc
    _ = star U * W * (U * star U) := by rw [h₂,mul_one]
    _ = star U * (W * U) * star U := by simp only [mul_assoc]
    _ = (star U * U) * W * star U := by rw [← h.eq]; simp only [mul_assoc]
    _ = _ := by rw [h₁,one_mul]

lemma along_unitary (hv : v ≠ 0) (l : List (RowIndex d × ℝ)) :
    X.along l ∈ unitary (g.form.H →L[ℂ] g.form.H) := by
  refine Submonoid.list_prod_mem _ fun T hT => ?_
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hT
  exact (X.family hv).unit a.1 a.2

lemma along_commute (l : List (RowIndex d × ℝ)) (i : RowIndex d) (u : ℝ) :
    Commute (X.along l) (X.cut i u).T := by
  refine (Commute.list_prod_right _ _ fun T hT => ?_).symm
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hT
  exact X.commute _ _ _ _

variable (hS D R hc g v) in
/-- The matrix elements continued by `word_kernel`, between a vector and the charge of a cell. -/
abbrev element (X : Rows hS D R hc g v) (f : g.form.H) (l l' : List (RowIndex d × ℝ))
    (i : RowIndex d) (a b : ℝ) : ℂ :=
  ⟪X.along l f,
    X.along l' ((X.cut i (3/2*a)).T ((X.cut i (3/2*b)).T (cellCharge hS D hc g v)))⟫_ℂ *
  (weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l * (weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l' *
    (rowRatio hS D R hc i (3/2*a : ℝ) * rowRatio hS D R hc i (3/2*b : ℝ))))

theorem moving_value (hv : v ≠ 0) (he : ‖cellCharge hS D hc g v‖ = 1)
    (Y : DoubleRows hS D R hc g v) (x : Loc (p^m)) (l l' : List (RowIndex d × ℝ)) (i : RowIndex d)
    (K : StripKernel (element hS D R hc g v X (g.form.embed x) l l' i)) {z : ℂ} (hz : z ∈ strip) :
    K.K (shrink z) (shrink (conj z)) =
      ⟪X.along l (g.form.embed x),X.along l' (double Y i z)⟫_ℂ *
      (weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l * (weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l' *
        (rowRatio hS D R hc i z * rowRatio hS D R hc i (conj z)))) := by
  let e := cellCharge hS D hc g v
  let F := X.family hv
  let W := weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l
  let W' := weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l'
  let q := rowRatio hS D R hc i
  have hW : W ≠ 0 := weight_ne l
  have hW' : W' ≠ 0 := weight_ne l'
  have hq (z : ℂ) (hz : z ∈ strip) : q z ≠ 0 :=
    ratio_ne _ (rectangle_reflective hS D (R i)) hc hz
  have hqd : DifferentiableOn ℂ q strip := ratio_differentiable _ hc
  let V := (X.along l').adjoint * X.along l
  let a := V (g.form.embed x)
  obtain ⟨Ω,_,_,_,ρ,⟨A⟩⟩ := F.realize
  borelize Ω
  obtain ⟨T⟩ := ThermalPressure.Joint.transform_exists ρ he
  let P := ThermalPressure.Joint.RowFamily.extend A T i
  have hn (w : ℂ) (hw : w ∈ strip) (y : ℂ) (hy : y ∈ strip) : W*(W'*(q w*q y)) ≠ 0 :=
    mul_ne_zero hW (mul_ne_zero hW' (mul_ne_zero (hq _ hw) (hq _ hy)))
  have hsd : DifferentiableOn ℂ shrink strip :=
    (differentiable_id.const_mul _).differentiableOn
  have hs (u w : ℝ) : ⟪X.along l (g.form.embed x),X.along l' ((X.cut i u).T ((X.cut i w).T e))⟫_ℂ =
      ⟪a,F.R i w (F.R i u e)⟫_ℂ := by
    have h₁ := congrArg (fun U : g.form.H →L[ℂ] g.form.H => U e) (X.commute i u i w).eq
    change (X.cut i u).T ((X.cut i w).T e) = (X.cut i w).T ((X.cut i u).T e) at h₁
    rw [h₁]
    exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  let K' : StripKernel (fun u v => ⟪a,F.R i v (F.R i u e)⟫_ℂ) := {
    K := fun w y => K.K (shrink w) (shrink y) / (W*(W'*(q w*q y)))
    real := fun u w => by
      rw [shrink_real,shrink_real,K.real]
      have h₁ : 3/2*(2/3*u) = u := by ring
      have h₂ : 3/2*(2/3*w) = w := by ring
      simp only [element,h₁,h₂]
      rw [mul_div_cancel_right₀ _ (mul_ne_zero hW (mul_ne_zero hW'
        (mul_ne_zero (hq _ (strip_real u)) (hq _ (strip_real w)))))]
      exact hs u w
    left := fun y hy => ((K.left _ (strip_shrink hy)).comp hsd fun w hw => strip_shrink hw).div
      ((differentiableOn_const _).mul ((differentiableOn_const _).mul
        (hqd.mul (differentiableOn_const _)))) fun w hw => hn w hw y hy
    right := fun w hw => ((K.right _ (strip_shrink hw)).comp hsd fun y hy => strip_shrink hy).div
      ((differentiableOn_const _).mul ((differentiableOn_const _).mul
        ((differentiableOn_const _).mul hqd))) fun y hy => hn w hw y hy
    continuous := by
      have h₁ : ContinuousOn (fun y : ℂ × ℂ => q y.1) (strip ×ˢ strip) :=
        hqd.continuousOn.comp continuousOn_fst fun y hy => hy.1
      have h₂ : ContinuousOn (fun y : ℂ × ℂ => q y.2) (strip ×ˢ strip) :=
        hqd.continuousOn.comp continuousOn_snd fun y hy => hy.2
      have h₃ : ContinuousOn (fun y : ℂ × ℂ => K.K (shrink y.1) (shrink y.2)) (strip ×ˢ strip) :=
        K.continuous.comp (f:=fun y : ℂ × ℂ => (shrink y.1,shrink y.2))
          (by unfold shrink; fun_prop) fun y hy => ⟨strip_shrink hy.1,strip_shrink hy.2⟩
      exact h₃.div (continuousOn_const.mul (continuousOn_const.mul (h₁.mul h₂)))
        fun y hy => hn _ hy.1 _ hy.2 }
  obtain ⟨K₀⟩ := X.adjoint_kernel hv i (spinDensity (cellSpin ((spin hS D).act v) m))
  obtain ⟨Kx⟩ := X.adjoint_kernel hv i x
  have hV : V ∈ unitary (g.form.H →L[ℂ] g.form.H) :=
    mul_mem (Unitary.star_mem (X.along_unitary hv l')) (X.along_unitary hv l)
  let K₁ : StripKernel (fun u v => ⟪(F.R i u).adjoint a,(F.R i v).adjoint a⟫_ℂ) := {
    K := Kx.K
    real := fun u w => by
      rw [Kx.real]
      have h₁ (t : ℝ) : (F.R i t).adjoint a = V ((F.R i t).adjoint (g.form.embed x)) := by
        have h₂ : Commute V (F.R i t) :=
          (star_commute (X.along_unitary hv l') (X.along_commute l' i t)).mul_left
            (X.along_commute l i t)
        have h₃ := (star_commute (F.unit i t) h₂.symm).eq
        exact congrArg (fun U : g.form.H →L[ℂ] g.form.H => U (g.form.embed x)) h₃
      rw [h₁,h₁]
      exact ((ContinuousLinearMap.inner_map_map_of_mem_unitary hV _ _)).symm
    left := Kx.left
    right := Kx.right
    continuous := Kx.continuous }
  obtain ⟨hm,hy⟩ := (X.paired hv Y).identify A T he i hz
  have hp := P.pair_test hz (Y:=⟨_,hm⟩) (by
    filter_upwards [hy] with x hx
    rw [← hx,ThermalPressure.Joint.coeff_mem T hm]) K₀ K₁ K'
  have hz' := strip_conj hz
  have h₁ : K.K (shrink z) (shrink (conj z)) = K'.K z (conj z) * (W*(W'*(q z*q (conj z)))) :=
    (div_mul_cancel₀ _ (hn z hz _ hz')).symm
  rw [h₁,hp]
  congr 1
  change ⟪(X.along l').adjoint (X.along l (g.form.embed x)),_⟫_ℂ = _
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

end Rows

end Kpz.ThermalPressure.Kernel
