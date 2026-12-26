import Kpz.ThermalPressure.GapReturn
import Kpz.ThermalPressure.GapLimit

/-!
# The adjoint gap of a pair of rows

A register matrix of adjoint type cannot commute with a pair of rows on a
cell of a rectangular spin, up to an error that is small compared with the
inverse of the width plus the rapidity. The estimate is uniform in the
registers, in the rapidity and in the distance to the fusion point. The
proof is by contradiction. In a sequence of counterexamples the width or the
rapidity diverges, and the matrix can be transported through fundamental
sites without a change. This contradicts the gap at one fundamental site.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section One
variable {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
  (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ} (hz : z ∈ strip) (u : ℝ)

/-- The denominator of the gate of a pair on a fundamental site. -/
def boxDen (i : RowIndex d) (z : ℂ) (u : ℝ) : ℝ := pairDen (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im)

include hz in
lemma boxDen_pos : 0 < boxDen i z u := pairDen_pos (positive_width i) (twice_lt hz).le u

lemma box_star : (boxGate R hz u).Rᴴ = ((boxDen i z u:ℂ)⁻¹) •
    (fusionEven R.totalSpin (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im) -
      fusionOdd R.totalSpin (boxEdge R z) u) := by
  have hZ := R.total_hermitian (height_lt i).le
  have hs := fusionEdge_skew (R.anticommutation (height_lt i).le) hZ
    (R.relative_hermitian (height_lt i).le) (2*z.im)
  change ((boxDen i z u:ℂ)⁻¹ • (fusionEven _ _ _ _ + fusionOdd _ _ _))ᴴ = _
  rw [conjTranspose_smul,conjTranspose_add,fusionEven_hermitian hZ,fusionOdd_skew hZ hs,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,← sub_eq_add_neg]
  rfl

lemma odd_total : R.totalSpin * fusionOdd R.totalSpin (boxEdge R z) u +
    fusionOdd R.totalSpin (boxEdge R z) u * R.totalSpin =
      (2*Complex.I*u) • (R.totalSpin * R.totalSpin) := by
  have h := fusionEdge_anti (R.anticommutation (height_lt i).le) (2*z.im)
  change R.totalSpin * boxEdge R z = -(boxEdge R z * R.totalSpin) at h
  rw [fusionOdd,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,h]
  module

lemma even_total : R.totalSpin * fusionEven R.totalSpin (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im) =
    fusionEven R.totalSpin (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im) * R.totalSpin := by
  rw [fusionEven,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]

/-- The commutation of the pair with its total spin. -/
lemma box_first : (boxGate R hz u).R * R.totalSpin = R.totalSpin * (boxGate R hz u).Rᴴ +
    (2*Complex.I*u/boxDen i z u) • (R.totalSpin * R.totalSpin) := by
  rw [box_star]
  change ((boxDen i z u:ℂ)⁻¹ • (fusionEven _ _ _ _ + fusionOdd _ (boxEdge R z) _)) * _ = _
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_sub,even_total R u,div_eq_inv_mul,
    mul_smul,← odd_total R u]
  module

lemma box_second : R.totalSpin * (boxGate R hz u).R = (boxGate R hz u).Rᴴ * R.totalSpin +
    (2*Complex.I*u/boxDen i z u) • (R.totalSpin * R.totalSpin) := by
  rw [box_star]
  change _ * ((boxDen i z u:ℂ)⁻¹ • (fusionEven _ _ _ _ + fusionOdd _ (boxEdge R z) _)) = _
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_add,even_total R u,div_eq_inv_mul,
    mul_smul,← odd_total R u]
  module

/-- The real part of the pair is a function of its total spin. -/
lemma box_real : (boxGate R hz u).R + (boxGate R hz u).Rᴴ =
    ((2*(u^2+(2*z.im)^2/4+halfWidth (i.1.val+1) (i.2+1)^2)/boxDen i z u:ℝ):ℂ) • 1 -
      ((boxDen i z u:ℂ)⁻¹) • (R.totalSpin * R.totalSpin) := by
  rw [box_star]
  change ((boxDen i z u:ℂ)⁻¹ • (fusionEven _ _ _ _ + fusionOdd _ (boxEdge R z) _)) + _ = _
  rw [fusionEven]
  push_cast
  module

/-- A register matrix passes a gate up to the part that is traceless on the site. -/
lemma gate_pass (G : Gate (ι × ι) d) (X : Mat (ι × ι)) :
    normalizedHS (G.R * auxHom (ι × ι) (Fin d) X - auxHom (ι × ι) (Fin d) (transport G X) * G.R) ≤
      normalizedHS (offset (G.R * auxHom (ι × ι) (Fin d) X * G.Rᴴ)) := by
  have h : G.R * auxHom (ι × ι) (Fin d) X - auxHom (ι × ι) (Fin d) (transport G X) * G.R =
      offset (G.R * auxHom (ι × ι) (Fin d) X * G.Rᴴ) * G.R := by
    rw [offset,← transport_eq,Matrix.sub_mul,Matrix.mul_assoc (G.R*_),G.unit_left,Matrix.mul_one]
  rw [h]
  exact (hs_mul_right _ _).trans (mul_le_of_le_one_right (normalizedHS_nonneg _) (gate_norm G))

/-- The commutator of a gate, in the two orders. -/
lemma defect_order (G : Gate (ι × ι) d) (X : Mat (ι × ι)) :
    normalizedHS (HalfLine.defect G X) =
      normalizedHS (G.R * auxHom (ι × ι) (Fin d) X - auxHom (ι × ι) (Fin d) X * G.R) := by
  have h : HalfLine.defect G X =
      -(G.Rᴴ * (G.R * auxHom (ι × ι) (Fin d) X - auxHom (ι × ι) (Fin d) X * G.R)) := by
    rw [HalfLine.defect,Matrix.mul_sub,← Matrix.mul_assoc G.Rᴴ G.R,G.unit_left,Matrix.one_mul,neg_sub,
      Matrix.mul_assoc]
  rw [h,hs_neg]
  refine le_antisymm ((hs_mul_left _ _).trans (mul_le_of_le_one_left (normalizedHS_nonneg _)
    (gate_norm (opposite G)))) ?_
  have h' : G.R * auxHom (ι × ι) (Fin d) X - auxHom (ι × ι) (Fin d) X * G.R =
      G.R * (G.Rᴴ * (G.R * auxHom (ι × ι) (Fin d) X - auxHom (ι × ι) (Fin d) X * G.R)) := by
    rw [← Matrix.mul_assoc,G.unit_right,Matrix.one_mul]
  conv_lhs => rw [h']
  exact (hs_mul_left _ _).trans (mul_le_of_le_one_left (normalizedHS_nonneg _) (gate_norm G))

end One

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) (hd : 0 < d-1) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  (R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)) (m : ℕ) [NeZero m]

/-- A sequence of pairs for which the gap closes faster than the inverse scale. -/
structure Escape where
  i : ℕ → RowIndex d
  z : ℕ → ℂ
  inside : ∀ k, z k ∈ strip
  upper : ∀ k, 0 ≤ (z k).im
  L : ∀ k, Mat (ι (i k) × ι (i k))
  L' : ∀ k, Mat (ι (i k) × ι (i k))
  M : ∀ k, Metric (rectangleRow hS D (R (i k))) (rectangleRow hS D (R (i k))) (z k) (conj (z k)) (L k) (L' k)
  root : ∀ k, L k = pairLeft (R (i k)) (z k)
  Q : ∀ k, Mat (ι (i k) × ι (i k))
  X : ∀ k, Mat (ι (i k) × ι (i k))
  charge : ∀ k, Q k ∈ Submodule.span ℂ (Set.range (HalfLine.spins (R (i k)).chargeTensor))
  charged : ∀ k, X k ∈ Charged (HalfLine.spins (R (i k)).chargeTensor) (Q k)
  size : ∀ k, normalizedHS (X k) = 1
  small : ∀ k : ℕ, ((k:ℝ)+1) * ((halfWidth ((i k).1.val+1) ((i k).2+1) + |(z k).re|) *
    normalizedHS (HalfLine.defect (pairCell hS D m (M k)) (X k))) ≤ 1

namespace Escape
variable {hS D R m} (e : Escape hS D R m)

/-- The scale of a pair, its gate on a fundamental site, and the error. -/
def U (k : ℕ) : ℝ := halfWidth ((e.i k).1.val+1) ((e.i k).2+1) + |(e.z k).re|
def G (k : ℕ) : Gate (ι (e.i k) × ι (e.i k)) d := boxGate (R (e.i k)) (e.inside k) (e.z k).re
def ε (k : ℕ) : ℝ := normalizedHS (HalfLine.defect (pairCell hS D m (e.M k)) (e.X k))

/-- The matrix transported through some fundamental sites. -/
def Y (j k : ℕ) : Mat (ι (e.i k) × ι (e.i k)) := (transport (e.G k) ^ j) (e.X k)

abbrev Space (k : ℕ) := (ι (e.i k) × ι (e.i k)) × Fin d

def F (j : ℕ) : Matrices e.Space := fun k => auxHom _ (Fin d) (e.Y j k)
def gate : Matrices e.Space := fun k => (e.G k).R
def spin : Matrices e.Space := fun k => ((e.U k:ℂ)⁻¹) • (R (e.i k)).totalSpin
def den (k : ℕ) : ℝ := boxDen (e.i k) (e.z k) (e.z k).re
def twistScalar (k : ℕ) : ℂ := 2*Complex.I*(e.z k).re*e.U k/e.den k
def twist : Matrices e.Space := fun k => e.twistScalar k • (e.spin k * e.spin k)

lemma U_one (k : ℕ) : 1 ≤ e.U k := by
  unfold U; linarith [positive_width (e.i k),abs_nonneg (e.z k).re]

lemma ε_nonneg (k : ℕ) : 0 ≤ e.ε k := normalizedHS_nonneg _

lemma Uε_zero : Tendsto (fun k => e.U k * e.ε k) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => mul_nonneg (by linarith [e.U_one k]) (e.ε_nonneg k)) (fun k => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact e.small k

lemma ε_zero : Tendsto e.ε atTop (𝓝 0) :=
  squeeze_zero e.ε_nonneg (fun k => le_mul_of_one_le_left (e.ε_nonneg k) (e.U_one k)) e.Uε_zero

lemma Uε_one (k : ℕ) : e.U k * e.ε k ≤ 1 := by
  refine le_trans ?_ (e.small k)
  exact le_mul_of_one_le_left (mul_nonneg (by linarith [e.U_one k]) (e.ε_nonneg k))
    (by linarith [Nat.cast_nonneg (α:=ℝ) k])

lemma Y_succ (j k : ℕ) : e.Y (j+1) k = transport (e.G k) (e.Y j k) := by
  unfold Y; rw [_root_.pow_succ',mul_apply_eq_comp]

lemma Y_charged (j k : ℕ) : e.Y j k ∈ Charged (HalfLine.spins (R (e.i k)).chargeTensor) (e.Q k) := by
  induction j with
  | zero => exact e.charged k
  | succ j ih =>
    rw [Y_succ]
    exact transport_charged (spin_commute (R (e.i k)) (Nat.succ_pos _) (height_lt _) (Nat.succ_pos _)
      (e.z k).re (2*(e.z k).im) (twice_lt (e.inside k)).le) ih

lemma Y_one (j k : ℕ) : normalizedHS (e.Y j k) ≤ 1 := (transport_iterate _ j _).trans (e.size k).le

lemma den_pos (k : ℕ) : 0 < e.den k := boxDen_pos (e.inside k) _

lemma den_large (k : ℕ) : e.U k^2/8 ≤ e.den k := by
  have := pairDen_large (positive_width (e.i k)) (twice_lt (e.inside k)).le (e.z k).re (x:=0) (by simp)
  rwa [add_zero] at this

lemma ratio_small (k : ℕ) : e.U k^2/e.den k ≤ 8 := by
  rw [div_le_iff₀ (e.den_pos k)]
  linarith [e.den_large k]

lemma spin_norm (k : ℕ) : ‖e.spin k‖ ≤ 2 := by
  have hU : 0 < e.U k := by linarith [e.U_one k]
  rw [spin,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU,inv_mul_le_iff₀ hU]
  refine ((R (e.i k)).totalSpin_norm (height_lt _)).trans ?_
  unfold U
  linarith [abs_nonneg (e.z k).re]

lemma spin_star (k : ℕ) : (e.spin k)ᴴ = e.spin k := by
  rw [spin,conjTranspose_smul,(R (e.i k)).total_hermitian (height_lt _).le,Complex.star_def,map_inv₀,
    Complex.conj_ofReal]

/-- The total spin in units of the scale. -/
lemma spin_square (k : ℕ) : (R (e.i k)).totalSpin * (R (e.i k)).totalSpin =
    ((e.U k:ℂ)^2) • (e.spin k * e.spin k) := by
  have hU : (e.U k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [e.U_one k])
  rw [spin,smul_mul_smul_comm,smul_smul,show (e.U k:ℂ)^2*((e.U k:ℂ)⁻¹*(e.U k:ℂ)⁻¹) = 1 by field_simp,
    one_smul]

include hd in
/-- The scale diverges. -/
lemma U_zero : Tendsto (fun k => (e.U k)⁻¹) atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := pair_moves hS hd D m
  have hc : Tendsto (fun k => ((e.U k)⁻¹)^3) atTop (𝓝 0) := by
    refine squeeze_zero (g:=fun k : ℕ => K*(1/((k:ℝ)+1)))
      (fun k => pow_nonneg (inv_nonneg.mpr (by linarith [e.U_one k])) _) (fun k => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul K)
    have hU := e.U_one k
    have h₁ : normalizedHS (e.X k) ≤ K*(e.U k^4*e.ε k) :=
      (h (R (e.i k)) (e.inside k) (e.upper k) (e.M k) (e.root k) (e.X k)).2 (e.Q k) (e.charge k) (e.charged k)
    rw [e.size k] at h₁
    have h₂ := e.small k
    change ((k:ℝ)+1)*(e.U k*e.ε k) ≤ 1 at h₂
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    rw [mul_one_div,le_div_iff₀ hk,inv_pow,inv_mul_le_iff₀ (by positivity)]
    calc
      (k:ℝ)+1 ≤ (k+1)*(K*(e.U k^4*e.ε k)) := le_mul_of_one_le_right hk.le h₁
      _ = (K*e.U k^3)*((k+1)*(e.U k*e.ε k)) := by ring
      _ ≤ (K*e.U k^3)*1 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have h₃ := hc.rpow_const (p:=((3:ℕ):ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at h₃
  refine h₃.congr fun k => ?_
  exact Real.pow_rpow_inv_natCast (inv_nonneg.mpr (by linarith [e.U_one k])) (by norm_num)

/-- Bounded matrices of adjoint type almost commute with the total spin in units of the scale. -/
lemma still {w : ∀ k, Mat (ι (e.i k) × ι (e.i k))} {C : ℝ} (hd : 0 < d-1)
    (hw : ∀ k, w k ∈ Charged (HalfLine.spins (R (e.i k)).chargeTensor) (e.Q k))
    (hC : ∀ k, normalizedHS (w k) ≤ C) :
    Near ((fun k => auxHom _ (Fin d) (w k) : Matrices e.Space) * e.spin)
      (e.spin * (fun k => auxHom _ (Fin d) (w k) : Matrices e.Space)) := by
  refine near_of_le (f:=fun k => (e.U k)⁻¹*(Real.sqrt 2*C))
    (by simpa using (e.U_zero hd).mul_const (Real.sqrt 2*C)) fun k => ?_
  have hU : 0 < e.U k := by linarith [e.U_one k]
  have h : ((fun k => auxHom _ (Fin d) (w k) : Matrices e.Space) * e.spin) k -
      (e.spin * (fun k => auxHom _ (Fin d) (w k) : Matrices e.Space)) k =
        -((e.U k:ℂ)⁻¹ • adM (R (e.i k)).totalSpin (auxHom _ (Fin d) (w k))) := by
    change auxHom _ (Fin d) (w k) * ((e.U k:ℂ)⁻¹ • _) - ((e.U k:ℂ)⁻¹ • _) * auxHom _ (Fin d) (w k) = _
    rw [Matrix.mul_smul,Matrix.smul_mul,ad_apply,← smul_sub,← smul_neg,neg_sub]
  rw [h,hs_neg,hs_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU,
    spin_energy (R (e.i k)) (Nat.succ_pos _) (height_lt _) (Nat.succ_pos _) (e.charge k) (hw k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC k) (Real.sqrt_nonneg _))
    (inv_nonneg.mpr hU.le)

lemma twist_norm (k : ℕ) : ‖e.twistScalar k‖ ≤ 16 := by
  have hU := e.U_one k
  have hD := e.den_pos k
  have hu : |(e.z k).re| ≤ e.U k := by
    unfold U; linarith [positive_width (e.i k)]
  rw [twistScalar,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hD,abs_of_pos (by linarith : 0 < e.U k),div_le_iff₀ hD]
  have := e.den_large k
  nlinarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ e.U k)]

lemma gate_tame : Tame e.gate := ⟨1,fun k => gate_norm (e.G k)⟩
lemma spin_tame : Tame e.spin := ⟨2,e.spin_norm⟩

/-- A bounded multiple of the square of the spin commutes with whatever commutes with the spin. -/
lemma square_still {A : Matrices e.Space} (h : Near (A*e.spin) (e.spin*A)) {c : ℕ → ℂ} {C : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ C) : Near (A * (fun k => c k • (e.spin k * e.spin k) : Matrices e.Space))
      ((fun k => c k • (e.spin k * e.spin k) : Matrices e.Space) * A) := by
  have h₁ : Near (A * (e.spin * e.spin)) ((e.spin * e.spin) * A) := by
    have a₁ := h.right e.spin_tame
    have a₂ := h.left e.spin_tame
    rw [mul_assoc,mul_assoc] at a₁
    rw [← mul_assoc e.spin e.spin A] at a₂
    exact a₁.trans a₂
  have h₂ := h₁.scalar hc
  have e₁ : (fun k => c k • (A * (e.spin * e.spin)) k) =
      A * (fun k => c k • (e.spin k * e.spin k) : Matrices e.Space) := by
    funext k; exact (Matrix.mul_smul _ _ _).symm
  have e₂ : (fun k => c k • ((e.spin * e.spin) * A) k) =
      (fun k => c k • (e.spin k * e.spin k) : Matrices e.Space) * A := by
    funext k; exact (Matrix.smul_mul _ _ _).symm
  rwa [e₁,e₂] at h₂

lemma F_still (hd : 0 < d-1) (j : ℕ) : Near (e.F j * e.spin) (e.spin * e.F j) :=
  e.still hd (e.Y_charged j) (e.Y_one j)

/-- The defect of the transported matrices. -/
lemma defects (hd : 0 < d-1) : ∃ K : ℝ, 1 ≤ K ∧ ∀ j k,
    normalizedHS (HalfLine.defect (pairCell hS D m (e.M k)) (e.Y j k)) ≤ K^j*e.ε k ∧
    ∀ (w : Mat (ι (e.i k) × ι (e.i k))) (x : ℝ), |x| ≤ 1 →
      normalizedHS (offset ((boxGate (R (e.i k)) (e.inside k) ((e.z k).re+x)).R * auxHom _ (Fin d) w *
        (boxGate (R (e.i k)) (e.inside k) ((e.z k).re+x)).Rᴴ)) ≤
          K * normalizedHS (HalfLine.defect (pairCell hS D m (e.M k)) w) := by
  obtain ⟨K,hK,h⟩ := pair_moves hS hd D m
  have h' (k : ℕ) (w : Mat (ι (e.i k) × ι (e.i k))) :=
    (h (R (e.i k)) (e.inside k) (e.upper k) (e.M k) (e.root k) w).1
  refine ⟨K,hK,fun j k => ⟨?_,fun w x hx => (h' k w x hx).1⟩⟩
  induction j with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ j ih =>
    have h₁ := (h' k (e.Y j k) 0 (by simp)).2
    rw [add_zero] at h₁
    rw [Y_succ]
    refine h₁.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans (le_of_eq ?_))
    ring

lemma F_move (hd : 0 < d-1) (j : ℕ) : Near (e.gate * e.F j) (e.F (j+1) * e.gate) := by
  obtain ⟨K,hK,h⟩ := e.defects hd
  refine near_of_le (f:=fun k => K*(K^j*e.ε k)) (by simpa using (e.ε_zero.const_mul (K^j)).const_mul K)
    fun k => ?_
  have h₁ := (h j k).2 (e.Y j k) 0 (by simp)
  rw [add_zero] at h₁
  change normalizedHS ((e.G k).R * auxHom _ (Fin d) (e.Y j k) -
    auxHom _ (Fin d) (e.Y (j+1) k) * (e.G k).R) ≤ _
  rw [Y_succ]
  exact (gate_pass (e.G k) _).trans (h₁.trans (mul_le_mul_of_nonneg_left (h j k).1 (by linarith)))

/-- The coefficient of the spin squared in the real part of the gate. -/
def evenScalar (k : ℕ) : ℂ := (e.U k:ℂ)^2/e.den k

lemma even_norm (k : ℕ) : ‖e.evenScalar k‖ ≤ 8 := by
  rw [evenScalar,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (e.den_pos k),sq_abs]
  exact e.ratio_small k

/-- The constant term of the real part of the gate. -/
def realScalar (k : ℕ) : ℝ := 2*((e.z k).re^2+(2*(e.z k).im)^2/4+
  halfWidth ((e.i k).1.val+1) ((e.i k).2+1)^2)/e.den k

lemma gate_real (k : ℕ) : e.gate k + (e.gate k)ᴴ =
    ((e.realScalar k:ℝ):ℂ) • 1 - e.evenScalar k • (e.spin k * e.spin k) := by
  have h := box_real (R (e.i k)) (e.inside k) (e.z k).re
  rw [e.spin_square k,smul_smul] at h
  refine h.trans ?_
  rw [evenScalar,div_eq_inv_mul ((e.U k:ℂ)^2)]
  rfl

theorem moving (hd : 0 < d-1) : Moving e.gate e.spin e.twist e.F where
  unit := by funext k; exact (e.G k).unit_left
  unit' := by funext k; exact (e.G k).unit_right
  tame := e.gate_tame
  spin := e.spin_tame
  twist := by
    refine ⟨16*(2*2),fun k => ?_⟩
    change ‖e.twistScalar k • (e.spin k * e.spin k)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (e.twist_norm k) ((norm_mul_le _ _).trans (mul_le_mul (e.spin_norm k)
      (e.spin_norm k) (norm_nonneg _) (by norm_num))) (norm_nonneg _) (by norm_num)
  first := by
    funext k
    have h := box_first (R (e.i k)) (e.inside k) (e.z k).re
    have hU : (e.U k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [e.U_one k])
    change (e.G k).R * ((e.U k:ℂ)⁻¹ • _) = ((e.U k:ℂ)⁻¹ • _) * (e.G k).Rᴴ + e.twistScalar k • _
    rw [Matrix.mul_smul,Matrix.smul_mul]
    change (e.U k:ℂ)⁻¹ • ((boxGate _ _ _).R * _) = _
    rw [h,e.spin_square k,smul_add,smul_smul,smul_smul]
    congr 2
    rw [twistScalar]
    change (e.U k:ℂ)⁻¹*(2*Complex.I*(e.z k).re/e.den k)*(e.U k:ℂ)^2 = _
    field_simp
  second := by
    funext k
    have h := box_second (R (e.i k)) (e.inside k) (e.z k).re
    have hU : (e.U k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [e.U_one k])
    change ((e.U k:ℂ)⁻¹ • _) * (e.G k).R = (e.G k).Rᴴ * ((e.U k:ℂ)⁻¹ • _) + e.twistScalar k • _
    rw [Matrix.mul_smul,Matrix.smul_mul]
    change (e.U k:ℂ)⁻¹ • (_ * (boxGate _ _ _).R) = _
    rw [h,e.spin_square k,smul_add,smul_smul,smul_smul]
    congr 2
    rw [twistScalar]
    change (e.U k:ℂ)⁻¹*(2*Complex.I*(e.z k).re/e.den k)*(e.U k:ℂ)^2 = _
    field_simp
  move := e.F_move hd
  still := e.F_still hd
  still' j := e.square_still (e.F_still hd j) e.twist_norm
  real j := by
    have h₁ := (e.square_still (e.F_still hd j) e.even_norm).neg
    have h₂ : Near (fun k => ((e.realScalar k:ℝ):ℂ) • e.F j k)
      (fun k => ((e.realScalar k:ℝ):ℂ) • e.F j k) := Near.refl _
    have h₃ := h₂.add h₁
    have e₁ : e.F j * (e.gate + star e.gate) = (fun k => ((e.realScalar k:ℝ):ℂ) • e.F j k) +
        -(e.F j * (fun k => e.evenScalar k • (e.spin k * e.spin k) : Matrices e.Space)) := by
      funext k
      change e.F j k * (e.gate k + (e.gate k)ᴴ) = ((e.realScalar k:ℝ):ℂ) • e.F j k +
        -(e.F j k * (e.evenScalar k • (e.spin k * e.spin k)))
      rw [gate_real,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,sub_eq_add_neg]
    have e₂ : (e.gate + star e.gate) * e.F j = (fun k => ((e.realScalar k:ℝ):ℂ) • e.F j k) +
        -((fun k => e.evenScalar k • (e.spin k * e.spin k) : Matrices e.Space) * e.F j) := by
      funext k
      change (e.gate k + (e.gate k)ᴴ) * e.F j k = ((e.realScalar k:ℝ):ℂ) • e.F j k +
        -((e.evenScalar k • (e.spin k * e.spin k)) * e.F j k)
      rw [gate_real,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_add_neg]
    rw [e₁,e₂]
    exact h₃

/-- The deviation of the gate from the identity is controlled by the total spin. -/
lemma unit_small (hd : 0 < d-1) {A : Matrices e.Space} (hA : Limited A) (h : Near (A*e.spin) 0) :
    Near (A * ((e.gate-1) * star (e.gate-1))) 0 := by
  have hs : Tendsto (fun k => ‖((2-e.realScalar k:ℝ):ℂ)‖) atTop (𝓝 0) := by
    refine squeeze_zero (g:=fun k => 128*(e.U k)⁻¹) (fun k => norm_nonneg _) (fun k => ?_)
      (by simpa using (e.U_zero hd).const_mul 128)
    rw [Complex.norm_real,Real.norm_eq_abs]
    set r := halfWidth ((e.i k).1.val+1) ((e.i k).2+1) with hr
    set u := (e.z k).re
    set t := 2*(e.z k).im
    set W := u^2+t^2/4+r^2 with hW
    have hD := e.den_pos k
    have hDl := e.den_large k
    have hU := e.U_one k
    have hU₀ : 0 < e.U k := by linarith
    have hr₁ : 1 ≤ r := positive_width (e.i k)
    have hrU : r ≤ e.U k := by unfold U; linarith [abs_nonneg (e.z k).re]
    have ht : t^2 ≤ 1 := by
      have := (twice_lt (e.inside k)).le
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hsq : e.den k^2 = (u^2+r^2-t^2/4)^2+(u*t)^2 := pairDen_sq _ _ _
    have h₁ : (W-e.den k)*(W+e.den k) = t^2*r^2 := by
      have : (W-e.den k)*(W+e.den k) = W^2 - e.den k^2 := by ring
      rw [this,hsq,hW]; ring
    have hW₀ : 0 < W := by positivity
    have h₂ : 0 ≤ W-e.den k := by
      by_contra! hc
      have : (W-e.den k)*(W+e.den k) < 0 := mul_neg_of_neg_of_pos hc (by linarith)
      rw [h₁] at this
      nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg r)]
    have h₃ : (W-e.den k)*(e.U k^2/8) ≤ e.U k^2 := by
      calc
        _ ≤ (W-e.den k)*(W+e.den k) := mul_le_mul_of_nonneg_left (by linarith) h₂
        _ = t^2*r^2 := h₁
        _ ≤ 1*e.U k^2 := mul_le_mul ht (pow_le_pow_left₀ (by linarith) hrU 2) (sq_nonneg _) (by norm_num)
        _ = _ := one_mul _
    have h₄ : W-e.den k ≤ 8 := by
      have hU₂ : 0 < e.U k^2 := by positivity
      by_contra! hc
      nlinarith
    have h₅ : 2-e.realScalar k = -(2*(W-e.den k)/e.den k) := by
      change 2-2*W/e.den k = _
      field_simp; ring
    rw [h₅,abs_neg,abs_of_nonneg (by positivity),div_le_iff₀ hD]
    have h₆ : e.U k ≤ e.U k^2 := by nlinarith
    calc
      2*(W-e.den k) ≤ 16 := by linarith
      _ = 128*(e.U k)⁻¹*(e.U k/8) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₁ := near_vanish hs hA
  have h₂ := (h.right e.spin_tame).scalar e.even_norm
  have h₃ := h₁.add h₂
  have e₁ : A * ((e.gate-1) * star (e.gate-1)) = (fun k => ((2-e.realScalar k:ℝ):ℂ) • A k) +
      (fun k => e.evenScalar k • (A*e.spin*e.spin) k) := by
    funext k
    have hu : e.gate k * (e.gate k)ᴴ = 1 := (e.G k).unit_right
    change A k * ((e.gate k - 1) * (e.gate k - 1)ᴴ) = ((2-e.realScalar k:ℝ):ℂ) • A k +
      e.evenScalar k • (A k * e.spin k * e.spin k)
    have h₄ : (e.gate k - 1) * (e.gate k - 1)ᴴ = (2:ℂ) • 1 - (e.gate k + (e.gate k)ᴴ) := by
      rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,hu,Matrix.mul_one,
        Matrix.one_mul,two_smul]
      abel
    rw [h₄,gate_real,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_assoc]
    push_cast
    module
  have e₂ : (0:Matrices e.Space) + (fun k => e.evenScalar k • ((0:Matrices e.Space)*e.spin) k) = 0 := by
    funext k
    change 0 + e.evenScalar k • ((0:Matrix (e.Space k) (e.Space k) ℂ) * e.spin k) = 0
    rw [Matrix.zero_mul,smul_zero,add_zero]
  rw [e₂] at h₃
  rw [e₁]
  exact h₃

/-- The gate at the next integer shift of the rapidity. -/
def nextGate (k : ℕ) : Gate (ι (e.i k) × ι (e.i k)) d :=
  boxGate (R (e.i k)) (e.inside k) ((e.z k).re+1)

/-- The change of the gate with the rapidity, in units of the scale. -/
def frequency (k : ℕ) : ℝ := (2*(e.z k).re+1)/e.U k
def drift : Matrices e.Space := fun k => (e.frequency k:ℂ) • 1 + Complex.I • e.spin k

lemma drift_norm (k : ℕ) : ‖e.drift k‖ ≤ 5 := by
  have hU := e.U_one k
  have hu : |(e.z k).re| ≤ e.U k := by unfold U; linarith [positive_width (e.i k)]
  have h : |e.frequency k| ≤ 3 := by
    rw [frequency,abs_div,abs_of_pos (by linarith : 0 < e.U k),div_le_iff₀ (by linarith)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_two,abs_one]; linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_one,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  linarith [e.spin_norm k]

/-- The numerators at two consecutive integer shifts. -/
lemma next_numerator (k : ℕ) : (boxDen (e.i k) (e.z k) ((e.z k).re+1):ℂ) • (e.nextGate k).R =
    (e.den k:ℂ) • (e.G k).R + (e.U k:ℂ) • e.drift k := by
  have h := numerator_shift (R (e.i k)).totalSpin (boxEdge (R (e.i k)) (e.z k))
    (halfWidth ((e.i k).1.val+1) ((e.i k).2+1)) (e.z k).re (2*(e.z k).im) (-1)
  rw [sub_neg_eq_add,box_numerator _ (e.inside k),box_numerator _ (e.inside k)] at h
  have hU : (e.U k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [e.U_one k])
  have hd : (e.U k:ℂ) • e.drift k = -(slope (R (e.i k)).totalSpin (e.z k).re) + 1 := by
    rw [drift,smul_add,smul_smul,smul_smul,frequency,spin,smul_smul,slope,Complex.ofReal_div,
      mul_div_cancel₀ _ hU,mul_assoc,mul_comm Complex.I,← mul_assoc,mul_inv_cancel₀ hU,one_mul]
    push_cast
    module
  rw [hd]
  refine h.trans ?_
  push_cast
  change (e.den k:ℂ) • (e.G k).R + _ + _ = _
  module

/-- A difference of consecutive transported matrices. -/
def V (j k : ℕ) : Mat (ι (e.i k) × ι (e.i k)) := e.Y (j+1) k - e.Y (j+2) k

/-- The first change of the transport with the rapidity. -/
def W (j k : ℕ) : Mat (ι (e.i k) × ι (e.i k)) :=
  ((e.den k/e.U k:ℝ):ℂ) • (transport (e.nextGate k) (e.V j k) - transport (e.G k) (e.V j k))

lemma V_charged (j k : ℕ) : e.V j k ∈ Charged (HalfLine.spins (R (e.i k)).chargeTensor) (e.Q k) :=
  Submodule.sub_mem _ (e.Y_charged _ k) (e.Y_charged _ k)

lemma V_two (j k : ℕ) : normalizedHS (e.V j k) ≤ 2 := by
  refine (hs_sub _ _).trans ?_
  linarith [e.Y_one (j+1) k,e.Y_one (j+2) k]

lemma W_charged (j k : ℕ) : e.W j k ∈ Charged (HalfLine.spins (R (e.i k)).chargeTensor) (e.Q k) := by
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
  · exact transport_charged (spin_commute (R (e.i k)) (Nat.succ_pos _) (height_lt _) (Nat.succ_pos _)
      ((e.z k).re+1) (2*(e.z k).im) (twice_lt (e.inside k)).le) (e.V_charged j k)
  · exact transport_charged (spin_commute (R (e.i k)) (Nat.succ_pos _) (height_lt _) (Nat.succ_pos _)
      (e.z k).re (2*(e.z k).im) (twice_lt (e.inside k)).le) (e.V_charged j k)

/-- The comparison of the two gates, applied to one difference. -/
lemma compare (j k : ℕ) :
    let a := auxHom _ (Fin d) (e.V j k)
    let a₁ := auxHom _ (Fin d) (transport (e.nextGate k) (e.V j k))
    let a₀ := auxHom _ (Fin d) (transport (e.G k) (e.V j k))
    (e.U k:ℂ) • ((a - a₁) * e.drift k - auxHom _ (Fin d) (e.W j k) * (e.G k).R) =
      (boxDen (e.i k) (e.z k) ((e.z k).re+1):ℂ) • ((e.nextGate k).R * a - a₁ * (e.nextGate k).R) -
        (e.den k:ℂ) • ((e.G k).R * a - a₀ * (e.G k).R) +
          (e.U k:ℂ) • (Complex.I • (a * e.spin k - e.spin k * a)) := by
  intro a a₁ a₀
  have hU : (e.U k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [e.U_one k])
  have h₁ : (boxDen (e.i k) (e.z k) ((e.z k).re+1):ℂ) • ((e.nextGate k).R * a - a₁ * (e.nextGate k).R) =
      ((e.den k:ℂ) • (e.G k).R + (e.U k:ℂ) • e.drift k) * a -
        a₁ * ((e.den k:ℂ) • (e.G k).R + (e.U k:ℂ) • e.drift k) := by
    rw [← next_numerator,smul_sub,Matrix.smul_mul,Matrix.mul_smul]
  have h₂ : (e.U k:ℂ) • (auxHom _ (Fin d) (e.W j k) * (e.G k).R) =
      (e.den k:ℂ) • ((a₁ - a₀) * (e.G k).R) := by
    rw [W,map_smul,map_sub,Matrix.smul_mul,smul_smul,Complex.ofReal_div,mul_div_cancel₀ _ hU]
  have h₃ : e.drift k * a = a * e.drift k - Complex.I • (a * e.spin k - e.spin k * a) := by
    rw [drift]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,smul_sub]
    abel
  rw [smul_sub,h₂,h₁,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,h₃,Matrix.sub_mul,Matrix.sub_mul]
  module

/-- The first change of the transport is determined by the difference itself. -/
lemma change (hd : 0 < d-1) (j : ℕ) :
    Near ((fun k => auxHom _ (Fin d) (e.V j k - transport (e.nextGate k) (e.V j k)) : Matrices e.Space) *
      e.drift) ((fun k => auxHom _ (Fin d) (e.W j k) : Matrices e.Space) * e.gate) ∧
    ∃ C, ∀ k, normalizedHS (e.W j k) ≤ C := by
  obtain ⟨K,hK,h⟩ := e.defects hd
  have hst := (e.still hd (e.V_charged j) (e.V_two j)).bound
  let q (k : ℕ) : ℝ := normalizedHS (auxHom _ (Fin d) (e.V j k) * e.spin k -
    e.spin k * auxHom _ (Fin d) (e.V j k))
  have hq : Tendsto q atTop (𝓝 0) := hst
  let f (k : ℕ) : ℝ := 40*K^(j+3)*(e.U k*e.ε k) + q k
  have hf : Tendsto f atTop (𝓝 0) := by
    have := (e.Uε_zero.const_mul (40*K^(j+3))).add hq
    rwa [mul_zero,add_zero] at this
  have hb (k : ℕ) : normalizedHS (auxHom _ (Fin d) (e.V j k - transport (e.nextGate k) (e.V j k)) *
      e.drift k - auxHom _ (Fin d) (e.W j k) * (e.G k).R) ≤ f k := by
    have hU := e.U_one k
    have hU₀ : 0 < e.U k := by linarith
    have hη : normalizedHS (HalfLine.defect (pairCell hS D m (e.M k)) (e.V j k)) ≤ 2*K^(j+2)*e.ε k := by
      have hdef : HalfLine.defect (pairCell hS D m (e.M k)) (e.V j k) =
          HalfLine.defect (pairCell hS D m (e.M k)) (e.Y (j+1) k) -
            HalfLine.defect (pairCell hS D m (e.M k)) (e.Y (j+2) k) := by
        unfold HalfLine.defect V
        rw [map_sub,Matrix.mul_sub,Matrix.sub_mul]; abel
      rw [hdef]
      have p₁ : K^(j+1)*e.ε k ≤ K^(j+2)*e.ε k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) (e.ε_nonneg k)
      refine (hs_sub _ _).trans ?_
      linarith [(h (j+1) k).1,(h (j+2) k).1]
    have g₁ : normalizedHS ((e.nextGate k).R * auxHom _ (Fin d) (e.V j k) -
        auxHom _ (Fin d) (transport (e.nextGate k) (e.V j k)) * (e.nextGate k).R) ≤ K*(2*K^(j+2)*e.ε k) :=
      (gate_pass _ _).trans (((h j k).2 (e.V j k) 1 (by simp)).trans
        (mul_le_mul_of_nonneg_left hη (by linarith)))
    have g₀ : normalizedHS ((e.G k).R * auxHom _ (Fin d) (e.V j k) -
        auxHom _ (Fin d) (transport (e.G k) (e.V j k)) * (e.G k).R) ≤ K*(2*K^(j+2)*e.ε k) := by
      have := (h j k).2 (e.V j k) 0 (by simp)
      rw [add_zero] at this
      exact (gate_pass _ _).trans (this.trans (mul_le_mul_of_nonneg_left hη (by linarith)))
    have d₁ : boxDen (e.i k) (e.z k) ((e.z k).re+1) ≤ 16*e.U k^2 := by
      have := pairDen_shift (positive_width (e.i k)) (twice_lt (e.inside k)).le (e.z k).re (-1)
      rw [sub_neg_eq_add,abs_neg,abs_one] at this
      refine this.trans (le_of_eq ?_)
      unfold U; ring
    have d₀ : e.den k ≤ 4*e.U k^2 := by
      have := pairDen_shift (positive_width (e.i k)) (twice_lt (e.inside k)).le (e.z k).re 0
      rw [sub_zero,abs_zero] at this
      refine this.trans (le_of_eq ?_)
      unfold U; ring
    have dp₁ : 0 < boxDen (e.i k) (e.z k) ((e.z k).re+1) := boxDen_pos (e.inside k) _
    have dp₀ := e.den_pos k
    have hc := congrArg normalizedHS (e.compare j k)
    rw [← map_sub,hs_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU₀] at hc
    refine le_of_mul_le_mul_left ?_ hU₀
    rw [hc]
    refine (normalizedHS_add_le _ _).trans ?_
    have t₁ := hs_sub ((boxDen (e.i k) (e.z k) ((e.z k).re+1):ℂ) • ((e.nextGate k).R *
      auxHom _ (Fin d) (e.V j k) - auxHom _ (Fin d) (transport (e.nextGate k) (e.V j k)) * (e.nextGate k).R))
        ((e.den k:ℂ) • ((e.G k).R * auxHom _ (Fin d) (e.V j k) -
          auxHom _ (Fin d) (transport (e.G k) (e.V j k)) * (e.G k).R))
    rw [hs_smul,hs_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos dp₁,abs_of_pos dp₀] at t₁
    rw [hs_smul,hs_smul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,abs_of_pos hU₀,one_mul]
    have hη₀ : 0 ≤ K*(2*K^(j+2)*e.ε k) := by
      have := e.ε_nonneg k; positivity
    have t₂ := mul_le_mul d₁ g₁ (normalizedHS_nonneg _) (by positivity)
    have t₃ := mul_le_mul d₀ g₀ (normalizedHS_nonneg _) (by positivity)
    have e₁ : e.U k*f k = 20*e.U k^2*(K*(2*K^(j+2)*e.ε k)) + e.U k*q k := by
      unfold f
      rw [show j+3 = (j+2)+1 by omega,_root_.pow_succ]; ring
    rw [e₁]
    change _ + e.U k*q k ≤ _
    linarith
  refine ⟨near_of_le hf hb,4*5+(40*K^(j+3)+8),fun k => ?_⟩
  have h₁ : normalizedHS (e.W j k) = normalizedHS (auxHom _ (Fin d) (e.W j k) * (e.G k).R * (e.G k).Rᴴ) := by
    rw [Matrix.mul_assoc,(e.G k).unit_right,Matrix.mul_one,hs_aux]
  rw [h₁]
  refine (hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _)
    (gate_norm (opposite (e.G k)))).trans ?_)
  set P := auxHom _ (Fin d) (e.V j k - transport (e.nextGate k) (e.V j k)) * e.drift k with hP
  have h₂ : auxHom _ (Fin d) (e.W j k) * (e.G k).R = P - (P - auxHom _ (Fin d) (e.W j k) * (e.G k).R) := by abel
  rw [h₂]
  refine (hs_sub _ _).trans (add_le_add ?_ ((hb k).trans ?_))
  · refine (hs_mul_right _ _).trans (mul_le_mul ?_ (e.drift_norm k) (norm_nonneg _) (by norm_num))
    rw [hs_aux]
    refine (hs_sub _ _).trans ?_
    linarith [e.V_two j k,(transport_small (e.nextGate k) (e.V j k)).trans (e.V_two j k)]
  · have q₁ : q k ≤ 8 := by
      have b₁ := (hs_mul_right (auxHom _ (Fin d) (e.V j k)) (e.spin k)).trans
        (mul_le_mul ((hs_aux _).trans_le (e.V_two j k)) (e.spin_norm k) (norm_nonneg _) (by norm_num))
      have b₂ := (hs_mul_left (e.spin k) (auxHom _ (Fin d) (e.V j k))).trans
        (mul_le_mul (e.spin_norm k) ((hs_aux _).trans_le (e.V_two j k)) (normalizedHS_nonneg _) (by norm_num))
      exact (hs_sub _ _).trans (by linarith)
    have q₂ : 40*K^(j+3)*(e.U k*e.ε k) ≤ 40*K^(j+3) := mul_le_of_le_one_right (by positivity) (e.Uε_one k)
    unfold f; linarith

/-- The third differences of the transported matrices tend to zero. -/
theorem third (hd : 0 < d-1) (j : ℕ) :
    Near (step (step e.F) (j+2)) (step (step e.F) (j+1)) := by
  obtain ⟨hn,C,hC⟩ := e.change hd j
  let E : Matrices e.Space := fun k => auxHom _ (Fin d) (e.W j k)
  have hEl : Limited E := ⟨C,fun k => (hs_aux _).trans_le (hC k)⟩
  have hω : Tame e.drift := ⟨5,e.drift_norm⟩
  have hF (j k : ℕ) : normalizedHS (e.F j k) ≤ 1 := (hs_aux _).trans_le (e.Y_one j k)
  have hX : Limited (step (step e.F) (j+1)) := by
    have hl (j : ℕ) : Limited (e.F j) := ⟨1,hF j⟩
    exact ((hl _).sub (hl _)).sub ((hl _).sub (hl _))
  have hc : Tendsto (fun k => ‖((e.U k/e.den k:ℝ):ℂ)‖) atTop (𝓝 0) := by
    refine squeeze_zero (g:=fun k => 8*(e.U k)⁻¹) (fun k => norm_nonneg _) (fun k => ?_)
      (by simpa using (e.U_zero hd).const_mul 8)
    have hU : 0 < e.U k := by linarith [e.U_one k]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hU (e.den_pos k))]
    calc
      _ = (e.U k^2/e.den k)*(e.U k)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (e.ratio_small k) (inv_nonneg.mpr hU.le)
  have hEΩ : Limited (E*e.drift) := by
    refine ⟨C*5,fun k => (hs_mul_right _ _).trans (mul_le_mul ((hs_aux _).trans_le (hC k))
      (e.drift_norm k) (norm_nonneg _) ((normalizedHS_nonneg _).trans (hC k)))⟩
  have hE : Near (step (step e.F) (j+1) * e.drift) (E*e.gate) := by
    have h₁ := hn.add (near_vanish hc hEΩ)
    rw [add_zero] at h₁
    refine (Near.of_eq ?_).trans h₁
    funext k
    have hU : (e.U k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [e.U_one k])
    have hD : (e.den k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (e.den_pos k).ne'
    have h₂ : step (step e.F) (j+1) k = auxHom _ (Fin d) (e.V j k - transport (e.G k) (e.V j k)) := by
      have : transport (e.G k) (e.V j k) = e.Y (j+2) k - e.Y (j+3) k := by
        rw [V,map_sub,← Y_succ,← Y_succ]
      rw [this,V,map_sub,map_sub,map_sub]
      rfl
    have h₃ : ((e.U k/e.den k:ℝ):ℂ) • e.W j k =
        transport (e.nextGate k) (e.V j k) - transport (e.G k) (e.V j k) := by
      rw [W,smul_smul]
      push_cast
      rw [show (e.U k:ℂ)/e.den k*(e.den k/e.U k) = 1 by field_simp,one_smul]
    change step (step e.F) (j+1) k * e.drift k = auxHom _ (Fin d) (e.V j k -
      transport (e.nextGate k) (e.V j k)) * e.drift k + ((e.U k/e.den k:ℝ):ℂ) •
        (auxHom _ (Fin d) (e.W j k) * e.drift k)
    rw [h₂,← Matrix.smul_mul,← map_smul,h₃,← Matrix.add_mul,← map_add]
    congr 2
    abel
  exact (e.moving hd).steady (E:=E) (Ω:=e.drift) (ω:=e.frequency) j (funext e.spin_star) (fun _ => rfl) hω hE
    (e.still hd (e.W_charged j) hC) rfl (fun A hA h => e.unit_small hd hA h) hX hEl

lemma Y_step (j k : ℕ) : normalizedHS (e.Y j k - e.Y (j+1) k) ≤ normalizedHS (e.Y 0 k - e.Y 1 k) := by
  have : e.Y j k - e.Y (j+1) k = (transport (e.G k) ^ j) (e.Y 0 k - e.Y 1 k) := by
    rw [Y_succ e 0 k,map_sub]
    change _ = (transport (e.G k) ^ j) (e.X k) - (transport (e.G k) ^ j) (transport (e.G k) (e.X k))
    rw [← mul_apply_eq_comp,← _root_.pow_succ]
    rfl
  rw [this]
  exact transport_iterate _ j _

lemma Y_far (j k : ℕ) : normalizedHS (e.Y 0 k - e.Y j k) ≤ j * normalizedHS (e.Y 0 k - e.Y 1 k) := by
  induction j with
  | zero =>
    have h₀ : normalizedHS (0 : Mat (ι (e.i k) × ι (e.i k))) = 0 := by
      have := hs_smul 0 (0 : Mat (ι (e.i k) × ι (e.i k)))
      rwa [zero_smul,norm_zero,zero_mul] at this
    rw [sub_self,h₀,Nat.cast_zero,zero_mul]
  | succ j ih =>
    have : e.Y 0 k - e.Y (j+1) k = (e.Y 0 k - e.Y j k) + (e.Y j k - e.Y (j+1) k) := by abel
    rw [this]
    refine (normalizedHS_add_le _ _).trans ((add_le_add ih (e.Y_step j k)).trans (le_of_eq ?_))
    push_cast; ring

include e in
/-- There is no sequence of pairs whose gap closes faster than the inverse scale. -/
theorem impossible (hd : 0 < d-1) : False := by
  obtain ⟨N,C,U₀,hN,hC,hr⟩ := cell_return hS hd D m
  obtain ⟨K,hK,hdef⟩ := e.defects hd
  have hi := e.U_zero hd
  let y (k : ℕ) := normalizedHS (e.Y 0 k - e.Y 1 k)
  have hret (k : ℕ) (hU₀ : U₀ ≤ e.U k) :
      normalizedHS (e.Y N k - e.Y 0 k) ≤ C*(e.ε k + (e.U k)⁻¹^2 + y k*(e.U k)⁻¹) := by
    have h := hr (R (e.i k)) (e.inside k) (e.upper k) (e.M k) (e.root k) (e.Q k) (e.X k) (e.charge k)
      (e.charged k) hU₀
    rw [e.size k] at h
    refine h.trans (le_of_eq ?_)
    rw [inv_pow,← one_div,← div_eq_mul_inv]
    rfl
  -- the sequence is periodic
  have hp (j : ℕ) : Near (e.F (j+N)) (e.F j) := by
    let f (k : ℕ) : ℝ := C*(e.ε k + (e.U k)⁻¹^2 + 2*(e.U k)⁻¹) + 2*|U₀| *(e.U k)⁻¹
    have hf : Tendsto f atTop (𝓝 0) := by
      have := (((e.ε_zero.add (hi.pow 2)).add (hi.const_mul 2)).const_mul C).add (hi.const_mul (2 * |U₀|))
      simpa [f] using this
    refine near_of_le hf fun k => ?_
    have hU : 0 < e.U k := by linarith [e.U_one k]
    have hUi : 0 < (e.U k)⁻¹ := inv_pos.mpr hU
    have h₁ : e.F (j+N) k - e.F j k = auxHom _ (Fin d) ((transport (e.G k) ^ j) (e.Y N k - e.Y 0 k)) := by
      have : (transport (e.G k) ^ j) (e.Y N k - e.Y 0 k) = e.Y (j+N) k - e.Y j k := by
        rw [map_sub]
        change (transport (e.G k) ^ j) ((transport (e.G k) ^ N) (e.X k)) - _ = _
        rw [← mul_apply_eq_comp,← pow_add]
        rfl
      rw [this,map_sub]
      rfl
    rw [h₁,hs_aux]
    refine (transport_iterate _ j _).trans ?_
    have hε := e.ε_nonneg k
    have hy₂ : y k ≤ 2 := (hs_sub _ _).trans (by linarith [e.Y_one 0 k,e.Y_one 1 k])
    by_cases hU₀ : U₀ ≤ e.U k
    · refine (hret k hU₀).trans ?_
      have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hy₂ hUi.le)
        (e.ε k + (e.U k)⁻¹^2)) hC
      have h₃ : 0 ≤ 2*|U₀| *(e.U k)⁻¹ := by positivity
      unfold f; linarith
    · have h₂ : 1 ≤ |U₀| *(e.U k)⁻¹ := by
        rw [← div_eq_mul_inv,one_le_div hU]
        exact (le_of_not_ge hU₀).trans (le_abs_self _)
      have h₃ : 0 ≤ C*(e.ε k + (e.U k)⁻¹^2 + 2*(e.U k)⁻¹) := by positivity
      refine (hs_sub _ _).trans ?_
      unfold f
      linarith [e.Y_one N k,e.Y_one 0 k]
  -- hence the transport does not change the matrix in the limit
  have hy : Tendsto y atTop (𝓝 0) := by
    have h := (periodic_steady hN hp (e.third hd)).bound
    refine h.congr fun k => ?_
    have : step e.F 0 k - (0:Matrices e.Space) k = auxHom _ (Fin d) (e.Y 0 k - e.Y 1 k) := by
      rw [map_sub]
      exact sub_zero _
    rw [this,hs_aux]
  -- the gap at one fundamental site
  let g (k : ℕ) : ℝ := 36*(N*K^(N+1)*(e.U k*e.ε k) + C*(e.U k*e.ε k + (e.U k)⁻¹ + y k)) + N*N*y k
  have hg : Tendsto g atTop (𝓝 0) := by
    have := (((e.Uε_zero.const_mul (N*K^(N+1))).add
      (((e.Uε_zero.add hi).add hy).const_mul C)).const_mul 36).add (hy.const_mul ((N:ℝ)*N))
    simpa using this
  have hbig : ∀ᶠ k in atTop, U₀ ≤ e.U k := by
    have h₁ : ∀ᶠ k in atTop, (e.U k)⁻¹ < (|U₀|+1)⁻¹ := hi.eventually_lt_const (by positivity)
    filter_upwards [h₁] with k hk
    have := (inv_lt_inv₀ (by linarith [e.U_one k]) (by positivity)).mp hk
    linarith [le_abs_self U₀]
  obtain ⟨k,hk₁,hk₂⟩ := (hbig.and (hg.eventually_lt_const (show (0:ℝ) < 1 by norm_num))).exists
  have hU : 0 < e.U k := by linarith [e.U_one k]
  let T := ∑ j ∈ range N, e.Y j k
  have hT : T ∈ Charged (HalfLine.spins (R (e.i k)).chargeTensor) (e.Q k) :=
    Submodule.sum_mem _ fun j _ => e.Y_charged j k
  have hgap : normalizedHS T ≤ 36*e.U k*normalizedHS (HalfLine.defect (e.G k) T) :=
    adjoint_gap_iff.mp (HalfLine.adjoint_gap_paired (R (e.i k)) (Nat.succ_pos _) (height_lt _)
      (Nat.succ_pos _) (e.z k).re (2*(e.z k).im) (twice_lt (e.inside k)).le) (e.Q k) (e.charge k) T hT
  have hsum (F : ℕ → PairM (ι (e.i k) × ι (e.i k)) (Fin d)) (c : ℝ) (n : ℕ)
      (h : ∀ j < n, normalizedHS (F j) ≤ c) : normalizedHS (∑ j ∈ range n, F j) ≤ n*c := by
    induction n with
    | zero =>
      have h₀ : normalizedHS (0 : PairM (ι (e.i k) × ι (e.i k)) (Fin d)) = 0 := by
        have := hs_smul 0 (0 : PairM (ι (e.i k) × ι (e.i k)) (Fin d))
        rwa [zero_smul,norm_zero,zero_mul] at this
      rw [sum_range_zero,h₀,Nat.cast_zero,zero_mul]
    | succ n ih =>
      rw [sum_range_succ]
      refine (normalizedHS_add_le _ _).trans ((add_le_add (ih fun j hj => h j (by omega))
        (h n (by omega))).trans (le_of_eq ?_))
      push_cast; ring
  have hdT : normalizedHS (HalfLine.defect (e.G k) T) ≤
      N*(K^(N+1)*e.ε k) + normalizedHS (e.Y N k - e.Y 0 k) := by
    rw [defect_order]
    have h₁ : (e.G k).R * auxHom _ (Fin d) T - auxHom _ (Fin d) T * (e.G k).R =
        (∑ j ∈ range N, ((e.G k).R * auxHom _ (Fin d) (e.Y j k) - auxHom _ (Fin d) (e.Y (j+1) k) * (e.G k).R)) +
          auxHom _ (Fin d) (e.Y N k - e.Y 0 k) * (e.G k).R := by
      rw [← sum_range_sub (fun j => e.Y j k) N,map_sum,map_sum,mul_sum,sum_mul,sum_mul,← sum_sub_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [map_sub,Matrix.sub_mul]; abel
    rw [h₁]
    refine (normalizedHS_add_le _ _).trans (add_le_add (hsum _ _ N fun j hj => ?_) ?_)
    · rw [Y_succ]
      have h₂ := (hdef j k).2 (e.Y j k) 0 (by simp)
      rw [add_zero] at h₂
      refine (gate_pass (e.G k) _).trans (h₂.trans ((mul_le_mul_of_nonneg_left (hdef j k).1
        (by linarith)).trans ?_))
      rw [← mul_assoc,← _root_.pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) (e.ε_nonneg k)
    · refine (hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _)
        (gate_norm _)).trans (hs_aux _).le)
  have hlow : (N:ℝ) ≤ normalizedHS T + N*(N*y k) := by
    have h₁ : auxHom _ (Fin d) ((N:ℂ) • e.Y 0 k) = auxHom _ (Fin d) T +
        ∑ j ∈ range N, auxHom _ (Fin d) (e.Y 0 k - e.Y j k) := by
      rw [← map_sum,← map_add,sum_sub_distrib,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℂ]
      congr 1
      abel
    have h₂ : normalizedHS (auxHom _ (Fin d) ((N:ℂ) • e.Y 0 k) : PairM _ (Fin d)) = N := by
      rw [hs_aux,hs_smul,Complex.norm_natCast]
      have : normalizedHS (e.Y 0 k) = 1 := e.size k
      rw [this,mul_one]
    have hy₀ : 0 ≤ y k := normalizedHS_nonneg _
    refine (h₂.symm.trans (congrArg normalizedHS h₁)).le.trans ?_
    refine (normalizedHS_add_le _ _).trans (add_le_add (hs_aux _).le (hsum _ _ N fun j hj => ?_))
    rw [hs_aux]
    refine (e.Y_far j k).trans (mul_le_mul_of_nonneg_right ?_ hy₀)
    exact_mod_cast hj.le
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ := mul_le_mul_of_nonneg_left (hdT.trans (add_le_add_right (hret k hk₁) _))
    (by positivity : 0 ≤ 36*e.U k)
  have h₂ : 36*e.U k*(N*(K^(N+1)*e.ε k) + C*(e.ε k + (e.U k)⁻¹^2 + y k*(e.U k)⁻¹)) + N*(N*y k) = g k := by
    unfold g
    field_simp
  linarith

end Escape

/-- The gap of a pair of rows for the spins of the pair, on a cell of any length. -/
theorem pair_gap_spins (hd : 0 < d-1) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (i : RowIndex d) (z : ℂ), z ∈ strip → 0 ≤ z.im →
    ∀ (L L' : Mat (ι i × ι i)) (M : Metric (rectangleRow hS D (R i)) (rectangleRow hS D (R i))
      z (conj z) L L'), L = pairLeft (R i) z → HalfLine.AdjointGap (pairCell hS D m M)
        (HalfLine.spins (R i).chargeTensor) (K * (halfWidth (i.1.val+1) (i.2+1) + |z.re|)) := by
  by_contra! hcon
  have h (k : ℕ) := hcon ((k:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  choose i z hz h₀ L L' M hl hg using h
  have hx (k : ℕ) : ∃ Q ∈ Submodule.span ℂ (Set.range (HalfLine.spins (R (i k)).chargeTensor)),
      ∃ X ∈ Charged (HalfLine.spins (R (i k)).chargeTensor) Q, normalizedHS X = 1 ∧
        ((k:ℝ)+1) * ((halfWidth ((i k).1.val+1) ((i k).2+1) + |(z k).re|) *
          normalizedHS (HalfLine.defect (pairCell hS D m (M k)) X)) ≤ 1 := by
    have h := hg k
    rw [adjoint_gap_iff] at h
    push Not at h
    obtain ⟨Q,hQ,X,hX,hlt⟩ := h
    have hU : 0 < halfWidth ((i k).1.val+1) ((i k).2+1) + |(z k).re| := by
      linarith [positive_width (i k),abs_nonneg (z k).re]
    have hp : 0 < normalizedHS X := lt_of_le_of_lt (mul_nonneg (by positivity) (normalizedHS_nonneg _)) hlt
    refine ⟨Q,hQ,((normalizedHS X)⁻¹:ℂ) • X,Submodule.smul_mem _ _ hX,?_,?_⟩
    · rw [hs_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
    · have hd : HalfLine.defect (pairCell hS D m (M k)) (((normalizedHS X)⁻¹:ℂ) • X) =
          ((normalizedHS X)⁻¹:ℂ) • HalfLine.defect (pairCell hS D m (M k)) X := by
        unfold HalfLine.defect
        rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
      rw [hd,hs_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      calc
        _ = (normalizedHS X)⁻¹ * (((k:ℝ)+1) * (halfWidth ((i k).1.val+1) ((i k).2+1) + |(z k).re|) *
            normalizedHS (HalfLine.defect (pairCell hS D m (M k)) X)) := by ring
        _ ≤ (normalizedHS X)⁻¹ * normalizedHS X :=
          mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hp.le)
        _ = 1 := inv_mul_cancel₀ hp.ne'
  choose Q hQ X hX hs hb using hx
  let e : Escape hS D R m := ⟨i,z,hz,h₀,L,L',M,hl,Q,X,hQ,hX,hs,hb⟩
  exact e.impossible hd

/-- The gap of a pair of rows over every rectangular spin, on a cell of any length. -/
theorem pair_gap (hd : 0 < d-1) : PairGap hS D R m := by
  obtain ⟨K,hK,h⟩ := pair_gap_spins hS D R m hd
  have hd₀ : (0:ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨K*(1+d),by nlinarith,fun i z hz h₀ L L' M hl => ?_⟩
  refine HalfLine.OddCell.gap_increase ((h i z hz h₀ L L' M hl).change (charge_span hS (R i))) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (HalfLine.OddCell.width_radius i z.re) (by linarith)

end Kpz.ThermalPressure.Kernel
