import Kpz.ThermalPressure.GapSwap
import Kpz.ThermalPressure.GapCubic
import Kpz.ThermalPressure.GapClass

/-!
# A pair of rows at shifted rapidities

Let a register matrix almost commute with a pair of rows on one cell of a
rectangular spin. We conjugate it by the gate of the same pair on a
fundamental site, with a shifted real rapidity. Up to an error of the same
size, the result does not depend on the state of this site, and it almost
commutes with the original pair as well. The errors are uniform in the width
of the registers and in the rapidity.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open Kpz.ThermalCurrent.Laurent (Swaps)
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Polynomial
variable {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The gate of a pair on a fundamental site without its denominator. -/
def numerator (Z H : PairM α (Fin k)) (r x t : ℝ) : PairM α (Fin k) :=
  fusionEven Z r x t + fusionOdd Z H x

/-- The change of the numerator to first order in the rapidity. -/
def slope (Z : PairM α (Fin k)) (u : ℝ) : PairM α (Fin k) := (-(2*u:ℂ)) • 1 - Complex.I • Z

omit [Fintype α] in
lemma numerator_shift [Fintype α] (Z H : PairM α (Fin k)) (r u t v : ℝ) :
    numerator Z H r (u-v) t = numerator Z H r u t + (v:ℂ) • slope Z u + ((v:ℂ)^2) • 1 := by
  unfold numerator slope fusionEven fusionOdd
  push_cast
  module

/-- The coefficients of the traceless part of the conjugated matrix, as a polynomial in the shift. -/
def coefficients (A B : PairM α (Fin k)) (X : Mat α) : Fin 4 → PairM α (Fin k) :=
  ![offset (A * auxHom α (Fin k) X * Aᴴ),
    offset (B * auxHom α (Fin k) X * Aᴴ + A * auxHom α (Fin k) X * Bᴴ),
    offset (A * auxHom α (Fin k) X + auxHom α (Fin k) X * Aᴴ + B * auxHom α (Fin k) X * Bᴴ),
    offset (B * auxHom α (Fin k) X + auxHom α (Fin k) X * Bᴴ)]

lemma cubic_coefficients [NeZero k] (A B : PairM α (Fin k)) (X : Mat α) (v : ℝ) :
    offset ((A + (v:ℂ) • B + ((v:ℂ)^2) • 1) * auxHom α (Fin k) X * (A + (v:ℂ) • B + ((v:ℂ)^2) • 1)ᴴ) =
      cubic (coefficients A B X) v := by
  set Y := auxHom α (Fin k) X with hY
  have h₀ : offset Y = 0 := offset_aux X
  have h : (A + (v:ℂ) • B + ((v:ℂ)^2) • 1) * Y * (A + (v:ℂ) • B + ((v:ℂ)^2) • 1)ᴴ =
      A*Y*Aᴴ + (v:ℂ) • (B*Y*Aᴴ + A*Y*Bᴴ) + ((v:ℂ)^2) • (A*Y + Y*Aᴴ + B*Y*Bᴴ) +
        ((v:ℂ)^3) • (B*Y + Y*Bᴴ) + ((v:ℂ)^4) • Y := by
    rw [conjTranspose_add,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,conjTranspose_one,
      star_pow,Complex.star_def,Complex.conj_ofReal]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,smul_add,smul_smul]
    module
  rw [h,offset_add,offset_add,offset_add,offset_add,offset_smul,offset_smul,offset_smul,offset_smul,
    h₀,smul_zero,add_zero]
  rfl

/-- The leading coefficient is the commutator with the hermitian matrix. -/
lemma coefficient_commutator [NeZero k] {Z : PairM α (Fin k)} (hZ : Zᴴ = Z) {c : ℂ} (hc : trR Z = c • 1)
    (A : PairM α (Fin k)) (u : ℝ) (X : Mat α) :
    coefficients A (slope Z u) X 3 = (-Complex.I) • adM Z (auxHom α (Fin k) X) := by
  change offset (slope Z u * auxHom α (Fin k) X + auxHom α (Fin k) X * (slope Z u)ᴴ) = _
  set Y := auxHom α (Fin k) X with hY
  have h : slope Z u * Y + Y * (slope Z u)ᴴ = (-(4*u:ℂ)) • Y + (-Complex.I) • (Z*Y - Y*Z) := by
    unfold slope
    simp only [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,hZ,Complex.star_def,map_neg,
      map_mul,Complex.conj_ofReal,Complex.conj_I,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,map_ofNat]
    module
  have h₁ : trR (Z*Y) = c • X := by
    have := trace_between 1 X Z
    rwa [map_one,Matrix.one_mul,Matrix.one_mul,hc,Matrix.smul_mul,Matrix.one_mul] at this
  have h₂ : trR (Y*Z) = c • X := by
    have := trace_between X 1 Z
    rwa [map_one,Matrix.mul_one,Matrix.mul_one,hc,Matrix.mul_smul,Matrix.mul_one] at this
  rw [h,offset_add,offset_smul,offset_smul,hY,offset_aux,smul_zero,zero_add,← hY,offset,trR_sub,h₁,h₂,
    sub_self,map_zero,sub_zero,ad_apply]

end Polynomial

section Bounds
variable {r t : ℝ}

lemma pairDen_shift (hr : 1 ≤ r) (ht : |t| ≤ 1) (u x : ℝ) :
    pairDen r (u-x) t ≤ (2*(1+|x|)*(r+|u|))^2 := by
  refine (pairDen_upper hr ht _).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have h₁ := abs_sub u x
  have h₂ : |x| ≤ |x| *(r+|u|) := le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg u])
  nlinarith

lemma pairDen_large (hr : 1 ≤ r) (ht : |t| ≤ 1) (u : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    (r+|u|)^2/8 ≤ pairDen r (u+x) t := by
  refine le_trans ?_ (pairDen_lower r (u+x) t)
  have h₁ : t^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have h₂ : x^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h₃ : |u|^2 = u^2 := sq_abs u
  nlinarith [sq_nonneg (r-|u|),sq_nonneg (2*u+3*x)]

end Bounds

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) (hd : 0 < d-1) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) (m : ℕ) [NeZero m]

omit [NeZero d] in
lemma positive_width (i : RowIndex d) : 1 ≤ halfWidth (i.1.val+1) (i.2+1) :=
  width_ge_one (Nat.succ_pos _) (Nat.succ_pos _)

/-- The gate of a pair on a fundamental site, at any real rapidity. -/
def boxGate {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
    (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ} (hz : z ∈ strip) (u : ℝ) : Gate (ι × ι) d :=
  R.pairedAsGate (Nat.succ_pos _) (height_lt i) (Nat.succ_pos _) u (2*z.im) (twice_lt hz).le

/-- A unitary pair of rows on one cell, as a gate on the two registers. -/
def pairCell {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
    {R : RectangleModule ι d (i.1.val+1) (i.2+1)} {z : ℂ} {L L' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) L L') : Gate (ι × ι) (p^m) :=
  cellGate M.site m

/-- The odd term of the numerator. -/
def boxEdge {ι : Type} [Fintype ι] [DecidableEq ι] {i : RowIndex d}
    (R : RectangleModule ι d (i.1.val+1) (i.2+1)) (z : ℂ) := fusionEdge R.totalSpin R.relativeSpin (2*z.im)

lemma box_numerator {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
    (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ} (hz : z ∈ strip) (u : ℝ) :
    numerator R.totalSpin (boxEdge R z) (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im) =
      (pairDen (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im) : ℂ) • (boxGate R hz u).R := by
  have h : (pairDen (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pairDen_pos (positive_width i) (twice_lt hz).le u).ne'
  change _ = _ • (_⁻¹ • fusionNumerator _ _ _ _ _)
  rw [smul_smul,mul_inv_cancel₀ h,one_smul]
  rfl

lemma box_conj {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
    (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ} (hz : z ∈ strip) (u : ℝ) (X : Mat (ι × ι)) :
    offset (numerator R.totalSpin (boxEdge R z) (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im) *
      auxHom (ι × ι) (Fin d) X *
        (numerator R.totalSpin (boxEdge R z) (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im))ᴴ) =
      ((pairDen (halfWidth (i.1.val+1) (i.2+1)) u (2*z.im) : ℂ)^2) •
        offset ((boxGate R hz u).R * auxHom (ι × ι) (Fin d) X * (boxGate R hz u).Rᴴ) := by
  rw [box_numerator R hz,conjTranspose_smul,Matrix.smul_mul,smul_mul_smul_comm,offset_smul,
    Complex.star_def,Complex.conj_ofReal,← sq]

include hd in
/-- All coefficients of the traceless part are small, uniformly in the registers. -/
theorem coefficients_small : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {i : RowIndex d} (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ} (hz : z ∈ strip)
    (_ : 0 ≤ z.im) {L L' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) L L') (_ : L = pairLeft R z)
    (X : Mat (ι × ι)) (j : Fin 4),
    normalizedHS (coefficients (numerator R.totalSpin (boxEdge R z) (halfWidth (i.1.val+1) (i.2+1))
      z.re (2*z.im)) (slope R.totalSpin z.re) X j) ≤
        K * ((halfWidth (i.1.val+1) (i.2+1) + |z.re|)^4 *
          normalizedHS (HalfLine.defect (pairCell hS D m M) X)) := by
  obtain ⟨x,k,hx,hxi,hki,hs⟩ := probe_nodes hS hd D m
  obtain ⟨K,hK,hc⟩ := cubic_small hx hxi hki
  let T := ∑ i, (2*(1+|x i|))^4
  have hT (i : Fin 3) : (2*(1+|x i|))^4 ≤ T :=
    single_le_sum (f:=fun i => (2*(1+|x i|))^4) (fun j _ => by positivity) (mem_univ i)
  have hT₀ : 0 ≤ T := sum_nonneg fun j _ => by positivity
  refine ⟨K*T,mul_nonneg hK hT₀,fun {ι} _ _ _ {i} R z hz h₀ L L' M hl X j => ?_⟩
  set r := halfWidth (i.1.val+1) (i.2+1)
  have hr : 1 ≤ r := positive_width i
  set V := pairCell hS D m M
  set ε := normalizedHS (HalfLine.defect V X)
  have hε : 0 ≤ ε := normalizedHS_nonneg _
  let N (u : ℝ) := numerator R.totalSpin (boxEdge R z) r u (2*z.im)
  let C : PairM (ι × ι) (Fin d) →ₗ[ℂ] PairM (ι × ι) (Fin d) :=
    { toFun := forward V, map_add' := forward_add V, map_smul' := forward_smul V }
  let q : Seminorm ℂ (PairM (ι × ι) (Fin d)) :=
    Seminorm.of normalizedHS normalizedHS_add_le hs_smul
  have node (v : ℝ) (κ : ℂ) (hv : ∀ B : Mat (Fin d), ntr B = 0 →
      Quadratic.singleton (cellGate (probeGate hS hd D v) m) B = κ • B)
      (hb : (2*(1+|v|))^4 ≤ T) :
      q (C (cubic (coefficients (N z.re) (slope R.totalSpin z.re) X) v) -
        κ • cubic (coefficients (N z.re) (slope R.totalSpin z.re) X) v) ≤ T * ((r+|z.re|)^4*ε) := by
    let G := boxGate R hz (z.re-v)
    have hw : Swaps G.R V.R (cellGate (probeGate hS hd D v) m).R :=
      pair_probe hS hd D R hz h₀ M hl v m
    have he := probe_eigen G.unit_right G.unit_left hw hv X
    have hp := pairDen_pos hr (twice_lt hz).le (z.re-v)
    have h₁ : cubic (coefficients (N z.re) (slope R.totalSpin z.re) X) v =
        ((pairDen r (z.re-v) (2*z.im):ℂ)^2) • offset (G.R * auxHom (ι × ι) (Fin d) X * G.Rᴴ) := by
      rw [← cubic_coefficients,← numerator_shift]
      exact box_conj R hz (z.re-v) X
    rw [h₁]
    change normalizedHS (forward V _ - _) ≤ _
    rw [forward_smul,smul_comm κ,← smul_sub,hs_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp]
    have h₂ := pairDen_shift hr (twice_lt hz).le z.re v
    have h₃ : pairDen r (z.re-v) (2*z.im)^2 ≤ T*(r+|z.re|)^4 := by
      calc
        _ ≤ ((2*(1+|v|)*(r+|z.re|))^2)^2 := pow_le_pow_left₀ hp.le h₂ 2
        _ = (2*(1+|v|))^4*(r+|z.re|)^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul h₃ he (normalizedHS_nonneg _) (by positivity)
  have := hc _ q C (fun y => forward_small V y) (coefficients (N z.re) (slope R.totalSpin z.re) X)
    (T*((r+|z.re|)^4*ε)) (fun i => ⟨node (x i) (k i) (fun B hB => (hs i B hB).1) (hT i),
      node (-x i) (k i) (fun B hB => (hs i B hB).2) (by rw [abs_neg]; exact hT i)⟩) j
  rw [mul_assoc]
  exact this

include hd in
/-- The matrix transported by the pair on a fundamental site at a shifted rapidity. -/
theorem pair_moves : ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {i : RowIndex d} (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ} (hz : z ∈ strip)
    (_ : 0 ≤ z.im) {L L' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) L L') (_ : L = pairLeft R z)
    (X : Mat (ι × ι)),
    (∀ x : ℝ, |x| ≤ 1 →
      normalizedHS (offset ((boxGate R hz (z.re+x)).R * auxHom (ι × ι) (Fin d) X *
        (boxGate R hz (z.re+x)).Rᴴ)) ≤ K * normalizedHS (HalfLine.defect (pairCell hS D m M) X) ∧
      normalizedHS (HalfLine.defect (pairCell hS D m M) (transport (boxGate R hz (z.re+x)) X)) ≤
        K * normalizedHS (HalfLine.defect (pairCell hS D m M) X)) ∧
    ∀ Q ∈ Submodule.span ℂ (Set.range (HalfLine.spins R.chargeTensor)),
      X ∈ Charged (HalfLine.spins R.chargeTensor) Q → normalizedHS X ≤
        K * ((halfWidth (i.1.val+1) (i.2+1) + |z.re|)^4 *
          normalizedHS (HalfLine.defect (pairCell hS D m M) X)) := by
  obtain ⟨K,hK,hc⟩ := coefficients_small hS hd D m
  refine ⟨1+512*K,by linarith,fun {ι} _ _ _ {i} R z hz h₀ L L' M hl X => ?_⟩
  set r := halfWidth (i.1.val+1) (i.2+1)
  have hr : 1 ≤ r := positive_width i
  have hP := hc R hz h₀ M hl X
  set V := pairCell hS D m M
  set ε := normalizedHS (HalfLine.defect V X)
  have hε : 0 ≤ ε := normalizedHS_nonneg _
  set P := coefficients (numerator R.totalSpin (boxEdge R z) r z.re (2*z.im)) (slope R.totalSpin z.re) X
  have hU : 0 < r+|z.re| := by linarith [abs_nonneg z.re]
  have first (x : ℝ) (hx : |x| ≤ 1) :
      normalizedHS (offset ((boxGate R hz (z.re+x)).R * auxHom (ι × ι) (Fin d) X *
        (boxGate R hz (z.re+x)).Rᴴ)) ≤ 256*K*ε := by
    have h₁ : cubic P (-x) = ((pairDen r (z.re+x) (2*z.im):ℂ)^2) •
        offset ((boxGate R hz (z.re+x)).R * auxHom (ι × ι) (Fin d) X * (boxGate R hz (z.re+x)).Rᴴ) := by
      rw [← cubic_coefficients,← numerator_shift,sub_neg_eq_add]
      exact box_conj R hz (z.re+x) X
    have h₂ : normalizedHS (cubic P (-x)) ≤ 4*(K*((r+|z.re|)^4*ε)) := by
      have hn (j : ℕ) : ‖((-x:ℝ):ℂ)^j‖ ≤ 1 := by
        rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_neg]
        exact pow_le_one₀ (abs_nonneg _) hx
      have hb (j : ℕ) (l : Fin 4) : normalizedHS ((((-x:ℝ):ℂ)^j) • P l) ≤ K*((r+|z.re|)^4*ε) := by
        rw [hs_smul]
        exact (mul_le_of_le_one_left (normalizedHS_nonneg _) (hn j)).trans (hP l)
      have e : cubic P (-x) = (((-x:ℝ):ℂ)^0) • P 0 + (((-x:ℝ):ℂ)^1) • P 1 + (((-x:ℝ):ℂ)^2) • P 2 +
          (((-x:ℝ):ℂ)^3) • P 3 := by rw [pow_zero,one_smul,pow_one]; rfl
      rw [e]
      have a₁ := normalizedHS_add_le ((((-x:ℝ):ℂ)^0) • P 0 + (((-x:ℝ):ℂ)^1) • P 1 +
        (((-x:ℝ):ℂ)^2) • P 2) ((((-x:ℝ):ℂ)^3) • P 3)
      have a₂ := normalizedHS_add_le ((((-x:ℝ):ℂ)^0) • P 0 + (((-x:ℝ):ℂ)^1) • P 1)
        ((((-x:ℝ):ℂ)^2) • P 2)
      have a₃ := normalizedHS_add_le ((((-x:ℝ):ℂ)^0) • P 0) ((((-x:ℝ):ℂ)^1) • P 1)
      linarith [hb 0 0,hb 1 1,hb 2 2,hb 3 3]
    have h₃ := pairDen_large hr (twice_lt hz).le z.re hx
    have hp := pairDen_pos hr (twice_lt hz).le (z.re+x)
    rw [h₁,hs_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at h₂
    have h₄ : (r+|z.re|)^4/64 ≤ pairDen r (z.re+x) (2*z.im)^2 := by
      calc
        _ = ((r+|z.re|)^2/8)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h₃ 2
    have h₅ := (mul_le_mul_of_nonneg_right h₄ (normalizedHS_nonneg (offset
      ((boxGate R hz (z.re+x)).R * auxHom (ι × ι) (Fin d) X * (boxGate R hz (z.re+x)).Rᴴ)))).trans h₂
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (r+|z.re|)^4/64)
    refine h₅.trans (le_of_eq ?_)
    ring
  refine ⟨fun x hx => ⟨(first x hx).trans ?_,?_⟩,fun Q hQ hX => ?_⟩
  · nlinarith [mul_nonneg hK hε]
  · let G := boxGate R hz (z.re+x)
    have hw : Swaps G.R V.R (cellGate (probeGate hS hd D (-x)) m).R := by
      have := pair_probe hS hd D R hz h₀ M hl (-x) m
      rwa [sub_neg_eq_add] at this
    have h := probe_defect G.unit_right G.unit_left hw X
    have h' : normalizedHS (offset (G.R * auxHom (ι × ι) (Fin d) X * G.Rᴴ)) ≤ 256*K*ε := first x hx
    rw [transport_eq]
    refine h.trans ?_
    change ε + _ ≤ _
    linarith
  · have h₁ : normalizedHS (coefficients (numerator R.totalSpin (boxEdge R z) r z.re (2*z.im))
      (slope R.totalSpin z.re) X 3) ≤ K*((r+|z.re|)^4*ε) := hP 3
    rw [coefficient_commutator (R.total_hermitian (height_lt i).le) (spin_average R (height_lt i)),
      hs_smul,norm_neg,Complex.norm_I,one_mul,
      spin_energy R (Nat.succ_pos _) (height_lt i) (Nat.succ_pos _) hQ hX] at h₁
    have h₂ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h₃ := le_mul_of_one_le_left (normalizedHS_nonneg X) h₂
    refine (h₃.trans h₁).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Kpz.ThermalPressure.Kernel
