import Kpz.ThermalPressure.GapShift
import Kpz.ThermalPressure.GapLegs

/-!
# The matrix returns after one cell

A rectangular spin is contained in a product of fundamental sites. A pair of
rows on this spin is the restriction of an ordered product of the same pair
on the fundamental sites, at rapidities with bounded imaginary shifts. In
the limit of large width or rapidity these shifts are small corrections. A
matrix that almost commutes with the pair on one cell is therefore close to
the matrix that is transported once through every fundamental site of the
cell.
-/

noncomputable section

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

section Products
variable {α : Type} [Fintype α] [DecidableEq α] {d p l : ℕ}

lemma ordered_scalar (c : ℂ) (F : Fin l → PairM α (Fin d)) :
    orderedSlots (fun q => c • F q) = c^l • orderedSlots F := by
  have h (l' : List (Fin l)) : (l'.map fun q => thA q (c • F q)).prod =
      c^l'.length • (l'.map fun q => thA q (F q)).prod := by
    induction l' with
    | nil => simp
    | cons q l' ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,List.length_cons,map_smul,
        smul_mul_smul_comm,_root_.pow_succ']
  have := h (List.finRange l)
  rwa [List.length_finRange] at this

lemma ordered_turn {L L' : Mat α} (h : L * L' = 1) (h' : L' * L = 1) (F : Fin l → PairM α (Fin d)) :
    orderedSlots (fun q => auxHom α (Fin d) L * F q * auxHom α (Fin d) L') =
      auxHom α (Cfg d l) L * orderedSlots F * auxHom α (Cfg d l) L' := by
  have hs : auxHom α (Cfg d l) L' * auxHom α (Cfg d l) L = 1 := by rw [← map_mul,h',map_one]
  have hs' : auxHom α (Cfg d l) L * auxHom α (Cfg d l) L' = 1 := by rw [← map_mul,h,map_one]
  have h (l' : List (Fin l)) :
      (l'.map fun q => thA q (auxHom α (Fin d) L * F q * auxHom α (Fin d) L')).prod =
        auxHom α (Cfg d l) L * (l'.map fun q => thA q (F q)).prod * auxHom α (Cfg d l) L' := by
    induction l' with
    | nil => rw [List.map_nil,List.prod_nil,List.map_nil,List.prod_nil,Matrix.mul_one,hs']
    | cons q l' ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,map_mul,map_mul,thA_aux,thA_aux]
      calc
        _ = auxHom α (Cfg d l) L * thA q (F q) * (auxHom α (Cfg d l) L' * auxHom α (Cfg d l) L) *
            (l'.map fun q => thA q (F q)).prod * auxHom α (Cfg d l) L' := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hs,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  exact h _

lemma restricts_turn {J : Matrix (Cfg d l) (Fin p) ℂ} {O : PairM α (Cfg d l)} {X : PairM α (Fin p)}
    (h : Restricts J O X) (L L' : Mat α) :
    Restricts J (auxHom α (Cfg d l) L * O * auxHom α (Cfg d l) L')
      (auxHom α (Fin p) L * X * auxHom α (Fin p) L') := by
  have hK (Y : Mat α) : auxHom α (Cfg d l) Y * ((1:Mat α) ⊗ₖ J) = ((1:Mat α) ⊗ₖ J) * auxHom α (Fin p) Y := by
    rw [auxHom_apply,auxHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      Matrix.one_mul,Matrix.mul_one]
  unfold Restricts at *
  calc
    _ = auxHom α (Cfg d l) L * O * (auxHom α (Cfg d l) L' * ((1:Mat α) ⊗ₖ J)) := by
      simp only [Matrix.mul_assoc]
    _ = auxHom α (Cfg d l) L * (O * ((1:Mat α) ⊗ₖ J)) * auxHom α (Fin p) L' := by
      rw [hK]; simp only [Matrix.mul_assoc]
    _ = (auxHom α (Cfg d l) L * ((1:Mat α) ⊗ₖ J)) * X * auxHom α (Fin p) L' := by
      rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hK]; simp only [Matrix.mul_assoc]

lemma restricts_scalar {J : Matrix (Cfg d l) (Fin p) ℂ} {O : PairM α (Cfg d l)} {X : PairM α (Fin p)}
    (h : Restricts J O X) (c : ℂ) : Restricts J (c • O) (c • X) := by
  unfold Restricts at *
  rw [Matrix.smul_mul,Matrix.mul_smul,h]

end Products

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) (hd : 0 < d-1) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

omit [NeZero d] in
lemma slot_linear {ι : Type} [Fintype ι] [DecidableEq ι] {a s b l : ℕ} (R : RectangleModule ι d a s)
    (z : ℂ) (q : Fin (b*l)) :
    slotGate R z q = (z + Complex.I * slotShift q) • 1 + Complex.I • flatten R.centered := by
  rw [slotGate,spectralFactor,map_add,map_smul,map_smul,map_one,add_comm z]

include hS in
/-- The restriction of a product of fundamental sites, up to the imaginary axis. -/
theorem strip_restricts : ∃ J : Matrix (Cfg d ((site.1.val+1)*(site.2+1))) (Fin p) ℂ, Jᴴ * J = 1 ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
      (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ}, z ∈ strip →
      Restricts J (orderedSlots (slotGate R z))
        (topPolynomial (i.1.val+1) (i.2+1) (site.1.val+1) (site.2+1) z • rowGateAt hS D R z) := by
  obtain ⟨P,hP,_,_,_,h⟩ := rectangular_restriction hS D (rank_bound site)
  refine ⟨P.j,by rw [← hP]; exact P.left,fun {ι} _ _ _ {i} R z hz => ?_⟩
  have hr : P.realizes R (rowGateAt hS D R) :=
    h R (rank_bound i) _ _ (matches_chart R D hS (rank_bound i) (rank_bound site))
      (phases R D hS (rank_bound i) (rank_bound site)) (root R D)
      (at_root R D hS (rank_bound i) (rank_bound site)) (fixed R D hS (rank_bound i) (rank_bound site))
  let K : Matrix (ι × Cfg d ((site.1.val+1)*(site.2+1))) (ι × Fin p) ℂ := (1:Mat ι) ⊗ₖ P.j
  let f (t : ℝ) := orderedSlots (slotGate (b:=site.1.val+1) (m:=site.2+1) R (z+t)) * K
  let g (t : ℝ) := K * (topPolynomial (i.1.val+1) (i.2+1) (site.1.val+1) (site.2+1) (z+t) •
    rowGateAt hS D R (z+t))
  have hf : Continuous f := by
    refine Continuous.matrix_mul ?_ continuous_const
    unfold orderedSlots
    refine continuous_list_prod _ fun q _ => ?_
    refine ((thA q).toLinearMap.toContinuousLinearMap.continuous).comp ?_
    simp only [slot_linear]
    fun_prop
  have hc : ContinuousAt (fun t : ℝ => z+t) 0 := by fun_prop
  have hq : ContinuousAt (rowGateAt hS D R) (z+((0:ℝ):ℂ)) := by
    refine (gate_differentiable _ (phases R D hS (rank_bound i) (rank_bound site)) ?_).continuousAt
    rw [Complex.ofReal_zero,add_zero]
    exact le_of_lt hz
  have ht : ContinuousAt (topPolynomial (i.1.val+1) (i.2+1) (site.1.val+1) (site.2+1)) (z+((0:ℝ):ℂ)) :=
    (top_differentiable _ _ _ _ _).continuousAt
  let h' (w : ℂ) : PairM ι (Fin p) :=
    topPolynomial (i.1.val+1) (i.2+1) (site.1.val+1) (site.2+1) w • rowGateAt hS D R w
  have hs : Tendsto h' (𝓝 (z+((0:ℝ):ℂ))) (𝓝 (h' (z+((0:ℝ):ℂ)))) := Tendsto.smul ht.tendsto hq.tendsto
  have hm : Continuous fun Y : PairM ι (Fin p) => K * Y := continuous_const.matrix_mul continuous_id
  have hg : Tendsto g (𝓝 0) (𝓝 (g 0)) := (hm.tendsto _).comp (hs.comp hc.tendsto)
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t = g t := by
    have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, (z+t).re ≠ 0 := by
      by_cases h₀ : z.re = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Complex.add_re,Complex.ofReal_re,h₀,zero_add]
        exact ht
      · have : ContinuousAt (fun t : ℝ => (z+t).re) 0 := by fun_prop
        exact (this.eventually_ne (by simpa using h₀)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn] with t ht
    exact hr _ ht
  have hl := tendsto_nhds_unique ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hg.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h => h.symm))
  simp only [f,g,Complex.ofReal_zero,add_zero] at hl
  exact hl

section Legs
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
  (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ} (hz : z ∈ strip)

/-- The pair on one fundamental site with an imaginary shift of its rapidity. -/
def shiftedLeg (η : ℝ) : PairM (ι × ι) (Fin d) :=
  (boxGate R hz z.re).R - ((pairDen (halfWidth (i.1.val+1) (i.2+1)) z.re (2*z.im) : ℂ)⁻¹) •
    ((Complex.I * η) • slope R.totalSpin z.re + ((η:ℂ)^2) • 1)

omit [Nonempty ι] in
lemma leg_expand [Nonempty ι] {L L' : Mat (ι × ι)} (hl : L = pairLeft R z) (hm : L * L' = 1) (η : ℝ) :
    auxHom (ι × ι) (Fin d) L *
      (gA ι ((z + Complex.I * η) • 1 + Complex.I • flatten R.centered) *
        gB ι ((conj z + Complex.I * η) • 1 + Complex.I • flatten R.centered)) * auxHom (ι × ι) (Fin d) L' =
      (pairDen (halfWidth (i.1.val+1) (i.2+1)) z.re (2*z.im) : ℂ) • shiftedLeg R hz η := by
  set r := halfWidth (i.1.val+1) (i.2+1)
  have hden : (pairDen r z.re (2*z.im) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pairDen_pos (positive_width i) (twice_lt hz).le z.re).ne'
  have hu : upperPoint z.re (2*z.im) = z := by
    rw [upperPoint]
    apply Complex.ext <;> simp
  have hs : z + conj z = 2*(z.re:ℂ) := by rw [Complex.add_conj]; push_cast; ring
  have hZ : R.totalSpin = flatten R.pairA + flatten R.pairB := by rw [totalSpin,pairZ,map_add]
  have hp : (z • 1 + Complex.I • flatten R.pairA) * (conj z • 1 + Complex.I • flatten R.pairB) =
      (pairDen r z.re (2*z.im) : ℂ) • R.pairProduct z.re (2*z.im) := by
    rw [pairProduct,orderedGate,smul_smul,mul_inv_cancel₀ hden,one_smul,hu]
  have h : gA ι ((z + Complex.I * η) • 1 + Complex.I • flatten R.centered) *
      gB ι ((conj z + Complex.I * η) • 1 + Complex.I • flatten R.centered) =
      (pairDen r z.re (2*z.im) : ℂ) • R.pairProduct z.re (2*z.im) -
        ((Complex.I * η) • slope R.totalSpin z.re + ((η:ℂ)^2) • 1) := by
    rw [← hp,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_one,map_one,first_centred,
      second_centred,slope,hZ,← hs]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
    have hI : (Complex.I * (η:ℂ)) * (Complex.I * η) = -(η:ℂ)^2 := by
      linear_combination (η:ℂ)^2*Complex.I_mul_I
    have e₁ : (z + Complex.I * η) * (conj z + Complex.I * η) =
      z * conj z + Complex.I * η * (z + conj z) - (η:ℂ)^2 := by linear_combination hI
    simp only [smul_smul,smul_add,smul_sub]
    rw [mul_comm (conj z + _) (z + _),e₁]
    module
  have hr : auxHom (ι × ι) (Fin d) L * auxHom (ι × ι) (Fin d) L' = 1 := by rw [← map_mul,hm,map_one]
  have hc : auxHom (ι × ι) (Fin d) L * R.totalSpin = R.totalSpin * auxHom (ι × ι) (Fin d) L := by
    rw [hl]; exact (root_commute R hz).eq
  have h₁ : auxHom (ι × ι) (Fin d) L * slope R.totalSpin z.re * auxHom (ι × ι) (Fin d) L' =
      slope R.totalSpin z.re := by
    have : auxHom (ι × ι) (Fin d) L * slope R.totalSpin z.re =
        slope R.totalSpin z.re * auxHom (ι × ι) (Fin d) L := by
      unfold slope
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
        Matrix.one_mul,hc]
    rw [this,Matrix.mul_assoc,hr,Matrix.mul_one]
  rw [h,shiftedLeg,smul_sub,smul_smul,mul_inv_cancel₀ hden,one_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,root_similarity R hz hl hm,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,h₁,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hr]
  rfl

lemma slope_norm : ‖slope R.totalSpin z.re‖ ≤ 2*(halfWidth (i.1.val+1) (i.2+1) + |z.re|) := by
  unfold slope
  have h₁ := R.totalSpin_norm (height_lt i)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_one,Complex.norm_I,norm_neg,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs]
  linarith

/-- A bounded shift changes the pair by a small amount. -/
lemma leg_near {η H : ℝ} (hH : 1 ≤ H) (hη : |η| ≤ H) :
    ‖shiftedLeg R hz η - (boxGate R hz z.re).R‖ ≤ 24*H^2/(halfWidth (i.1.val+1) (i.2+1) + |z.re|) := by
  set U := halfWidth (i.1.val+1) (i.2+1) + |z.re| with hUd
  have hr := positive_width i
  have hU : 1 ≤ U := by linarith [abs_nonneg z.re]
  have hp := pairDen_pos hr (twice_lt hz).le z.re
  have hD := pairDen_large hr (twice_lt hz).le z.re (x:=0) (by simp)
  rw [add_zero,← hUd] at hD
  have h₁ : ‖(Complex.I * η) • slope R.totalSpin z.re + ((η:ℂ)^2) • (1 : PairM (ι × ι) (Fin d))‖ ≤ 3*H^2*U := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_one,norm_mul,Complex.norm_I,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have h₂ := mul_le_mul hη (slope_norm R (z:=z)) (norm_nonneg _) (by linarith)
    have h₃ := pow_le_pow_left₀ (abs_nonneg η) hη 2
    have h₄ : H ≤ H^2 := by nlinarith
    have h₅ : H*U ≤ H^2*U := mul_le_mul_of_nonneg_right h₄ (by linarith)
    have h₆ : H^2 ≤ H^2*U := le_mul_of_one_le_right (by positivity) hU
    rw [← hUd] at h₂
    linarith
  rw [shiftedLeg,sub_sub_cancel_left,norm_neg,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,inv_mul_le_iff₀ hp]
  calc
    _ ≤ _ := h₁
    _ = U^2/8 * (24*H^2/U) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)

/-- A shifted pair moves a matrix of adjoint type almost as the pair itself. -/
lemma leg_moves {η H : ℝ} (hH : 1 ≤ H) (hη : |η| ≤ H) {Q X : Mat (ι × ι)}
    (hQ : Q ∈ Submodule.span ℂ (Set.range (HalfLine.spins R.chargeTensor)))
    (hX : X ∈ Charged (HalfLine.spins R.chargeTensor) Q) :
    normalizedHS (shiftedLeg R hz η * auxHom (ι × ι) (Fin d) X -
      auxHom (ι × ι) (Fin d) (transport (boxGate R hz z.re) X) * shiftedLeg R hz η) ≤
      normalizedHS (offset ((boxGate R hz z.re).R * auxHom (ι × ι) (Fin d) X * (boxGate R hz z.re).Rᴴ)) +
        24*H^2*(normalizedHS X/(halfWidth (i.1.val+1) (i.2+1) + |z.re|)^2 +
          normalizedHS (X - transport (boxGate R hz z.re) X)/(halfWidth (i.1.val+1) (i.2+1) + |z.re|)) := by
  set U := halfWidth (i.1.val+1) (i.2+1) + |z.re| with hUd
  set G := boxGate R hz z.re
  set X' := transport G X with hX'
  set a := auxHom (ι × ι) (Fin d) X with ha
  set a' := auxHom (ι × ι) (Fin d) X' with ha'
  set s := slope R.totalSpin z.re with hs
  set c := (pairDen (halfWidth (i.1.val+1) (i.2+1)) z.re (2*z.im) : ℂ)⁻¹
  have hr := positive_width i
  have hU : 1 ≤ U := by linarith [abs_nonneg z.re]
  have hp := pairDen_pos hr (twice_lt hz).le z.re
  have hD := pairDen_large hr (twice_lt hz).le z.re (x:=0) (by simp)
  rw [add_zero,← hUd] at hD
  have hx := normalizedHS_nonneg X
  have hy := normalizedHS_nonneg (X-X')
  -- the pair itself
  have h₁ : G.R * a - a' * G.R = offset (G.R * a * G.Rᴴ) * G.R := by
    rw [offset,← transport_eq,Matrix.sub_mul,Matrix.mul_assoc (G.R*a),G.unit_left,Matrix.mul_one]
  have b₁ : normalizedHS (G.R * a - a' * G.R) ≤ normalizedHS (offset (G.R * a * G.Rᴴ)) := by
    rw [h₁]
    exact (hs_mul_right _ _).trans (mul_le_of_le_one_right (normalizedHS_nonneg _) (gate_norm G))
  -- the commutator with the slope
  have h₂ : s * a - a' * s = (-Complex.I) • adM R.totalSpin a + auxHom (ι × ι) (Fin d) (X-X') * s := by
    rw [map_sub,← ha,← ha',hs,slope,ad_apply]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
    module
  have b₂ : normalizedHS (s * a - a' * s) ≤ 2*normalizedHS X + normalizedHS (X-X') * (2*U) := by
    rw [h₂]
    refine (normalizedHS_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hs_smul,norm_neg,Complex.norm_I,one_mul,
        spin_energy R (Nat.succ_pos _) (height_lt i) (Nat.succ_pos _) hQ hX]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)) hx
    · refine (hs_mul_right _ _).trans ?_
      rw [hs_aux]
      exact mul_le_mul_of_nonneg_left (slope_norm R) hy
  have e : shiftedLeg R hz η * a - a' * shiftedLeg R hz η = (G.R * a - a' * G.R) -
      c • ((Complex.I * η) • (s * a - a' * s) + ((η:ℂ)^2) • auxHom (ι × ι) (Fin d) (X-X')) := by
    rw [shiftedLeg,map_sub,← ha,← ha']
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    module
  rw [e]
  refine (hs_sub _ _).trans (add_le_add b₁ ?_)
  have hηa := abs_nonneg η
  have h₃ := pow_le_pow_left₀ hηa hη 2
  have h₄ : H ≤ H^2 := by nlinarith
  have b₃ : normalizedHS ((Complex.I * η) • (s * a - a' * s) + ((η:ℂ)^2) • auxHom (ι × ι) (Fin d) (X-X')) ≤
      3*H^2*(normalizedHS X + U*normalizedHS (X-X')) := by
    refine (normalizedHS_add_le _ _).trans ?_
    rw [hs_smul,hs_smul,norm_mul,Complex.norm_I,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,hs_aux]
    have t₁ := mul_le_mul (hη.trans h₄) b₂ (normalizedHS_nonneg _) (by positivity)
    have t₂ := mul_le_mul_of_nonneg_right h₃ hy
    have t₃ : H^2*normalizedHS (X-X') ≤ H^2*(U*normalizedHS (X-X')) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy hU) (by positivity)
    have t₄ : 0 ≤ H^2*normalizedHS X := by positivity
    linarith
  rw [hs_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_mul_le_iff₀ hp]
  calc
    _ ≤ _ := b₃
    _ = U^2/8 * (24*H^2*(normalizedHS X/U^2 + normalizedHS (X-X')/U)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)

end Legs

section Averages
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {q : ℕ} [NeZero q]

lemma transport_iterate (G : Gate α q) (j : ℕ) (X : Mat α) :
    normalizedHS ((transport G ^ j) X) ≤ normalizedHS X := by
  induction j with
  | zero => rw [pow_zero]; exact le_rfl
  | succ j ih =>
    rw [_root_.pow_succ',mul_apply_eq_comp]
    exact (transport_small G _).trans ih

lemma singleton_small (W : Gate α q) (X : Mat α) :
    normalizedHS (Quadratic.singleton W X) ≤ normalizedHS X := by
  rw [HalfLine.singleton_formula]
  refine (trace_small _).trans_eq ?_
  rw [normalizedHS_conj W.unit_right,hs_aux]

lemma singleton_iterate (W : Gate α q) (j : ℕ) (X : Mat α) :
    normalizedHS ((Quadratic.singleton W ^ j) X) ≤ normalizedHS X := by
  induction j with
  | zero => rw [pow_zero]; exact le_rfl
  | succ j ih =>
    rw [_root_.pow_succ',mul_apply_eq_comp]
    exact (singleton_small W _).trans ih

/-- The average of a gate and its commutator. -/
lemma singleton_defect (W : Gate α q) (X : Mat α) :
    normalizedHS (Quadratic.singleton W X - X) ≤ normalizedHS (HalfLine.defect W X) := by
  have h : Quadratic.singleton W X - X = trR (HalfLine.defect W X) := by
    rw [HalfLine.singleton_formula,HalfLine.defect,trR_sub,trace_aux]
  rw [h]
  exact trace_small _

/-- A gate that moves one matrix to another takes the second one back in the average. -/
lemma singleton_back (W : Gate α q) (X Y : Mat α) :
    normalizedHS (Quadratic.singleton W Y - X) ≤
      normalizedHS (W.R * auxHom α (Fin q) X - auxHom α (Fin q) Y * W.R) := by
  have h : Quadratic.singleton W Y - X =
      trR (W.Rᴴ * -(W.R * auxHom α (Fin q) X - auxHom α (Fin q) Y * W.R)) := by
    rw [neg_sub,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc W.Rᴴ W.R,W.unit_left,Matrix.one_mul,
      trR_sub,trace_aux,HalfLine.singleton_formula]
  rw [h]
  refine (trace_small _).trans ((hs_mul_left _ _).trans ?_)
  rw [hs_neg]
  exact mul_le_of_le_one_left (normalizedHS_nonneg _) (gate_norm (opposite W))

end Averages

include hd in
/-- After one cell the transported matrix is close to the original one, with an error that is
small compared with the inverse width when the matrix changes slowly. -/
theorem cell_return (m : ℕ) [NeZero m] : ∃ (N : ℕ) (C U₀ : ℝ), 1 ≤ N ∧ 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
    (R : RectangleModule ι d (i.1.val+1) (i.2+1)) {z : ℂ} (hz : z ∈ strip)
    (_ : 0 ≤ z.im) {L L' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) L L') (_ : L = pairLeft R z)
    (Q X : Mat (ι × ι)), Q ∈ Submodule.span ℂ (Set.range (HalfLine.spins R.chargeTensor)) →
    X ∈ Charged (HalfLine.spins R.chargeTensor) Q → U₀ ≤ halfWidth (i.1.val+1) (i.2+1) + |z.re| →
    normalizedHS ((transport (boxGate R hz z.re) ^ N) X - X) ≤
      C * (normalizedHS (HalfLine.defect (pairCell hS D m M) X) +
        normalizedHS X/(halfWidth (i.1.val+1) (i.2+1) + |z.re|)^2 +
        normalizedHS (X - transport (boxGate R hz z.re) X)/(halfWidth (i.1.val+1) (i.2+1) + |z.re|)) := by
  obtain ⟨K,hK,hm⟩ := pair_moves hS hd D m
  obtain ⟨J,hJ,hr⟩ := strip_restricts hS D
  let l := (site.1.val+1)*(site.2+1)
  let N := m*l
  let H : ℝ := 1 + ∑ q : Fin l, |slotShift (b:=site.1.val+1) (m:=site.2+1) q|
  have hH : 1 ≤ H := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have hHq (q : Fin l) : |slotShift (b:=site.1.val+1) (m:=site.2+1) q| ≤ H := by
    have := single_le_sum (f:=fun q : Fin l => |slotShift (b:=site.1.val+1) (m:=site.2+1) q|)
      (fun _ _ => abs_nonneg _) (mem_univ q)
    unfold H; linarith
  let A : ℝ := K^(N+1) + 24*H^2
  let C : ℝ := K^N + m*(legCost d l*A)
  have hc₀ := legCost_nonneg d l
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨N,C,24*H^2*(4*(l*2^l)+1),Nat.mul_pos (NeZero.pos m) (by positivity),by unfold C; positivity,
    fun {ι} _ _ _ {i} R z hz h₀ L L' M hl Q X hQ hX hU₀ => ?_⟩
  set U := halfWidth (i.1.val+1) (i.2+1) + |z.re| with hUd
  set G := boxGate R hz z.re with hG
  set V := pairCell hS D m M with hV
  set ε := normalizedHS (HalfLine.defect V X) with hεd
  have hε : 0 ≤ ε := normalizedHS_nonneg _
  have hU : 1 ≤ U := by linarith [abs_nonneg z.re,positive_width i]
  let W : Gate (ι × ι) p := M.site
  have hL : L * L' = 1 := M.left
  have hL' : L' * L = 1 := M.right
  let Y (j : ℕ) := (transport G ^ j) X
  have hY₁ (j : ℕ) : Y (j+1) = transport G (Y j) := by
    change (transport G ^ (j+1)) X = _
    rw [_root_.pow_succ',mul_apply_eq_comp]
  have hYc (j : ℕ) : Y j ∈ Charged (HalfLine.spins R.chargeTensor) Q := by
    induction j with
    | zero => exact hX
    | succ j ih =>
      rw [hY₁]
      exact transport_charged (spin_commute R (Nat.succ_pos _) (height_lt i) (Nat.succ_pos _) z.re
        (2*z.im) (twice_lt hz).le) ih
  have hYx (j : ℕ) : normalizedHS (Y j) ≤ normalizedHS X := transport_iterate G j X
  have hYy (j : ℕ) : normalizedHS (Y j - Y (j+1)) ≤ normalizedHS (X - transport G X) := by
    have : Y j - Y (j+1) = (transport G ^ j) (X - transport G X) := by
      change (transport G ^ j) X - (transport G ^ (j+1)) X = _
      rw [_root_.pow_succ,mul_apply_eq_comp,map_sub]
    rw [this]
    exact transport_iterate G j _
  have hm' (j : ℕ) := (hm R hz h₀ M hl (Y j)).1 0 (by simp)
  simp only [add_zero,← hG,← hV] at hm'
  have hYd (j : ℕ) : normalizedHS (HalfLine.defect V (Y j)) ≤ K^j*ε := by
    induction j with
    | zero => rw [pow_zero,one_mul]; exact le_rfl
    | succ j ih =>
      rw [hY₁]
      refine (hm' j).2.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans (le_of_eq ?_))
      ring
  set x := normalizedHS X/U^2
  set y := normalizedHS (X - transport G X)/U
  have hx : 0 ≤ x := div_nonneg (normalizedHS_nonneg _) (by positivity)
  have hy : 0 ≤ y := div_nonneg (normalizedHS_nonneg _) (by linarith)
  -- one site of the rectangular spin
  have one (j : ℕ) (hj : j+l ≤ N) : normalizedHS (W.R * auxHom (ι × ι) (Fin p) (Y j) -
      auxHom (ι × ι) (Fin p) (Y (j+l)) * W.R) ≤ legCost d l * (A*(ε+x+y)) := by
    let Dn : ℂ := pairDen (halfWidth (i.1.val+1) (i.2+1)) z.re (2*z.im)
    have hDn : Dn ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pairDen_pos (positive_width i) (twice_lt hz).le z.re).ne'
    let T (q : Fin l) := shiftedLeg R hz (slotShift (b:=site.1.val+1) (m:=site.2+1) q)
    let P (w : ℂ) := topPolynomial (i.1.val+1) (i.2+1) (site.1.val+1) (site.2+1) w
    have hs : Restricts J (orderedSlots T) ((Dn⁻¹^l*(P z*P (conj z))) • W.R) := by
      have h₁ := (hr R hz).pair (hr R (conj_strip hz))
      rw [← two_rows] at h₁
      have h₂ := restricts_turn h₁ L L'
      rw [← ordered_turn hL hL'] at h₂
      have h₃ : (fun q => auxHom (ι × ι) (Fin d) L * (gA ι (slotGate R z q) *
          gB ι (slotGate R (conj z) q)) * auxHom (ι × ι) (Fin d) L') = fun q => Dn • T q := by
        funext q
        rw [slot_linear,slot_linear]
        exact leg_expand R hz hl hL _
      rw [h₃,ordered_scalar] at h₂
      have h₄ := restricts_scalar h₂ (Dn⁻¹^l)
      rw [smul_smul,← mul_pow,inv_mul_cancel₀ hDn,one_pow,one_smul] at h₄
      have h₅ : Dn⁻¹^l • (auxHom (ι × ι) (Fin p) L * (gA ι (P z • rowGateAt hS D R z) *
          gB ι (P (conj z) • rowGateAt hS D R (conj z))) * auxHom (ι × ι) (Fin p) L') =
            (Dn⁻¹^l*(P z*P (conj z))) • W.R := by
        rw [map_smul,map_smul,smul_mul_smul_comm,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
        rfl
      rw [← h₅]
      exact h₄
    have hl₀ : (0:ℝ) ≤ l*2^l := by positivity
    have ha₀ : 24*H^2*(4*(l*2^l)+1) ≤ U := hU₀
    have hH₂ : 0 ≤ 24*H^2 := by positivity
    refine legs_move hJ (a:=24*H^2/U) hs (by positivity) ?_ ?_
      (fun q => leg_near R hz hH (hHq q)) (N:=N) (X:=Y) (fun q j hj => ?_) hj
    · rw [div_le_one (by linarith)]
      nlinarith
    · rw [mul_div_assoc',div_le_iff₀ (by linarith)]
      nlinarith
    · have h₁ := leg_moves R hz hH (hHq q) hQ (hYc j)
      rw [← hG,← hY₁,← hUd] at h₁
      refine h₁.trans ?_
      have h₂ := (hm' j).1.trans (mul_le_mul_of_nonneg_left (hYd j) (by linarith))
      have h₃ : K*(K^j*ε) ≤ K^(N+1)*ε := by
        rw [← mul_assoc,← _root_.pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) hε
      have h₄ : normalizedHS (Y j)/U^2 ≤ x := div_le_div_of_nonneg_right (hYx j) (by positivity)
      have h₅ : normalizedHS (Y j - Y (j+1))/U ≤ y := div_le_div_of_nonneg_right (hYy j) (by linarith)
      have h₆ := mul_le_mul_of_nonneg_left (add_le_add h₄ h₅) hH₂
      have h₇ : 0 ≤ K^(N+1)*(x+y) := by positivity
      have h₈ : 0 ≤ 24*H^2*ε := by positivity
      unfold A
      linarith
  -- all sites of the cell
  have hone (j : ℕ) (hj : j+l ≤ N) := (singleton_back W (Y j) (Y (j+l))).trans (one j hj)
  have all (k : ℕ) (hk : k ≤ m) : normalizedHS ((Quadratic.singleton W ^ k) (Y (k*l)) - X) ≤
      k*(legCost d l * (A*(ε+x+y))) := by
    induction k with
    | zero =>
      have h₀ : normalizedHS (0 : Mat (ι × ι)) = 0 := by
        have := hs_smul 0 (0 : Mat (ι × ι))
        rwa [zero_smul,norm_zero,zero_mul] at this
      rw [zero_mul]
      change normalizedHS (X - X) ≤ _
      rw [sub_self,h₀,Nat.cast_zero,zero_mul]
    | succ k ih =>
      have hkl : k*l+l ≤ N := by
        change k*l+l ≤ m*l
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right l hk
      have e : (Quadratic.singleton W ^ (k+1)) (Y ((k+1)*l)) - X =
          (Quadratic.singleton W ^ k) (Quadratic.singleton W (Y (k*l+l)) - Y (k*l)) +
            ((Quadratic.singleton W ^ k) (Y (k*l)) - X) := by
        rw [Nat.succ_mul,_root_.pow_succ,mul_apply_eq_comp,map_sub]; abel
      rw [e]
      refine (normalizedHS_add_le _ _).trans ((add_le_add ((singleton_iterate W k _).trans (hone _ hkl))
        (ih (by omega))).trans (le_of_eq ?_))
      push_cast; ring
  have h₁ := all m le_rfl
  have h₂ : Quadratic.singleton V (Y N) = (Quadratic.singleton W ^ m) (Y N) :=
    HalfLine.singleton_power W m (Y N)
  have h₃ := (singleton_defect V (Y N)).trans (hYd N)
  rw [h₂] at h₃
  have e : (transport G ^ N) X - X = ((Quadratic.singleton W ^ m) (Y N) - X) -
      ((Quadratic.singleton W ^ m) (Y N) - Y N) := by
    change Y N - X = _
    abel
  rw [e]
  refine (hs_sub _ _).trans ((add_le_add h₁ h₃).trans ?_)
  have h₄ : 0 ≤ K^N*(x+y) := by positivity
  unfold C
  linarith

end Kpz.ThermalPressure.Kernel
