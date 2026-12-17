import Kpz.YangianBoundary.OpenPrefix
import Kpz.YangianEnergy.TiltRemainder

/-!
# The end observable in a conserved field

In a bounded field each additional site changes its expectation
exponentially little. The same is true after differentiation, by a
difference quotient in a slightly larger field interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

variable (x : Flows) (A : One d)

def edgeCurve (n : ℕ) : ℝ → ℝ :=
  if h : n = 0 then 0 else
    let _ : NeZero n := ⟨h⟩
    edgeMean Q v n x A

def edge (μ : ℝ) : ℝ := limUnder atTop fun n => edgeCurve Q v x A n μ

omit [NeZero d] in
lemma edgeCurve_eq (L : ℕ) [NeZero L] : edgeCurve Q v x A L = edgeMean Q v L x A := by
  rw [edgeCurve,dite_eq_right (NeZero.ne L)]

lemma edge_geometric (T : ℝ) : Geometric {μ : ℝ | |μ| ≤ T} (edgeCurve Q v x A) := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := FiniteRange.environment
    (Nat.succ_pos (Plan.depth 1 x)) (Plan.ceiling_nonneg Q v T 0 x 1)
  let w := width x+1
  refine ⟨C * ‖face Q w x A‖ / ρ^w,ρ,by positivity,hp,hr,?_⟩
  filter_upwards [eventually_ge_atTop w] with n hn μ hμ
  have h : width x < n := hn
  let _ : NeZero n := ⟨by omega⟩
  have ha := open_range Q v μ (n+1) x (show |μ| ≤ T from hμ)
  have hc' := he ha (ha.restrict (fun i => i.val < n)) hn
    (Or.inl ⟨face_before Q (L:=n+1) (by omega : width x < n+1) A,fun i hi => by
      rw [FiniteRange.retain,ite_eq_left hi]⟩)
  rw [open_sum,open_prefix Q v μ (Nat.le_succ n)] at hc'
  have hb := hc'.trans (mul_le_mul_of_nonneg_left
    (face_norm Q (L:=n+1) (by omega : width x < n+1) A) (by positivity))
  rw [face_shift Q (Nat.le_succ n) h,pad_gibbs (by omega) (openH_star ..)] at hb
  rw [edgeCurve_eq,edgeCurve_eq,edgeMean,edgeMean,face_shift Q (Nat.le_succ n) h,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (hb.trans_eq ?_)
  rw [pow_sub₀ _ hp.ne' hn]
  ring

theorem edge_limit :
    Tendsto (fun n => edgeCurve Q v x A n μ) atTop (𝓝 (edge Q v x A μ)) :=
  (edge_geometric Q v x A |μ|).limit (show μ ∈ {z : ℝ | |z| ≤ |μ|} from (le_refl |μ|))

variable [NeZero L]

omit [NeZero d] in
lemma open_tilt (L : ℕ) [NeZero L] :
    openH Q v μ L x = tilt (interaction Q (plain L) x) 1 (-charge (V.act v)) μ := by
  rw [openH,field,tilt,one_smul,smul_neg,neg_smul,add_comm]

omit [NeZero d] in
lemma negative_star (V : Rep G (Fin d)) (v : Fin N → ℝ) (L : ℕ) :
    (-charge (L:=L) (V.act v))ᴴ = -charge (V.act v) := by
  rw [conjTranspose_neg,charge_star (V.act_herm v)]

theorem edge_deriv (L : ℕ) [NeZero L] :
    HasDerivAt (edgeCurve Q v x A L)
      (-(connected (openH Q v μ L x) 1 (-charge (V.act v)) (face Q L x A)).re) μ := by
  rw [edgeCurve_eq]
  unfold edgeMean
  simp only [open_tilt]
  exact tilt_real_deriv 1 (interaction_star ..) (negative_star ..)
    (interaction_spin Q (plain L) x v).neg_right _ _

lemma charge_norm_le (q : One d) (L : ℕ) :
    ‖charge (L:=L) q‖ ≤ L * ‖q‖ := by
  simpa [charge] using
    norm_sum_le_of_le (univ : Finset (Fin L)) (fun i _ => norm_loc_op_le i q)

theorem edge_remainder {n : ℕ} [NeZero n] (hn : width x < n) {t : ℝ} (ht : 0 < t) :
    |edgeCurve Q v x A n (μ+t) - edgeCurve Q v x A n μ -
      t * deriv (edgeCurve Q v x A n) μ| ≤
      6 * ‖V.act v‖^2 * ‖face Q (width x+1) x A‖ * (n:ℝ)^2 * t^2 := by
  have he := tilt_remainder 1 (interaction_star Q (plain n) x) (negative_star V v n)
    (interaction_spin Q (plain n) x v).neg_right (face Q n x A) (L:=1) (by simp) μ ht
  simp only [div_one] at he
  rw [(edge_deriv Q v μ x A n).deriv,edgeCurve_eq]
  simp only [edgeMean,open_tilt]
  refine he.trans ?_
  rw [norm_neg]
  calc
    _ ≤ 6 * ((n:ℝ) * ‖V.act v‖)^2 * ‖face Q (width x+1) x A‖ * t^2 := by
      gcongr
      · exact charge_norm_le ..
      · exact face_norm Q hn _
    _ = _ := by ring

theorem edge_deriv_geometric :
    Geometric (Set.Ioo (μ-1) (μ+1)) (edgeCurve Q v x A) ∧
    Geometric (Set.Ioo (μ-1) (μ+1)) (fun n => deriv (edgeCurve Q v x A n)) := by
  let U := Set.Ioo (μ-1) (μ+1)
  have h := edge_geometric Q v x A (|μ|+2)
  have hU (z : ℝ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
      |z+t| ≤ |μ|+2 :=
    abs_le.mpr ⟨by linarith [hz.1,ht.1,neg_le_abs μ],by linarith [hz.2,ht.2,le_abs_self μ]⟩
  have hf : Geometric U (edgeCurve Q v x A) := by
    obtain ⟨C,ρ,hc,hp,hr,he⟩ := h
    refine ⟨C,ρ,hc,hp,hr,?_⟩
    filter_upwards [he] with n hn z hz
    exact hn z (by simpa only [add_zero] using hU z hz 0 (by constructor <;> norm_num))
  refine ⟨hf,h.derivative (fun z t => z+t) hU
    (K:=6 * ‖V.act v‖^2 * ‖face Q (width x+1) x A‖) (by positivity) 2 ?_⟩
  · filter_upwards [eventually_gt_atTop (width x)] with n hn z _ t ht
    let _ : NeZero n := ⟨by omega⟩
    rw [add_zero]
    exact edge_remainder Q v z x A hn ht

theorem edge_derivative_limit :
    Tendsto (fun n => deriv (edgeCurve Q v x A n) μ) atTop
      (𝓝 (limUnder atTop fun n => deriv (edgeCurve Q v x A n) μ)) :=
  (edge_deriv_geometric Q v μ x A).2.limit (x:=μ) (by constructor <;> linarith)

theorem edge_hasDerivAt :
    HasDerivAt (edge Q v x A) (limUnder atTop fun n => deriv (edgeCurve Q v x A n) μ) μ := by
  obtain ⟨hf,hg⟩ := edge_deriv_geometric Q v μ x A
  refine hf.hasDerivAt isOpen_Ioo hg ?_ (by constructor <;> linarith)
  · filter_upwards [eventually_gt_atTop 0] with n hn z _
    let _ : NeZero n := ⟨hn.ne'⟩
    exact (edge_deriv Q v z x A n).differentiableAt

end Kpz.Yangian.BoundaryRow
