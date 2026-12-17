import Kpz.ThermalRegister.PhysicalRemainder
import Kpz.ThermalCurrent.VertexQuadraticGapForm

/-!
# Spin variance times the adjoint Casimir

After averaging, the two-site coefficient is a spin covariance
multiplied by the adjoint Casimir on the register. At equal sites
the same tensor occurs with a factor of one half.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable {W : Obs d n} {q : One d} {j : Fin n}

namespace ResponsePair
variable {U D : PairM α (Fin d)}


lemma expand_local (i : Fin n) (X : One d) :
    loc i X = ∑ p : Fin d × Fin d, component X p • loc i (unit p) := by
  conv_lhs => rw [matrix_eq_sum_eu X]
  rw [Fintype.sum_prod_type]
  simp only [component,unit,loc_sum,loc_smul]

lemma expand_commutator (i : Fin n) (X q : One d) :
    loc i (adM X q) = ∑ p : Fin d × Fin d, component X p • loc i (adM (unit p) q) := by
  conv_lhs => rw [matrix_eq_sum_eu X]
  rw [Fintype.sum_prod_type]
  simp only [component,unit,ad_sum_left,ad_smul_left,loc_sum,loc_smul]

omit [Fintype α] [DecidableEq α] in
lemma reconstruct_pair (i j : Fin n) (W : Obs d n) (X Y q : One d) (Z : Mat α) :
    (∑ p : Index d, ntr (W * (loc i (adM (unit p.1) q) * loc j (unit p.2))) •
      ((component X p.1 * component Y p.2) • Z)) =
    ntr (W * (loc i (adM X q) * loc j Y)) • Z := by
  rw [Fintype.sum_prod_type,expand_commutator i X q,expand_local j Y]
  simp only [Finset.mul_sum,Finset.sum_mul,smul_mul_smul_comm,Matrix.mul_smul,ntr_sum,ntr_smul,
    Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by rw [mul_comm]

variable {s : ℕ} {h : ℝ} (P : Quadratic V α s h)

lemma mixed_tensor (i j : Fin n) (W : Obs d n) (q : One d) :
    mixed W q i j (entryBracket P.W P.W) =
      ∑ a, ∑ b, ntr (W * (loc i (adM (V.T a) q) * loc j (V.T b))) • adM (P.T a) (P.T b) := by
  have he (p : Index d) : entryBracket P.W P.W p = quadratic P.W p := by
    rw [entryBracket,quadratic,map_neg,ad_skew]
  simp only [mixed,he,quadratic_entry,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => reconstruct_pair i j W _ _ _ _

lemma spin_pair (hw : SpinInvariant V W) (i j : Fin n) (c a b : Fin N) :
    ntr (W * (loc i (adM (V.T a) (V.T c)) * loc j (V.T b))) =
      (Complex.I * (G.f a c b:ℂ)) * correlation W (V.T c) i j := by
  rw [ad_apply,V.comm]
  simp only [loc_smul,loc_sum,Matrix.smul_mul,Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,
    ntr_smul,ntr_sum,isotropic hw i j c,mul_ite,mul_zero,Finset.sum_ite_eq',
    mem_univ,ite_true,mul_assoc]

lemma mixed_eigen (hw : SpinInvariant V W) (i j : Fin n) (c : Fin N) :
    mixed W (V.T c) i j (entryBracket P.W P.W) =
      ((G.Cadj:ℂ) * correlation W (V.T c) i j) • P.T c := by
  have hV : P.Vector P.T := P.bracket
  have he : (∑ a, adM (P.T a) (adM (P.T a) (P.T c))) = (G.Cadj:ℂ) • P.T c := hV.eigen c
  rw [mixed_tensor,mul_comm,← smul_smul,← he]
  simp only [spin_pair hw,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [P.bracket a c,map_smul,map_sum]
  simp only [map_smul,Finset.smul_sum,smul_smul]
  exact sum_congr rfl fun b _ => by rw [mul_comm (correlation W _ _ _)]

open Kpz.ThermalCurrent.Quadratic

lemma scaled_mixed (hs : 1 ≤ s) (u : ℝ) (hw : SpinInvariant V W) (i j : Fin n) (c : Fin N) :
    let U := (((s:ℝ)/u:ℝ):ℂ) • leading P
    mixed W (V.T c) i j (entryBracket U U) =
      (-(G.Cadj:ℂ) / (u:ℂ)^2 * correlation W (V.T c) i j) • P.T c := by
  have he : (((s:ℝ)/u:ℝ):ℂ) • leading P = (Complex.I / (u:ℂ)) • P.W := by
    have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hs
    rw [leading,scaled,ite_eq_right (by decide : ¬ false = true),
      Complex.ofReal_div,Complex.ofReal_natCast,smul_smul,smul_smul]
    congr 1
    field_simp
  have hm (z : ℂ) :
      mixed W (V.T c) i j (entryBracket (z • P.W) (z • P.W)) =
      z^2 • mixed W (V.T c) i j (entryBracket P.W P.W) := by
    simp only [mixed,entryBracket,map_smul,ad_smul_left,Finset.smul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_comm (ntr _) z,smul_comm (ntr _) z,← mul_smul,sq]
  dsimp only
  rw [he,hm,mixed_eigen P hw,smul_smul,div_pow,Complex.I_sq]
  congr 1
  ring

end ResponsePair
end Kpz.ThermalRegister.Response

