import Kpz.ThermalCurrent.SparseRotation
import Kpz.ThermalCurrent.VertexQuadratic

/-!
# A spin generator with nearly commuting coefficients

To compare a rotation on several sites with the one-site action we
will use a local infinitesimal generator. Its coefficients act on
the auxiliary spin and need to nearly commute with the rotating gate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Sparse

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {R X Y : PairM α (Fin d)} {A B : Mat α} {ε C D : ℝ}

structure Coefficient (R : PairM α (Fin d)) (ε C : ℝ) (A : Mat α) : Prop where
  scale : 0 ≤ ε
  bound : ‖A‖ ≤ C
  comm : ‖adM R (auxHom α _ A)‖ ≤ ε*C

namespace Coefficient

lemma nonneg (h : Coefficient R ε C A) : 0 ≤ C := (norm_nonneg _).trans h.bound

lemma mono (h : Coefficient R ε C A) (hd : C ≤ D) : Coefficient R ε D A :=
  ⟨h.scale,h.bound.trans hd,h.comm.trans (mul_le_mul_of_nonneg_left hd h.scale)⟩

lemma zero (R : PairM α (Fin d)) (he : 0 ≤ ε) (hc : 0 ≤ C) :
    Coefficient R ε C 0 :=
  ⟨he,by simpa,by simpa using mul_nonneg he hc⟩

lemma one [Nonempty α] (R : PairM α (Fin d)) (he : 0 ≤ ε) :
    Coefficient R ε 1 1 :=
  ⟨he,(norm_one).le,by simp [ad_apply,he]⟩

lemma add (h : Coefficient R ε C A) (k : Coefficient R ε D B) :
    Coefficient R ε (C+D) (A+B) := by
  refine ⟨h.scale,(norm_add_le ..).trans (add_le_add h.bound k.bound),?_⟩
  rw [map_add,map_add,mul_add]
  exact (norm_add_le ..).trans (add_le_add h.comm k.comm)

lemma smul (h : Coefficient R ε C A) (z : ℂ) : Coefficient R ε (‖z‖*C) (z • A) := by
  refine ⟨h.scale,by rw [norm_smul]; gcongr; exact h.bound,?_⟩
  rw [map_smul,map_smul,norm_smul,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h.comm (norm_nonneg _)

lemma mul (h : Coefficient R ε C A) (k : Coefficient R ε D B) :
    Coefficient R ε (2*C*D) (A*B) := by
  have hc := h.nonneg
  have hd := k.nonneg
  refine ⟨h.scale,(norm_mul_le ..).trans ?_,?_⟩
  · gcongr
    · exact h.bound.trans (by linarith)
    exact k.bound
  rw [map_mul,ad_mul]
  refine (norm_add_le ..).trans ((add_le_add ((norm_mul_le ..).trans
    (mul_le_mul h.comm ((norm_register _).trans k.bound) (norm_nonneg _) (mul_nonneg h.scale hc)))
    ((norm_mul_le ..).trans (mul_le_mul ((norm_register _).trans h.bound) k.comm
      (norm_nonneg _) hc))).trans_eq (by ring))

lemma sum {ι : Type} {f : ι → Mat α} {u : ι → ℝ} {S : Finset ι} (he : 0 ≤ ε)
    (h : ∀ j ∈ S, Coefficient R ε (u j) (f j)) :
    Coefficient R ε (∑ j ∈ S, u j) (∑ j ∈ S, f j) := by
  refine ⟨he,norm_sum_le_of_le _ fun j hj => (h j hj).bound,?_⟩
  rw [map_sum,map_sum,Finset.mul_sum]
  exact norm_sum_le_of_le _ fun j hj => (h j hj).comm

end Coefficient

open Quadratic

structure NearSpin (V : Rep G (Fin d)) (R : PairM α (Fin d)) (ε C : ℝ)
    (X : PairM α (Fin d)) : Prop where
  scale : 0 ≤ ε
  nonneg : 0 ≤ C
  approx : ∃ H : Fin N → Mat α, (∀ a, Coefficient R ε C (H a)) ∧
    ‖X - Quadratic.coupling V H‖ ≤ ε*C

namespace NearSpin

lemma mono (h : NearSpin V R ε C X) (hd : C ≤ D) : NearSpin V R ε D X := by
  obtain ⟨H,hH,he⟩ := h.approx
  exact ⟨h.scale,h.nonneg.trans hd,H,fun a => (hH a).mono hd,
    he.trans (mul_le_mul_of_nonneg_left hd h.scale)⟩

lemma linear (V : Rep G (Fin d)) (he : 0 ≤ ε) (hc : 0 ≤ C)
    {H : Fin N → Mat α} (h : ∀ a, Coefficient R ε C (H a)) :
    NearSpin V R ε C (Quadratic.coupling V H) :=
  ⟨he,hc,H,h,by simpa using mul_nonneg he hc⟩

lemma error (V : Rep G (Fin d)) (R : PairM α (Fin d))
    (he : 0 ≤ ε) (hc : 0 ≤ C) (hx : ‖X‖ ≤ ε*C) : NearSpin V R ε C X := by
  refine ⟨he,hc,fun _ => 0,fun _ => .zero R he hc,?_⟩
  simpa only [Quadratic.coupling,zero_kronecker,sum_const_zero,sub_zero] using hx

lemma add (h : NearSpin V R ε C X) (k : NearSpin V R ε D Y) :
    NearSpin V R ε (C+D) (X+Y) := by
  obtain ⟨H,hH,he⟩ := h.approx
  obtain ⟨F,hF,hf⟩ := k.approx
  refine ⟨h.scale,add_nonneg h.nonneg k.nonneg,fun a => H a + F a,fun a => (hH a).add (hF a),?_⟩
  have ha := (norm_add_le ..).trans (add_le_add he hf)
  rw [sub_add_sub_comm,← mul_add] at ha
  simpa only [Quadratic.coupling,add_kronecker,sum_add_distrib] using ha

lemma smul (h : NearSpin V R ε C X) (z : ℂ) : NearSpin V R ε (‖z‖*C) (z • X) := by
  obtain ⟨H,hH,he⟩ := h.approx
  refine ⟨h.scale,mul_nonneg (norm_nonneg _) h.nonneg,fun a => z • H a,
    fun a => (hH a).smul _,?_⟩
  simp only [Quadratic.coupling,smul_kronecker,← Finset.smul_sum,← smul_sub,norm_smul,
    mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

lemma sub (h : NearSpin V R ε C X) (k : NearSpin V R ε D Y) :
    NearSpin V R ε (C+D) (X-Y) := by
  simpa only [show ‖(-1:ℂ)‖ = 1 by norm_num,one_mul,neg_one_smul,sub_eq_add_neg] using
    h.add (k.smul (-1))

lemma aux (h : NearSpin V R ε C X) (k : Coefficient R ε D A) :
    NearSpin V R ε (2*D*C) (auxHom α _ A * X) := by
  obtain ⟨H,hH,he⟩ := h.approx
  have hc := h.nonneg
  have hd := k.nonneg
  have hε := h.scale
  refine ⟨h.scale,by positivity,fun a => A * H a,fun a => k.mul (hH a),?_⟩
  have hs : Quadratic.coupling V (fun a => A*H a) = auxHom α _ A * Quadratic.coupling V H := by
    simp only [Quadratic.coupling,auxHom_apply,Finset.mul_sum,← mul_kronecker_mul,one_mul]
  rw [hs,← Matrix.mul_sub]
  refine (norm_mul_le ..).trans ((mul_le_mul ((norm_register _).trans k.bound)
    he (norm_nonneg _) hd).trans ?_)
  nlinarith [mul_nonneg (mul_nonneg hε hd) hc]

lemma sum {ι : Type} {f : ι → PairM α (Fin d)} {u : ι → ℝ} {S : Finset ι}
    (he : 0 ≤ ε) (h : ∀ j ∈ S, NearSpin V R ε (u j) (f j)) :
    NearSpin V R ε (∑ j ∈ S, u j) (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact error _ _ he le_rfl (by simp)
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end NearSpin

end Kpz.ThermalCurrent.Sparse

