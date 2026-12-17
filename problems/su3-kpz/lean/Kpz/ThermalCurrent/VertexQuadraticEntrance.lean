import Kpz.ThermalCurrent.VertexQuadraticLocal

/-!
# Loss of the entrance perturbation

Condition on the complete blocks around a second bond far between
the entrance and the test. On the free interval beyond those blocks
the centered test tends to zero. Uniform localization and contractivity
then give the same conclusion for the perturbed state. The normalization
is the only factor that survives for a general test.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}


open Filter Topology Kpz.Rows.Finite
variable [Nonempty α] {D : ∀ n : ℕ, Joint α d n} {C : ℝ} {δ : ℕ → ℝ}

/-- A free sweep forgets its input density. -/
def Forgets (η : Bond d) (β : ℝ) (R : Gate α d) (ρ : Mat α) : Prop :=
  ∀ X, Tendsto (fun n => contract (freeState η β n) (registerSweep R X n))
    atTop (𝓝 (ntr (ρ*X) • 1))

def receive (D : ∀ n : ℕ, Joint α d n) (R : Gate α d) (X : Mat α) (n : ℕ) :
    Obs d n →ₗ[ℂ] ℂ :=
  tested (D n * registerSweep R X n)

namespace Localized

variable (h : Localized D C δ)
include h

lemma receive_norm (R : Gate α d) (X : Mat α) (P : Segment d) :
    ‖receive D R X P.len P.mat‖ ≤ C * ‖X‖ :=
  (tested_bound P.nonneg P.normalized _).trans ((norm_mul_le ..).trans
    (mul_le_mul (h.bound _) (norm_spin R X _) (norm_nonneg _) h.nonneg))

lemma separated (R : Gate α d) (X : Mat α) (P Q : Segment d) (hp : 1 ≤ P.len) :
    ‖receive D R X (P.join Q).len (P.join Q).mat‖ ≤
      δ P.len * ‖X‖ + C * ‖contract Q.mat (registerSweep R X Q.len)‖ := by
  let M := pad (P.len+Q.len) 0 (D P.len) * registerSweep R X (P.len+Q.len)
  have ht := tested_dist (P.join Q).nonneg (P.join Q).normalized
    (D (P.len+Q.len) * registerSweep R X (P.len+Q.len)) M
  rw [dist_eq_norm] at ht
  refine (norm_le_norm_sub_add _ (tested M (P.join Q).mat)).trans
    (add_le_add (ht.trans ?_) ?_)
  · change ‖D (P.len+Q.len) * registerSweep R X (P.len+Q.len) - M‖ ≤ _
    dsimp only [M]
    rw [← Matrix.sub_mul]
    exact (norm_mul_le ..).trans (mul_le_mul (h.tail hp (Nat.le_add_right _ _))
      (norm_spin R X _) (norm_nonneg _) ((norm_nonneg _).trans (h.tail hp (Nat.le_add_right _ Q.len))))
  · change ‖tested _ (tensor P.mat Q.mat)‖ ≤ _
    rw [tested_apply,show M = _ from rfl,compose]
    exact (trace_bound _).trans ((contract_norm P.nonneg P.normalized _).trans
      ((norm_mul_le ..).trans (mul_le_mul (h.bound _) (norm_spin R _ _) (norm_nonneg _) h.nonneg)))

lemma separated_zero {P : ℕ → Segment d} {k : ℕ → ℕ}
    (hp : Tendsto (fun n => (P n).len) atTop atTop) (hk : Tendsto k atTop atTop)
    (hx : Tendsto (fun n => contract (freeState η β n) (registerSweep R X n)) atTop (𝓝 0)) :
    Tendsto (fun n => receive D R X ((P n).join (Block.free η β (k n))).len
      ((P n).join (Block.free η β (k n))).mat) atTop (𝓝 0) := by
  have hb := ((h.limit.comp hp).mul_const ‖X‖).add ((hx.comp hk).norm.const_mul C)
  rw [zero_mul,norm_zero,mul_zero,add_zero] at hb
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb)
  filter_upwards [hp.eventually (eventually_ge_atTop 1)] with n hn
  exact h.separated R X (P n) (Block.free η β (k n)) hn

theorem centered (S : Scale (Z η β))
    (hx : Tendsto (fun n => contract (freeState η β n) (registerSweep R X n)) atTop (𝓝 0)) :
    Tendsto (fun n => receive D R X n (freeState η β n)) atTop (𝓝 0) := by
  let l : ℕ → ℕ := fun n => n/2
  let r : ℕ → ℕ := fun n => n - n/2
  have hl : Tendsto l atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    dsimp [l]; omega
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    dsimp [r]; omega
  have h₀ := h.nonneg
  have hc : 0 ≤ C * ‖X‖ := by positivity
  have he := free_mark_limit η β S (fun _ => receive D R X) (g := fun _ => 0) (k := 0) hl hr hc
    (fun n m _ _ => by rw [pow_zero,mul_one]; exact h.receive_norm R X _) (fun m => by
      let P := fun n : ℕ =>
        (Block.free η β (l n - Mark.left m)).join (Mark.segment η β m)
      have hp : Tendsto (fun n => (P n).len) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_add_right _ (Mark.segment η β m).len)
          ((tendsto_sub_atTop_nat (Mark.left m)).comp hl)
      have hz := h.separated_zero hp ((tendsto_sub_atTop_nat (Mark.right m)).comp hr) hx
      refine hz.congr' (Eventually.of_forall fun n => ?_)
      exact congrArg (fun Q : Segment d => receive D R X Q.len Q.mat)
        (Segment.join_assoc _ _ _))
  apply (tendsto_add_atTop_iff_nat 2).mp
  have ht (n : ℕ) : l n + r n = n := by dsimp [l,r]; omega
  simp only [mul_zero,tsum_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (fun k => receive D R X k (freeState η β k)) (congrArg (· + 2) (ht n))

theorem receive_limit (S : Scale (Z η β)) (hm : Forgets η β R ρ)
    {z : ℂ} (hz : Tendsto (mass η β D) atTop (𝓝 z)) (X : Mat α) :
    Tendsto (fun n => receive D R X n (freeState η β n)) atTop (𝓝 (z*ntr (ρ*X))) := by
  let c := ntr (ρ*X)
  have he : Tendsto (fun n => contract (freeState η β n)
      (registerSweep R (X - c • 1) n)) atTop (𝓝 0) := by
    have hi := (hm X).sub (tendsto_const_nhds (x := c • (1 : Mat α)))
    change Tendsto _ _ (𝓝 (c • (1 : Mat α) - c • 1)) at hi
    rw [sub_self] at hi
    refine hi.congr' (Eventually.of_forall fun n => ?_)
    change Mixing.freeMap η β R n X - _ = Mixing.freeMap η β R n (X - c • 1)
    rw [map_sub,map_smul,Mixing.freeMap_one]
  have hf := (h.centered S he).add (hz.mul_const c)
  rw [zero_add] at hf
  refine hf.congr' (Eventually.of_forall fun n => ?_)
  simp only [receive,mass,tested_apply,registerSweep,map_sub,map_smul,map_one,Matrix.mul_one,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,R.Ug_unitary.1,ntr_sub,ntr_smul]
  ring

end Localized
end Endpoint
end Quadratic
end Kpz.ThermalCurrent
