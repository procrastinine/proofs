import Kpz.ThermalCurrent.Contraction
import Kpz.ThermalState.MarginalSpin

/-!
# A symmetry test for the mean of the current

Both the physical cell and the moving spin may decompose as direct
sums. It suffices to write the measured direction as a sum of
commutators with generators that commute with the interaction and
rotate through the gate.
-/

noncomputable section
open Matrix Finset Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n m N : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] {R : Gate α d}
    {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)} {h : Two d}
    {P : Obs d n} {q : One d} {T : Fin N → One d} {B : Fin N → Matrix α α ℂ}

/-- The scalar permits a Casimir identity in an arbitrary normalization. -/
def CommutatorDirection (B : Fin N → Matrix α α ℂ) (Q : Matrix α α ℂ) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ ∃ Z : Fin N → Matrix α α ℂ, ∑ i, adM (B i) (Z i) = a • Q

theorem CommutatorDirection.of_act (A : Rep G α) (v : Fin N → ℝ) :
    CommutatorDirection A.T (A.act v) :=
  ⟨G.Cadj,Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne',
    fun i => adM (A.T i) (A.act v), A.cas_act v⟩

/-- The same rotations act on a physical cell and on the register.
No irreducibility or choice of a simple Lie algebra is required. -/
structure ConservedRotations (η : Bond d) (R : Gate α d) (T : Fin N → One d)
    (B : Fin N → Matrix α α ℂ) : Prop where
  conserved : ∀ i, η.Conserves (T i)
  rotates : ∀ i, Commute R.R (auxHom α _ (B i) + siteHom α _ (T i))

def CurrentSymmetry (η : Bond d) (q : One d) (R : Gate α d) : Prop :=
  ∃ (N : ℕ) (T : Fin N → One d) (B : Fin N → Matrix α α ℂ),
    ConservedRotations η R T B ∧ CommutatorDirection T q

theorem ConservedRotations.current (h : ConservedRotations η R T B)
    (hq : CommutatorDirection T q) : CurrentSymmetry η q R :=
  ⟨_,_,_,h,hq⟩

theorem CurrentSymmetry.of_rotates (he : η.h = toCfg h) (hi : Invariant V h)
    (hr : Rotates R A V) (v : Fin N → ℝ) : CurrentSymmetry η (V.act v) R :=
  ⟨_,V.T,A.T,⟨invariant_conserves_basis he hi,hr⟩,CommutatorDirection.of_act V v⟩

/-- Invariance under all one-site rotations shared by the interaction and gate. -/
def RotationInvariant (η : Bond d) (R : Gate α d) (D : Obs d n) :=
  ∀ (p : One d) (U : Matrix α α ℂ), η.Conserves p →
    Commute R.R (auxHom α _ U + siteHom α _ p) → Commute D (sumSpin p n)

namespace RotationInvariant

lemma mul {D : Obs d n} (hP : RotationInvariant η R P) (hD : RotationInvariant η R D) :
    RotationInvariant η R (P*D) := fun p U hc hr => (hP p U hc hr).mul_left (hD p U hc hr)

lemma loc_zero (hP : RotationInvariant η R P) (h : CurrentSymmetry η q R) (i : Fin n) :
    ntr (P * loc i q) = 0 := by
  obtain ⟨k,T,B,H,a,ha,Z,hZ⟩ := h
  have hz : ntr (P * loc i (∑ j, adM (T j) (Z j))) = 0 := by
    rw [loc_sum, Finset.mul_sum, ntr_sum]
    apply sum_eq_zero
    intro j _
    have hp := hP _ _ (H.conserved j) (H.rotates j)
    rw [← total_ad, ad_apply, Matrix.mul_sub, ntr_sub, ← Matrix.mul_assoc,
      show (∑ l : Fin n, loc l (T j)) = sumSpin (T j) n from rfl, hp.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc P, ntr_mul_comm (sumSpin (T j) n), sub_self]
  rw [hZ,loc_smul, Matrix.mul_smul, ntr_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

lemma tensor {D : Obs d m} (hP : RotationInvariant η R P) (hD : RotationInvariant η R D) :
    RotationInvariant η R (Block.tensor P D) := by
  intro p U hc hr
  have hl : Commute (front n m P) (front n m (sumSpin p n)) := by
    rw [commute_iff_eq, ← front_mul, ← front_mul, (hP _ _ hc hr).eq]
  have h' : Commute (back n m D) (back n m (sumSpin p m)) := by
    rw [commute_iff_eq, ← back_mul, ← back_mul, (hD _ _ hc hr).eq]
  rw [tensor_eq, split_spin]
  exact (hl.mul_left (commute_parts _ _).symm).add_right ((commute_parts _ _).mul_left h')

lemma marginal {o k : ℕ} (hP : RotationInvariant η R P) (h : o+k ≤ n) :
    RotationInvariant η R (Block.marginal o k P) := by
  intro p U hc hr
  rw [commute_iff_eq]
  apply ext_word
  intro x
  have he : ntr (P * padL d 0 n o k (adM (sumSpin p k) (word x 0 k))) = 0 := by
    rw [← window_ad _ _ h,ntr_ad_comm,(hP p U hc hr).eq,sub_self]
  rw [← marginal_eval,ntr_ad_comm] at he
  exact sub_eq_zero.mp he

lemma free (η : Bond d) (R : Gate α d) (β : ℝ) (n : ℕ) :
    RotationInvariant η R (freeState η β n) :=
  fun _ _ hc _ => (commute_weight _ _ (η.HZ_comm_total hc 0 n)).smul_left _

lemma mark (η : Bond d) (R : Gate α d) (β : ℝ) (b : Mark) :
    RotationInvariant η R (Mark.matrix η β b) := by
  have heq (D : Segment d) (hD : RotationInvariant η R D.mat) {n : ℕ} (h : D.len = n) :
      RotationInvariant η R (D.atLength n) := by
    subst n; simpa [Segment.atLength] using hD
  have h (j : ℕ) : RotationInvariant η R (interval η β j).mat :=
    fun _ _ hc _ => state_invariant η β hc j
  refine heq _ ?_ (Mark.length η β b)
  rcases b with ⟨i,j⟩|⟨i,j⟩
  · exact h _
  · exact (h i).tensor (h j)

theorem current_zero (hp : RotationInvariant η R P) (h : CurrentSymmetry η q R)
    {i : ℕ} (hi : i+2 ≤ n) :
    ntr (P * padL d 0 n i 2 (η.jcur2 q)) = 0 := by
  let D := padL d 0 n i 2 η.h
  have hd : RotationInvariant η R D := by
    intro p U ha _
    have hc := η.bondF_comm_total ha 0 n i
    rw [Bond.bondF, dite_eq_left (by omega), sub_zero, Int.toNat_natCast] at hc
    exact hc
  let j : Fin n := ⟨i+1, by omega⟩
  rw [Bond.jcur2, map_smul, map_sub, padL_mul hi, padL_mul hi,
    padL_loc hi 0 1 j (by simp [j]), Matrix.mul_smul, ntr_smul, Matrix.mul_sub, ntr_sub]
  change Complex.I * (ntr (P * (D * loc j q)) - ntr (P * (loc j q * D))) = 0
  rw [← Matrix.mul_assoc, (hp.mul hd).loc_zero h, ← Matrix.mul_assoc, ntr_mul_comm _ D,
    ← Matrix.mul_assoc, (hd.mul hp).loc_zero h, sub_zero, mul_zero]

end RotationInvariant

theorem CurrentSymmetry.mark_zero (h : CurrentSymmetry η q R) (β : ℝ) (b : Mark) :
    ntr (Mark.matrix η β b * padL d 0 (Mark.width b) (Mark.left b) 2 (η.jcur2 q)) = 0 :=
  (RotationInvariant.mark η R β b).current_zero h (by unfold Mark.width; omega)

end Kpz.ThermalTransport
