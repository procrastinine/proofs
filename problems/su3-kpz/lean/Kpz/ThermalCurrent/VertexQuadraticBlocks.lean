import Kpz.ThermalCurrent.VertexQuadraticWeight

/-!
# The physical renewal maps preserve the full adjoint isotype
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {β u : ℝ}

open Kpz.Profile.Scatter.Gap

def singleton (R : Gate α d) : Module.End ℂ (Mat α) := channel R.R 1

lemma singleton_trace (R : Gate α d) (X : Mat α) : ntr (singleton R X) = ntr X := by
  rw [singleton,channel,LinearMap.comp_apply,contract_eq,map_one,one_mul,
    Kpz.LaxChain.ntr_trR,vcj_apply,ntr_mul_comm _ R.R,← Matrix.mul_assoc,
    R.unit_right,one_mul,← Kpz.LaxChain.ntr_trR,trR_kron_one]

/-- A unitary row in the same auxiliary space. The physical factor can be
a whole cell. Only the spin rotation and the loss at a tracial singleton
are needed in order to compare renewal channels at that scale. -/
structure Register (P : Quadratic V α s h) (p : ℕ) (u : ℝ) where
  U : Fin N → One p
  R : Gate α p
  rotate : ∀ a, Commute R.R (auxHom α _ (P.T a) + siteHom α _ (U a))
  loss : ∀ [Nonempty α] [NeZero p], 0 < N → 0 < V.cT → Rapid V s h u →
    ∀ {X}, X ∈ P.isotype → V.cT*G.Cadj * hn X^2 ≤
      96*u^2*(hn X^2 - hn (singleton R X)^2)

/-- Tracing out the physical factor after one site is an orthogonal projection
for the Hilbert-Schmidt norm. -/
lemma singleton_square [Nonempty α] (R : Gate α d) (X : Mat α) :
    (d:ℝ) * hn X^2 = (d:ℝ) * hn (singleton R X)^2 +
        hn (vcj R.R X - center (vcj R.R X))^2 := by
  have he : singleton R X = trR (vcj R.R X) := by
    rw [singleton,channel,LinearMap.comp_apply,contract_eq,map_one,one_mul]
  have hh : hn (vcj R.R X)^2 = (d:ℝ) * hn X^2 := by
    rw [vcj_apply,hn_mul_unitary_right R.unit_right,hn_mul_unitary_left R.unit_right,
      ← ip_self,← auxHom_apply,ip_aux,auxHom_apply,trR_kron_one,ip_self]
  have hc : hn (center (vcj R.R X))^2 = (d:ℝ)*hn (singleton R X)^2 := by
    rw [← ip_self,center_apply,ip_aux,auxHom_apply,trR_kron_one,ip_self,he]
  have hm := center_norm_sq (vcj R.R X)
  rwa [hh,hc] at hm

def base (u : ℝ) : P.Register d u where
  U := V.T
  R := P.gate u
  rotate := P.rotate u
  loss := by
    intro _ _ hN hv hr X hx
    have he := P.singleton_loss hN hv hr hx
    have hm := singleton_square (P.gate u) X
    change (d:ℝ) * hn X^2 = (d:ℝ) * hn (singleton (P.gate u) X)^2 +
      hn (P.residual u X)^2 at hm
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos d))
    linarith [congrArg (fun x : ℝ => 96*u^2*x) hm]

namespace Register
omit [NeZero d]
variable {P} {p : ℕ} [NeZero p] {η : Bond p} (F : P.Register p u)

def blockMap (η : Bond p) (β : ℝ) (j : ℕ) : Module.End ℂ (Mat α) :=
  channel F.R.Ug (state η β j)

lemma block_apply (η : Bond p) (β : ℝ) (j : ℕ) (X : Mat α) :
    F.blockMap η β j X = contract (state η β j) (registerSweep F.R X (j+1)) := rfl

theorem block_one (η : Bond p) (β : ℝ) (j : ℕ) : F.blockMap η β j 1 = 1 :=
  channel_one _ F.R.Ug_unitary.1 (state_normalized _ _ _)

theorem block_singleton (η : Bond p) (β : ℝ) (X : Mat α) :
    F.blockMap η β 0 X = channel F.R.R 1 X := by
  rw [F.block_apply,state_singleton,registerSweep,Gate.Ug_one,Gate.Rg,← thA_conjTranspose,
    ← thA_aux (0 : Fin 1) X,← map_mul,← map_mul,contract_vertex]
  change trR _ = contract _ _
  rw [contract_eq,map_one,one_mul]
  rfl

theorem block_schwarz (η : Bond p) (β : ℝ) (j : ℕ) (X : Mat α) :
    (F.blockMap η β j X)ᴴ * F.blockMap η β j X ≤ F.blockMap η β j (Xᴴ*X) := by
  rw [F.block_apply,F.block_apply,register_mul,register_star]
  exact contract_schwarz (state_positive _ _ _) (state_normalized _ _ _) _

theorem block_bound [Nonempty α] (η : Bond p) (β : ℝ) (j : ℕ) (X : Mat α) :
    ‖F.blockMap η β j X‖ ≤ ‖X‖ := by
  rw [F.block_apply]
  exact (contract_norm (state_positive _ _ _) (state_normalized _ _ _) _).trans (norm_spin _ _ _)

theorem block_symmetric (hc : ∀ a, η.Conserves (F.U a)) (β : ℝ) (j : ℕ) :
    P.MapsSpin P.T (F.blockMap η β j) := by
  intro a Z
  have hg (b : Fin N) := sweep_commutes (R:=F.R) (Q:=P.T b) (q:=F.U b)
    (F.rotate b) (j+1)
  unfold blockMap channel
  rw [LinearMap.comp_apply,LinearMap.comp_apply,vcj_adM (D:=fun b => sumSpin (F.U b) (j+1))
    F.R.Ug_unitary.1 F.R.Ug_unitary.2 (fun b => (hg b).eq)]
  exact contract_ad _ _ _ (state_invariant _ β (hc a) j)

end Register

abbrev blockMap (P : Quadratic V α s h) (η : Bond d) (β u : ℝ) (j : ℕ) :=
  (P.base u).blockMap η β j

variable {η : Bond d}

variable {P}

omit [NeZero d] in
lemma MapsSpin.apply {L : Module.End ℂ (Mat α)} (hL : P.MapsSpin P.T L)
    (hm : P.Vector M) : P.Vector (fun a => L (M a)) := by
  intro a b
  rw [← hL,hm,map_smul,map_sum]
  simp only [map_smul]

omit [NeZero d] in
theorem MapsSpin.preserves {L : Module.End ℂ (Mat α)} (hL : P.MapsSpin P.T L)
    (hx : X ∈ P.isotype) : L X ∈ P.isotype := by
  obtain ⟨M,hm,rfl⟩ := hx
  rw [map_sum]
  exact ⟨fun b a => L (M b a),fun b => hL.apply (hm b),rfl⟩

end Quadratic
end Kpz.ThermalCurrent
