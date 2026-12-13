module

public import Squeezing.FieldGroundHigh
public import Squeezing.FieldGroundPlanarBonds
public import Squeezing.WardMoments

@[expose] public section

/-!
# A uniform high-field obstruction for local spins

For any sum of terms with bounded support and bounded total norm
incident to a site, the squeezing cost in a field ground vector is at
least one minus a size-independent constant divided by the field. The
interaction need not conserve spin or have any spectral gap.
-/

noncomputable section
namespace Squeezing.FieldGround.High
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture FieldRotation
  Layers SpinTraces HybridCasimir CollectiveTraces OAT
open scoped InnerProductSpace

variable {N k : ℕ} {H : Op N} {e h q J u v w : ℝ} {ψ : Space N}

theorem pauli_term {A : Single} (ha : Pauli A) (c : ℝ) (hk : 1 ≤ k) :
    Interaction ((c:ℂ) • halfSpin N A) k (|c|/2) := by
  let L := fun i : Fin N => (c:ℂ) • ((1/2:ℂ) • localOp A i)
  have he : (c:ℂ) • halfSpin N A = ∑ i, L i := by
    rw [halfSpin,sumLocal,Finset.smul_sum,Finset.smul_sum]
  rw [he]
  apply Interaction.of_sum L (fun i => {i}) (fun _ => |c|/2)
  · exact fun i => .smul _ (.smul _ (.site _ (Finset.mem_singleton_self _)))
  · intro i
    rw [show L i = (c:ℂ) • ((1/2:ℂ) • localOp A i) by rfl,norm_smul,norm_smul,
      Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (ha i).2 (abs_nonneg c)]
  · simpa using! (fun _ : Fin N => hk)
  · exact fun _ => Finset.singleton_nonempty _
  · positivity
  intro x
  simp

theorem spin_interaction (N : ℕ) (hu : u^2+v^2+w^2=1) :
    Interaction (spin (N:=N) u v w) 1 1 := by
  rw [spin_components,x_halfSpin,jy,y_halfSpin,z_halfSpin]
  refine ((pauli_term x_pauli u le_rfl).add
    ((pauli_term y_pauli v le_rfl).add (pauli_term z_pauli w le_rfl))).grow ?_
  have h (x : ℝ) : 2*|x| ≤ 1+x^2 := by nlinarith only [sq_nonneg (|x|-1),sq_abs x]
  linarith only [hu,h u,h v,h w]

theorem bare_interaction (N : ℕ) (hk : 1 ≤ k) (hh : 0 ≤ h) :
    Interaction (bare N h) k (h/2) := by
  simpa only [bare,x_halfSpin,Complex.ofReal_neg,abs_neg,abs_of_nonneg hh] using!
    pauli_term (N:=N) x_pauli (-h) hk

def constant (k : ℕ) (J : ℝ) : ℝ :=
  6*(2*J+4*((k:ℝ)+1)*J)+2*(3*localityFactor k*J)

theorem constant_nonneg (k : ℕ) (hJ : 0 ≤ J) : 0 ≤ constant k J := by
  unfold constant localityFactor
  positivity

/-- A quantitative converse at large fields. Every perpendicular
direction has cost at least 1−constant(k,J)/h, uniformly in volume. -/
theorem local_readout (a : Interaction H k J) (hk : 1 ≤ k)
    (g : Ground (field H (jx N) h) e ψ) (hn : 0 < (N:ℝ)) (hh : 0 < h)
    (hw : squeezeWitness ψ q) :
    h ≤ constant k J + h*q := by
  have hJ := a.positive
  rcases le_total h (2*J) with ht|ht
  · have hq := (readout_cost hw).1
    unfold constant
    linarith only [ht,hJ,show 0 ≤ 4*((k:ℝ)+1)*J by positivity,
      mul_nonneg (localityFactor_nonneg k) hJ,mul_nonneg hh.le hq]
  have hb := bare_interaction N hk hh.le
  have hg := (a.add hb).grow (show J+h/2 ≤ h by linarith only [ht])
  refine readout (K:=J) (D:=4*((k:ℝ)+1)*J) (L:=3*localityFactor k*J)
    g hn hh hJ (by positivity) (by unfold localityFactor; positivity)
    a.norm (fun _ _ _ hu => (spin_interaction N hu).double a) ?_ hw
  intro u v w hu
  rw [split]
  exact (spin_interaction N hu).third_difference a
    (hb.grow (by linarith only [hh])) hg

theorem sum_readout {ι : Type*} [Fintype ι] (X : ι → Op N)
    (S : ι → Finset (Fin N)) (p : ι → ℝ) (hk : 1 ≤ k)
    (hx : ∀ i, Supported (S i) (X i)) (hp : ∀ i, ‖X i‖ ≤ p i)
    (hs : ∀ i, (S i).card ≤ k) (hne : ∀ i, (S i).Nonempty)
    (hJ : 0 ≤ J) (hj : OnSite S p J)
    (g : Ground (field (∑ i, X i) (jx N) h) e ψ) (hn : 0 < (N:ℝ)) (hh : 0 < h)
    (hw : squeezeWitness ψ q) :
    h ≤ constant k J + h*q :=
  local_readout (Interaction.of_sum X S p hx hp hs hne hJ hj) hk g hn hh hw

end Squeezing.FieldGround.High
