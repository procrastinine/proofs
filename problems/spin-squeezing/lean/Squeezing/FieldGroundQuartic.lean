module

public import Squeezing.FieldGroundWellScale
public import Squeezing.OrderedQuartic

@[expose] public section

/-!
# Matched ordered magnets with a quartic axial penalty

The exchange graph can be signed. What matters for the field response
is an ordered central ground sector of the rotational magnet, which
follows here by comparing its Casimir with the polarized trial energy.
The comparison survives a positive change of energy units.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Axial Filter HybridQuench
  QuarticThermal
open scoped InnerProductSpace Topology

variable {N : ℕ} {H K : Op N} {E a c L s : ℝ} {v : Space N}

theorem positive_rescaling (g : Ground H E v) (hs : 0 < s) :
    Ground ((s:ℂ) • H) (s*E) v := by
  refine ⟨g.symmetric.smul (Complex.conj_ofReal s),g.unit,?_,?_⟩
  · rw [smul_apply,g.eigen,smul_smul,Complex.ofReal_mul]
  intro w
  rw [CollectiveTraces.expval_rsmul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.minimum w) hs.le

theorem WellComparison.rescale (w : WellComparison H K a c L) (hs : 0 < s) :
    WellComparison ((s:ℂ) • H) ((s:ℂ) • K) (s*a) (s*c) L := by
  refine ⟨mul_nonneg hs.le w.quadratic,mul_nonneg hs.le w.quartic,
    by rw [←mul_add]; exact mul_pos hs w.positive,w.factor,
    w.hermitian.smul (Complex.conj_ofReal s),w.invariant.scalar s,?_,?_,?_,?_⟩
  · intro hn
    obtain ⟨e,q,v,g,hz,hq,hx⟩ := w.ordered hn
    exact ⟨s*e,q,v,positive_rescaling g hs,hz,hq,hx⟩
  · intro v
    rw [CollectiveTraces.expval_rsmul,CollectiveTraces.expval_rsmul]
    linarith only [mul_le_mul_of_nonneg_left (w.lower v) hs.le]
  · intro v
    rw [CollectiveTraces.expval_rsmul,CollectiveTraces.expval_rsmul]
    linarith only [mul_le_mul_of_nonneg_left (w.upper v) hs.le]
  intro q v hz hq
  rw [CollectiveTraces.expval_rsmul,CollectiveTraces.expval_rsmul,w.central q v hz hq]
  unfold polynomial
  ring

variable {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ)

theorem quartic_base_order (hneg : Polarized.negativeMass J ≤ N/16) :
    CentralOrder (base l r J) 1 := by
  intro hn
  obtain ⟨E,q,v,g,hz,hq⟩ := central_ground (base_rotational l r J)
  have he : base l r J = reward (exchange l r J) (1/N) := by
    rw [base,reward,neg_div]
  have ht := magnet_order l r J hn zero_lt_one (by simpa using! hneg)
    (he ▸ g : Ground (reward (exchange l r J) (1/N)) E v) hz hq
  refine ⟨E,q,v,g,hz,hq,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  linarith only [ht]

theorem quartic_comparison (hn : 0 < (N:ℝ))
    (hneg : Polarized.negativeMass J ≤ N/16) {b : ℝ} (hb : 0 ≤ b) :
    WellComparison (magnet l r J b) (base l r J) (b/N) (1/(N:ℝ)^3) 1 := by
  have hp : potential N b = polynomial (b/N) (1/(N:ℝ)^3) := by
    funext m
    unfold potential polynomial
    ring
  rw [magnet,hp]
  exact (polynomial_well (by positivity) (by positivity) (by positivity)).comparison
    (base_rotational l r J) (quartic_base_order l r J hneg)

theorem quartic_cells (k : ℕ) :
    WellComparison ((cells 0).H k)
      (base (Dimers.left (k+4)) (Dimers.right (k+4)) (Dimers.weight (k+4)))
      0 (1/((cells 0).sites k:ℝ)^3) 1 := by
  have hn : 0 < ((64*(k+4):ℕ):ℝ) := by positivity
  have hm := Dimers.mass (k+4)
  have hw := quartic_comparison (Dimers.left (k+4)) (Dimers.right (k+4))
    (Dimers.weight (k+4)) hn (by linarith only [hn,hm]) (b:=0) le_rfl
  rw [zero_div] at hw
  exact hw

theorem quartic_family (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (s : ℕ → ℝ) (hs : ∀ k, 0 < s k) :
    let f := EnergyScale.rescale (cells 0) φ hφ s
    WellFamily f (fun _ => 0) (fun k => s k/(f.sites k:ℝ)^3) 1 := by
  exact Eventually.of_forall fun k => Or.inl ⟨_,by
    simpa only [mul_zero,mul_one_div] using! (quartic_cells (φ k)).rescale (hs k)⟩

end Squeezing.FieldGround
