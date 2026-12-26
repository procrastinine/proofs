import Kpz.ThermalOrder.Ends
import Kpz.ThermalOrder.Quiet
import Kpz.ThermalOrder.Spectral
import Kpz.ThermalOrder.Static
import Kpz.ThermalCurrent.Bond

/-!
# No ballistic spin transport from conserved ordered pairs

Suppose that independent conserved charges have mean zero and that some ordered sums of two of them, each with a local correction, change only at the ends of every long open chain. If the ranges of
their coefficient matrices span all charges, the current of each charge has no weight at frequency zero.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open scoped Topology

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι σ : Type} [Fintype ι] {D : ι → One d}

/-- The matrix of an ordered sum. -/
abbrev pairMatrix (c : ι × ι → ℝ) : Matrix ι ι ℝ := fun a b => c (a,b)

/-- A family of conserved ordered sums whose coefficient matrices have ranges that span all charges. The width of the corrections may depend on the member of the family. -/
def Ordered (η : Bond d) (D : ι → One d) (c : σ → ι × ι → ℝ) : Prop :=
  (∀ s, ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η D (c s) Z L R m) ∧ ⨆ s, LinearMap.range (pairMatrix (c s)).mulVecLin = ⊤

/-- The charge with given real coefficients. -/
def chargeOf (D : ι → One d) (v : ι → ℝ) : One d := ∑ a, (v a:ℂ)•D a

omit [NeZero d] in
theorem chargeOf_add (v w : ι → ℝ) : chargeOf D (v+w) = chargeOf D v+chargeOf D w := by
  simp only [chargeOf,Pi.add_apply,Complex.ofReal_add,add_smul,sum_add_distrib]

theorem chargeOf_conserves (h : Charges η β ψ D) (v : ι → ℝ) : η.Conserves (chargeOf D v) := by
  have h₁ (i : Fin 2) : loc i (chargeOf D v) = ∑ a, (v a:ℂ)•loc i (D a) := by
    simp only [chargeOf,Kpz.Lax.loc_sum,Kpz.Lax.loc_smul]
  rw [Bond.Conserves,h₁,h₁,← sum_add_distrib,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← smul_add,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg _ (h.conserved a)

theorem chargeOf_herm (h : Charges η β ψ D) (v : ι → ℝ) : (chargeOf D v)ᴴ = chargeOf D v := by
  rw [chargeOf,conjTranspose_sum]
  exact sum_congr rfl fun a _ => by rw [conjTranspose_smul,h.herm,RCLike.star_def,Complex.conj_ofReal]

theorem chargeOf_zero (h : Charges η β ψ D) (v : ι → ℝ) (n : ℕ) (x : Fin (n+1)) : gibbs (fieldEnergy η β ψ n) 1 (loc x (chargeOf D v)) = 0 := by
  simp only [chargeOf,Kpz.Lax.loc_sum,Kpz.Lax.loc_smul]
  rw [gibbs_sum]
  exact sum_eq_zero fun a _ => by rw [gibbs_smul,h.zero,mul_zero]

theorem chargeOf_trace (h : Charges η β ψ D) (v : ι → ℝ) : trace (chargeOf D v) = 0 := by
  rw [chargeOf,trace_sum]
  exact sum_eq_zero fun a _ => by rw [trace_smul,h.traceless,smul_zero]

/-- The total current of each charge is close to a time derivative. -/
theorem Ordered.smooth {c : σ → ι × ι → ℝ} (ho : Ordered η D c) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) (v : ι → ℝ) : Smooth η β ψ (chargeOf D v) := by
  have hv : v ∈ ⨆ s, LinearMap.range (pairMatrix (c s)).mulVecLin := ho.2 ▸ Submodule.mem_top
  refine Submodule.iSup_induction (motive:=fun v => Smooth η β ψ (chargeOf D v)) _ hv ?_ ?_ ?_
  · rintro s _ ⟨y,rfl⟩
    obtain ⟨w,m,Z,L,R,he⟩ := ho.1 s
    let G := h.field.limit β
    obtain ⟨B,hB⟩ := h.solve hD G y
    exact (he.local_form h.conserved).smooth h G y B hB
  · have : chargeOf D (0 : ι → ℝ) = 0 := by simp [chargeOf]
    rw [this]
    exact Smooth.zero h.field
  · intro v w hv hw
    rw [chargeOf_add]
    exact Smooth.add h.field hv hw

theorem chargeOf_single [DecidableEq ι] (i : ι) : chargeOf D (Pi.single i 1) = D i := by
  rw [chargeOf,sum_eq_single i (fun a _ ha => by rw [Pi.single_eq_of_ne ha,Complex.ofReal_zero,zero_smul]) (fun h => (h (mem_univ i)).elim),Pi.single_eq_same,Complex.ofReal_one,one_smul]

/-- The correlation of a nonzero combination of the charges is the limit of the spin functions of the open chains. -/
theorem Charges.correlation (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) {v : ι → ℝ} (hv : v ≠ 0) : ∃ (hc : η.Conserves (chargeOf D v)) (ht : trace (chargeOf D v) = 0) (hn : chargeOf D v ≠ 0),
    ∀ t x, Tendsto (polarSpin η β ψ (chargeOf D v) t x) atTop (𝓝 ((polarCharge η β h.field.conserved h.field.herm (chargeOf D v) hc ht hn).correlation.C t x)) := by
  have hn : chargeOf D v ≠ 0 := fun h₀ => hv (funext fun a => Fintype.linearIndependent_iff.mp hD v (by simpa only [chargeOf,Complex.coe_smul] using h₀) a)
  have ht := chargeOf_trace h v
  have hc := chargeOf_conserves h v
  let G := h.field.limit β
  exact ⟨hc,ht,hn,fun t x => G.polarSpin_limit _ hc (G.susceptibility_positive _ ht hn) (chargeOf_herm h v) (fun n => chargeOf_zero h v _ _) t x⟩

/-- The spatial increment of the spin function in the state with the field `ψ`, as in `physicalMoment`. The thermodynamic limit precedes the sum. -/
def polarMoment (η : Bond d) (β : ℝ) (ψ q : One d) (p t : ℝ) :=
  (∑' x : ℤ, |(x:ℝ)|^p*(limUnder atTop (polarSpin η β ψ q t x)-limUnder atTop (polarSpin η β ψ q 0 x)))/(∑' x : ℤ, limUnder atTop (polarSpin η β ψ q 0 x))

theorem polarMoment_zero (q : One d) (p t : ℝ) : polarMoment η β 0 q p t = physicalMoment η β q p t := by
  simp only [polarMoment,physicalMoment,polarSpin_zero]

theorem polarMoment_eq {q : One d} (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0)
    (hs : ∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 ((polarCharge η β hψ.conserved hψ.herm q hc ht hn).correlation.C t x))) (p t : ℝ) :
    polarMoment η β ψ q p t = (polarCharge η β hψ.conserved hψ.herm q hc ht hn).correlation.moment p t := by
  simp_rw [polarMoment,fun t x => (hs t x).limUnder_eq]
  rw [Correlation.moment_eq]
  rfl

/-- The conclusion that a conserved charge has no ballistic transport in the thermal state with the field `ψ`. The spin function in the first line is the limit of the open chains. The current of the charge has no weight at frequency zero,
the second moment of the charge grows more slowly than the square of the time, the response of the current grows more slowly than the time, and the normalized correlation tends to one at wave
numbers inversely proportional to the time. -/
def Subballistic (η : Bond d) (β : ℝ) (ψ q : One d) : Prop :=
  ∃ (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0), let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
    (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (A.correlation.C t x))) ∧ A.spectrum.symm.Quiet ∧ A.spectrum.symm.I 0 {0} = 0 ∧
    Tendsto (fun t => polarMoment η β ψ q 2 t/t^2) atTop (𝓝 0) ∧ Tendsto (fun T => A.spectrum.symm.diffusivity T/T) atTop (𝓝 0) ∧
    ∀ ξ, Tendsto (fun L => A.correlation.transform (ξ/L) L) atTop (𝓝 1)

/-- **No ballistic weight from conserved ordered pairs**, for every nonzero combination of the charges. -/
theorem no_ballistic_weight {c : σ → ι × ι → ℝ} (ho : Ordered η D c) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) {v : ι → ℝ} (hv : v ≠ 0) : Subballistic η β ψ (chargeOf D v) := by
  obtain ⟨hc,ht,hn,hs⟩ := h.correlation hD hv
  let G := h.field.limit β
  let A := polarCharge η β h.field.conserved h.field.herm (chargeOf D v) hc ht hn
  have hp := G.susceptibility_positive _ ht hn
  have hq : A.spectrum.symm.Quiet := fun ε B hε hB => (ho.smooth h hD v).mass G hc hp (chargeOf_herm h v) hε hB
  refine ⟨h.field,hc,ht,hn,hs,hq,hq.atom,?_,hq.response,hq.transform A.transform⟩
  exact (hq.second A.transform).congr fun t => by rw [polarMoment_eq h.field hc ht hn hs]

variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d}

/-- The structure constants of a simple Lie algebra satisfy the condition on the ranges. -/
theorem structure_span (𝔤 : LieAlg N) : ⨆ a, LinearMap.range (pairMatrix fun p => 𝔤.f a p.1 p.2).mulVecLin = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h : v = ∑ a, (pairMatrix fun p => 𝔤.f a p.1 p.2).mulVecLin fun e => 𝔤.Cadj⁻¹*∑ b, 𝔤.f a b e*v b := by
    funext g
    rw [Finset.sum_apply]
    change v g = ∑ a, ∑ e, 𝔤.f a g e*(𝔤.Cadj⁻¹*∑ b, 𝔤.f a b e*v b)
    have h₁ : ∑ a, ∑ e, 𝔤.f a g e*(𝔤.Cadj⁻¹*∑ b, 𝔤.f a b e*v b) = 𝔤.Cadj⁻¹*∑ b, (∑ a, ∑ e, 𝔤.f a g e*𝔤.f a b e)*v b := by
      simp only [mul_sum,sum_mul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun e _ => by ring
    rw [h₁]
    simp only [𝔤.casimir,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    rw [← mul_assoc,inv_mul_cancel₀ 𝔤.Cadj_pos.ne',one_mul]
  rw [h]
  exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a ⟨_,rfl⟩

theorem act_single (V : Rep 𝔤 (Fin d)) (b : Fin N) : V.act (Pi.single b 1) = V.T b := by
  rw [Rep.act,sum_eq_single b (fun a _ ha => by rw [Pi.single_eq_of_ne ha,Complex.ofReal_zero,zero_smul]) (fun h => (h (mem_univ b)).elim),Pi.single_eq_same,Complex.ofReal_one,one_smul]

/-- The generators of a nonzero representation are linearly independent. -/
theorem spin_independent {v : Fin N → ℝ} (hv : V.act v ≠ 0) : LinearIndependent ℝ V.T := by
  have hT : V.cT ≠ 0 := by
    intro h₀
    refine hv (sum_eq_zero fun b _ => ?_)
    have h₁ := V.trace_orth b b
    rw [ite_eq_left rfl,h₀,Complex.ofReal_zero] at h₁
    by_contra h₂
    have h₃ : V.T b ≠ 0 := fun h₃ => h₂ (by rw [h₃,smul_zero])
    have := spin_trace_pos (V.herm b) h₃
    rw [h₁,Complex.zero_re] at this
    exact lt_irrefl _ this
  rw [Fintype.linearIndependent_iff]
  intro w hw a
  have h₁ : ntr (V.T a*∑ b, w b•V.T b) = 0 := by rw [hw,mul_zero,ntr,trace_zero,mul_zero]
  rw [mul_sum,ntr_sum,sum_congr rfl fun b _ => by rw [← Complex.coe_smul,Matrix.mul_smul,ntr_smul,V.trace_orth]] at h₁
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true] at h₁
  exact_mod_cast (mul_eq_zero.mp h₁).resolve_right (Complex.ofReal_ne_zero.mpr hT)

/-- The spins of an invariant interaction are conserved and have mean zero at all temperatures. -/
theorem spin_charges (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) (β : ℝ) : Charges η β 0 V.T :=
  Charges.plain V.herm (fun i => act_single V i ▸ invariant_conserves he hi _) fun i n x => act_single V i ▸ gibbs_loc_act he hi 0 x _ β

/-- For an invariant interaction of spins in a representation of a simple Lie algebra it suffices that the antisymmetric ordered pairs of spins are conserved after a local correction. The means
vanish by symmetry at all temperatures. -/
theorem spin_no_ballistic (he : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) (ho : ∀ a, ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (fun p => 𝔤.f a p.1 p.2) Z L R m)
    {v : Fin N → ℝ} (hv : V.act v ≠ 0) (β : ℝ) : Subballistic η β 0 (V.act v) :=
  no_ballistic_weight ⟨ho,structure_span 𝔤⟩ (spin_charges he hi β) (spin_independent hv) fun h₀ => hv (by rw [h₀,V.act_zero])

end Kpz.ThermalOrder
