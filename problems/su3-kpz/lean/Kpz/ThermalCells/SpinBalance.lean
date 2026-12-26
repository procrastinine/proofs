import Kpz.ThermalTransport.DetailedBalance
import Kpz.ThermalCells.Physical

/-!
# Detailed balance for the spin of a site

A site is a part of a cell. The correlation of a site at the momentum `k` is the correlation of the
sum of the spins of the cell with the phases `exp(-ikx)`, taken at the momentum `m k` of the cells.
Its adjoint is the same sum at the momentum `-k`. Detailed balance for cells therefore gives detailed
balance for sites.
-/

noncomputable section

open Matrix Filter MeasureTheory Kpz.ThermalState Kpz.Setting Kpz.CurrentBound Kpz.Rows
open Kpz.Rows.Finite Kpz.Yangian Kpz.Lax Kpz.LaxFamily
open scoped Topology ComplexConjugate InnerProductSpace Kronecker

namespace Kpz.ThermalTransport

variable {d m : ℕ} [NeZero d] [NeZero m] {η : Bond d} {β : ℝ}

lemma adjoint_spin {q : One d} (hq : qᴴ = q) : adjoint (spinDensity q) = spinDensity q :=
  eq_of_inBox (Eventually.of_forall fun n =>
    (inBox_adjoint _ _ _).trans (toMat_hermitian (qv_mem_Hset hq 0) _ _))

namespace Equilibrium
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (E : Equilibrium H)

/-- The sum over a cell with phases follows the dynamics of the cells. -/
lemma amplitude_deriv {a b : Fibres m H} (k : ℝ)
    (h : HasDerivAt (fun s => (E.induced m).U s a) b 0) :
    HasDerivAt (fun s => E.U s (amplitude a k)) (amplitude b k) 0 := by
  have h₁ (i : Fin m) : HasDerivAt (fun s => E.U s (a i)) (b i) 0 :=
    ((PiLp.proj 2 (fun _ : Fin m => H) i : Fibres m H →L[ℝ] H).hasFDerivAt.comp_hasDerivAt 0 h)
  have h₂ := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin m) _ => (h₁ i).fun_const_smul (ph k i.val)
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [amplitude,winding,map_sum,map_smul]

end Equilibrium

/-- **Detailed balance for a charge inside the cells.** The charge at the momentum `k` is represented
by a local observable of the cells, whose adjoint represents the momentum `-k`. -/
theorem Charge.balanced (G : GibbsLimit η β) (A : Charge (G.equilibrium.induced m))
    {v : ℝ → Loc d} (hv : ∀ k, G.form.embed (v k) = Equilibrium.amplitude A.q k)
    (hs : ∀ k, adjoint (v k) = v (-k)) : A.spectrum.Balanced := by
  obtain ⟨M,hM,hb⟩ := A.spectrum.currentBound
  have hχ := A.correlation.χ_pos
  have h₁ (k t : ℝ) : (G.equilibrium.induced m).phi A.q A.q k t =
      G.equilibrium.phi (G.form.embed (v k)) (G.form.embed (v k)) (m*k) t := by
    rw [G.equilibrium.induced_phi A.spin A.spin,hv]
  have hK (k : ℝ) : (G.pairing (m*k) (η.Kloc (v k)) (η.Kloc (v k))).re ≤
      A.correlation.χ*M*Dk k^2 := by
    obtain ⟨x,hx⟩ : ∃ x, x = (G.equilibrium.induced m).T (-1) A.j - A.j := ⟨_,rfl⟩
    have hxc : x ∈ (G.equilibrium.induced m).core := by
      rw [hx]; exact Submodule.sub_mem _ ((G.equilibrium.induced m).shift _ _ A.current) A.current
    have h₂ : Complex.I • G.form.embed (η.Kloc (v k)) = Equilibrium.amplitude x k := by
      have h₃ := A.equation 0
      rw [(G.equilibrium.induced m).time_zero,← hx] at h₃
      have h₄ := G.equilibrium.amplitude_deriv k h₃
      rw [← hv] at h₄
      have h₅ := (G.form.deriv (v k) 0).unique h₄
      rwa [G.form.group.zero,one_apply_eq_self] at h₅
    have h₃ := (G.equilibrium.induced m).phi_difference A.current k 0
    rw [← hx,G.equilibrium.induced_phi hxc hxc,← h₂] at h₃
    have h₄ : G.equilibrium.phi (Complex.I • G.form.embed (η.Kloc (v k)))
        (Complex.I • G.form.embed (η.Kloc (v k))) (m*k) 0 =
          G.pairing (m*k) (η.Kloc (v k)) (η.Kloc (v k)) := by
      rw [← map_smul,← G.pairing_eq]
      have h₅ := (G.momentum (m*k)).smul_right Complex.I (Complex.I • η.Kloc (v k)) (η.Kloc (v k))
      have h₆ := (G.momentum (m*k)).smul Complex.I (η.Kloc (v k)) (η.Kloc (v k))
      change G.pairing (m*k) _ _ = _*G.pairing (m*k) _ _ at h₅ h₆
      rw [h₅,h₆,Complex.conj_I,← mul_assoc]
      simp
    have h₅ : (G.equilibrium.induced m).phi A.j A.j k 0 =
        ((A.correlation.χ*(A.spectrum.I k).real Set.univ:ℝ):ℂ) := by
      have h₆ := A.spectral_current k 0
      rw [charFun_zero,eq_div_iff (by exact_mod_cast hχ.ne')] at h₆
      rw [← h₆]; push_cast; ring
    rw [h₄,h₅] at h₃
    rw [h₃,← Complex.ofReal_mul,Complex.ofReal_re]
    have h₇ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb k) hχ.le) (sq_nonneg (Dk k))
    linarith
  refine ⟨|β| *M,by positivity,fun k t => ?_⟩
  have h₂ (t : ℝ) : charFun (A.spectrum.S k) t - charFun (A.spectrum.symm.S k) t =
      (G.equilibrium.phi (G.form.embed (v k)) (G.form.embed (v k)) (m*k) t -
        conj (G.equilibrium.phi (G.form.embed (adjoint (v k))) (G.form.embed (adjoint (v k)))
          (-(m*k)) t))/(2*A.correlation.χ) := by
    change _ - charFun (symmetrize A.spectrum.S k) t = _
    rw [charFun_symmetrize,A.spectral_spin,A.spectral_spin,map_div₀,Complex.conj_ofReal,h₁,h₁,hs,
      show -((m:ℝ)*k) = m*(-k) by ring]
    have : (A.correlation.χ:ℂ) ≠ 0 := by exact_mod_cast hχ.ne'
    field_simp
    ring
  have h₃ := G.dynamic_difference (m*k) t (v k)
  have h₄ := hK (-k)
  rw [show (m:ℝ)*(-k) = -(m*k) by ring,← hs,Fibre.Dk_sq,Real.cos_neg,← Fibre.Dk_sq] at h₄
  rw [h₂,h₂,← sub_div,norm_div,div_le_iff₀ (by
    rw [norm_pos_iff]; exact_mod_cast (by positivity : 2*A.correlation.χ ≠ 0))]
  refine h₃.trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hχ.le,Complex.norm_ofNat]
  calc _ ≤ |β| * (A.correlation.χ*M*Dk k^2 + A.correlation.χ*M*Dk k^2)*|t| := by
        gcongr; exact hK k
    _ = _ := by ring

/-- Detailed balance for a charge that is a sum of hermitian spins inside a cell. -/
theorem GibbsLimit.component_balanced (G : GibbsLimit η β) {h : Two d} (he : η.h = toCfg h)
    (q : Fin m → One d) (hi : Commute h (total (∑ i, q i)))
    (hp : 0 < (G.equilibrium.phi (G.probe ((∑ i, q i) ⊗ₖ 1))
      (G.probe ((∑ i, q i) ⊗ₖ 1)) 0 0).re) (hq : ∀ i, (q i)ᴴ = q i) :
    (G.componentCharge he q hi hp).spectrum.Balanced := by
  refine Charge.balanced G _
    (v := fun k => ∑ i, (ph k i.val*Equilibrium.weight m) • spinDensity (q i)) (fun k => ?_) fun k => ?_
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,mul_smul]
    rfl
  · have h₁ (f : Fin m → Loc d) : adjoint (∑ i, f i) = ∑ i, adjoint (f i) :=
      map_sum (AddMonoidHom.mk' adjoint adjoint_add) f _
    rw [h₁]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjoint_smul,adjoint_spin (hq i),map_mul,phase_conj]
    congr 2
    simp [Equilibrium.weight]

end Kpz.ThermalTransport

namespace Kpz.Yangian.RationalSquare
open Kpz.ThermalTransport Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.LaxFamily

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

/-- **Detailed balance for the spin of a site**, for every flow and every temperature. -/
theorem physical_balanced (hv : V.act v ≠ 0) : (Q.physicalCharge hc v β hv).spectrum.Balanced :=
  GibbsLimit.component_balanced _ _ _ _ _ fun i => by
    ext x y
    have h := congrFun (congrFun (conjTranspose_loc i (V.act v)) (finFunctionFinEquiv.symm x))
      (finFunctionFinEquiv.symm y)
    rw [V.act_herm] at h
    exact h

end Kpz.Yangian.RationalSquare
