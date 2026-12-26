import Kpz.ThermalCorrected.FourierControl

/-!
# Removing a finite register from a measurement in the bulk

An end interaction may use all the register degrees of freedom.
Static locality of the relative Gibbs weight and real-time locality
of a bond observable give estimates uniform in that dimension.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

variable {b : Bool} {X : Joint α d (edges n+1)} {R : ℕ}

theorem end_static (L : Buffer (correctionBound η (β/2)))
    (hx : Perturbation (endSite b (edges n)) X B)
    {A : Obs d (edges n+1)} (ha : Central n R A) (hr : 3*r+R+1 ≤ n)
    (hl : 1/2 ≤ ρ) (hq : L.q⁻¹ ≤ ρ) :
    let P := price η (-β) B
    ‖gibbs (free η α (edges n) + X) β (siteHom α _ A) - gibbs (chainH η n) β A‖ ≤
      ((2*P + L.coeff*(2*P))*(2*P))*‖A‖*ρ^r := by
  dsimp only
  let P := price η (-β) B
  have hp := price_pos η (-β) B
  have hq' := L.qpos
  have hc := L.coeff_pos
  have hd : 0 ≤ ρ := by linarith
  refine (hx.stability η β A (r:=r) (by unfold edges; omega)
    (D:=L.coeff*(2*P)*‖A‖*L.q⁻¹^r) ?_).trans ?_
  · exact fun W hw hw' => (distant L b ha hw hr).trans (by unfold P; gcongr)
  · unfold P
    refine le_trans (b := (2*(price η (-β) B*ρ^r)*‖A‖ +
      L.coeff*(2*price η (-β) B)*‖A‖*ρ^r)*(2*price η (-β) B)) ?_ (le_of_eq (by ring))
    gcongr

omit [NeZero d] in
theorem site_evo (α : Type) [Fintype α] [DecidableEq α] (H A : Obs d n) (t : ℝ) :
    evo (siteHom α _ H) t (siteHom α _ A) = siteHom α _ (evo H t A) := by
  rw [← evo_imaginary,← evo_imaginary,← map_smul,imaginary,imaginary,map_mul,map_mul,
    weight_siteHom,weight_siteHom]

def Inside (n r : ℕ) (i : Fin (edges n)) : Prop :=
  4*r+4 ≤ i.val ∧ i.val+(4*r+4) ≤ edges n

omit [Nonempty α] in
theorem evolution_of_separation (hx : Xᴴ = X) (hX : ‖X‖ ≤ B)
    (J : Two d) (i : Fin (edges n)) (hi : Inside n r i)
    (hsep : ∀ u : ℝ, Commute X (siteHom α _ (probeAt η J i r u)))
    (hv : 0 < v) (hc : 4*‖η.h‖ ≤ v) (hb : 2*B ≤ v)
    (ht : 0 ≤ t) (hρ : 3/4 ≤ ρ) (hk : speedFor v*t ≤ r) :
    ‖evo (free η α (edges n)+X) t (siteHom α _ (place i J)) -
        siteHom α _ (evo (chainH η n) t (place i J))‖ ≤ ‖toCfg J‖*ρ^r := by
  have he (u : ℝ) (hu : 0 ≤ u) :
      ‖evo (free η α (edges n)) u (siteHom α _ (place i J)) -
      siteHom α _ (probeAt η J i r u)‖ ≤ (‖place i J‖*(1/2)^r)*Real.exp (2*v*u) := by
    rw [free,site_evo,← map_sub,HZ_all]
    exact (norm_siteHom _ _).trans
      ((supported_place J i).truncate hv hc (by unfold Inside at hi; omega) hu)
  have hm (u : ℝ) : Commute (free η α (edges n) - (free η α (edges n)+X))
      (siteHom α _ (probeAt η J i r u)) := by
    rw [sub_add_cancel_left]
    apply Commute.neg_left
    exact hsep u
  have hH : (free η α (edges n)+X)ᴴ = free η α (edges n)+X := by rw [conjTranspose_add,free_herm,hx]
  have hh := evo_step hH ht hv
    (show 2*‖free η α (edges n) - (free η α (edges n)+X)‖ ≤ v by
      rw [sub_add_cancel_left,norm_neg]
      linarith) hm (by positivity) he
  rw [free,site_evo,norm_sub_rev] at hh
  refine hh.trans ?_
  have hp := cone_decay hk
  rw [div_mul_eq_mul_div,mul_assoc ‖place i J‖]
  refine (half_le_self (by positivity)).trans ?_
  exact mul_le_mul (norm_place ..) (hp.trans (pow_le_pow_left₀ (by norm_num) hρ r))
    (by positivity) (norm_nonneg _)

omit [Nonempty α] in
theorem end_evolution (hx : Perturbation (endSite b (edges n)) X B)
    (J : Two d) (i : Fin (edges n)) (hi : Inside n r i)
    (hv : 0 < v) (hc : 4*‖η.h‖ ≤ v) (hb : 2*B ≤ v)
    (ht : 0 ≤ t) (hρ : 3/4 ≤ ρ) (hk : speedFor v*t ≤ r) :
    ‖evo (free η α (edges n)+X) t (siteHom α _ (place i J)) -
        siteHom α _ (evo (chainH η n) t (place i J))‖ ≤ ‖toCfg J‖*ρ^r := by
  refine evolution_of_separation hx.herm hx.bound J i hi (fun u => ?_) hv hc hb ht hρ hk
  apply hx.site
  apply probeAt_support
  unfold Inside at hi
  cases b <;> simp only [offset,endSite,ite_true,ite_false,Bool.false_eq_true,
    Fin.val_last,Fin.val_castSucc] <;> omega

omit [NeZero d] in
lemma Inside.central {i : Fin (edges n)} (hi : Inside n r i) {A : Obs d (edges n+1)}
    (ha : SupportedAt i.castSucc (1+r) A) : Central n (n-(3*r+1)) A := by
  unfold Inside edges at hi
  exact ⟨ha.before.weaken (by simp only [Fin.val_castSucc]; omega),
    ha.after.weaken (by simp only [Fin.val_castSucc]; omega)⟩

theorem free_evolution (J : Two d) {i : Fin (edges n)} (hi : Inside n r i)
    (hv : 0 < v) (hc : 4*‖η.h‖ ≤ v)
    (ht : 0 ≤ t) (hρ : 3/4 ≤ ρ) (hk : speedFor v*t ≤ r) :
    ‖evo (chainH η n) t (place i J) - probeAt η J i r t‖ ≤ ‖toCfg J‖*ρ^r := by
  rw [chainH,HZ_all]
  refine ((supported_place J i).truncate hv hc (by unfold Inside at hi; omega : 1+r ≤ edges n)
    ht).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (norm_place ..)
    ((cone_decay hk).trans (pow_le_pow_left₀ (by norm_num) hρ _))
    (by positivity) (norm_nonneg _)

def boundaryPrice (L : Buffer (correctionBound η (β/2))) (B : ℝ) :=
  let P := price η (-β) B
  (2*P + L.coeff*(2*P))*(2*P)

lemma boundaryPrice_pos (L : Buffer (correctionBound η (β/2))) (B : ℝ) :
    0 < boundaryPrice L B := by
  have hp := price_pos η (-β) B
  have hc := L.coeff_pos
  unfold boundaryPrice
  dsimp only
  positivity

def endPair (η : Bond d) (X : Joint α d (edges n+1)) (β t : ℝ)
    (J : Two d) (i j : Fin (edges n)) :=
  let H := free η α (edges n) + X
  gibbs H β (siteHom α _ (place i J) * evo H t (siteHom α _ (place j J)))

/-- Time evolution and equilibrium may use different interactions and different
end terms. The bound is uniform for all pairs in the interior. -/
theorem pair_separate {θ : Bond d} {D : ℝ} {Y₀ : Joint α d (edges n+1)}
    (L : Buffer (correctionBound θ (β/2)))
    (hy : Perturbation (endSite b (edges n)) Y₀ D)
    (hx : Perturbation (endSite b (edges n)) X B)
    (J : Two d) {i j : Fin (edges n)} (hi : Inside n r i) (hj : Inside n r j)
    (hv : 0 < v) (hc : 4*‖η.h‖ ≤ v) (hb : 2*B ≤ v)
    (ht : 0 ≤ t) (hρ : 3/4 ≤ ρ) (hq : L.q⁻¹ ≤ ρ) (hk : speedFor v*t ≤ r) :
    ‖gibbs (free θ α (edges n) + Y₀) β
          (siteHom α _ (place i J) * evo (free η α (edges n) + X) t (siteHom α _ (place j J))) -
        gibbs (chainH θ n) β (place i J * evo (chainH η n) t (place j J))‖ ≤
      (3 + boundaryPrice L D)*‖toCfg J‖^2*ρ^r := by
  let F := free θ α (edges n) + Y₀
  let A := place i J
  let Y := probeAt η J j r t
  let Z := evo (chainH η n) t (place j J)
  let φ := siteHom α (Cfg d (edges n+1))
  let Z' := evo (free η α (edges n) + X) t (φ (place j J))
  have h₀ : 0 < ρ := by linarith
  have hA : ‖A‖ ≤ ‖toCfg J‖ := norm_place ..
  have hY : ‖Y‖ ≤ ‖toCfg J‖ := probeAt_norm ..
  have hz : ‖Z-Y‖ ≤ ‖toCfg J‖*ρ^r := free_evolution J hj hv hc ht hρ hk
  have hz' : ‖Z'-φ Y‖ ≤ 2*(‖toCfg J‖*ρ^r) := by
    rw [two_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (φ Z) _).trans (add_le_add
      (end_evolution hx J j hj hv hc hb ht hρ hk) ?_)
    rw [← map_sub]
    exact (norm_siteHom _ _).trans hz
  have h₁ : ‖gibbs F β (φ A * Z') - gibbs F β (φ (A*Y))‖ ≤
      ‖toCfg J‖*(2*(‖toCfg J‖*ρ^r)) := by
    rw [map_mul,← gibbs_sub,← mul_sub]
    exact (norm_gibbs_le _ _ _ (hy.hermitian θ)).trans ((norm_mul_le _ _).trans
      (mul_le_mul ((norm_siteHom _ _).trans hA) hz' (norm_nonneg _) (norm_nonneg _)))
  have hp := boundaryPrice_pos L D
  have h₂ : ‖gibbs F β (φ (A*Y)) - gibbs (chainH θ n) β (A*Y)‖ ≤
      boundaryPrice L D * (‖toCfg J‖*‖toCfg J‖)*ρ^r := by
    refine (end_static (r:=r) L hy ((hi.central ((supported_place J i).widen (by omega))).mul
      (hj.central (probeAt_support η J j r t))) (by unfold Inside edges at hi; omega)
      (by linarith) hq).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul hA hY (norm_nonneg _) (norm_nonneg _))) hp.le) (by positivity)
  have h₃ : ‖gibbs (chainH θ n) β (A*Y) - gibbs (chainH θ n) β (A*Z)‖ ≤
      ‖toCfg J‖*(‖toCfg J‖*ρ^r) := by
    rw [norm_sub_rev,← gibbs_sub,← mul_sub]
    exact (norm_gibbs_le _ _ _ (θ.HZ_conjTranspose _ _)).trans
      ((norm_mul_le _ _).trans (mul_le_mul hA hz (norm_nonneg _) (norm_nonneg _)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ h₃))).trans_eq (by ring))

theorem pair_free (L : Buffer (correctionBound η (β/2)))
    (hx : Perturbation (endSite b (edges n)) X B)
    (J : Two d) {i j : Fin (edges n)} (hi : Inside n r i) (hj : Inside n r j)
    (hv : 0 < v) (hc : 4*‖η.h‖ ≤ v) (hb : 2*B ≤ v)
    (ht : 0 ≤ t) (hρ : 3/4 ≤ ρ) (hq : L.q⁻¹ ≤ ρ) (hk : speedFor v*t ≤ r) :
    ‖endPair η X β t J i j -
        gibbs (chainH η n) β (place i J * evo (chainH η n) t (place j J))‖ ≤
      (3 + boundaryPrice L B)*‖toCfg J‖^2*ρ^r :=
  pair_separate L hx hx J hi hj hv hc hb ht hρ hq hk

end Kpz.ThermalTransport.FiniteRow
