import Kpz.ThermalOrder.Average
import Kpz.ThermalCells.TwoSides
import Kpz.ThermalTransport.StaticMass

/-!
# The means of the contractions

Away from the ends of a long open chain the sum of the symmetrized correlations of two charges is close to a static covariance of the infinite chain. The corresponding sum for a current and a
charge vanishes up to exponentially small terms, because the total charge is conserved.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator InnerProductSpace Kronecker ComplexConjugate

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d}

/-- The correlation of two charges in the bulk of an open chain. -/
theorem spin_bulk (G : GibbsLimit η β ψ) {p : One d} (hp : pᴴ = p) (hz : ∀ n, ∀ i : Fin (n+1), gibbs (fieldEnergy η β ψ n) 1 (loc i p) = 0) (q : One d) :
    ∃ A κ : ℝ, 0 ≤ A ∧ 0 < κ ∧ ∀ (n L : ℕ) (x z : ℤ), |z-x| ≤ L → 10*(L:ℤ)+10 ≤ x → x+10*L+10 ≤ n →
      ‖gibbs (fieldEnergy η β ψ n) 1 (spinAt p n x*spinAt q n z)-G.Q (spinDensity p) (translate (z-x) (spinDensity q))‖ ≤ A*Real.exp (-(κ*L)) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have hq₀ := B.qpos
  have hB := B.change_pos
  refine ⟨2*B.change*(‖p‖*‖q‖),Real.log B.q,by positivity,Real.log_pos B.rate,fun n L x z hxz hx hx' => ?_⟩
  suffices h : ‖gibbs (fieldEnergy η β ψ n) 1 (spinAt p n x*spinAt q n z)-G.Q (spinDensity p) (translate (z-x) (spinDensity q))‖*B.q^L ≤ 2*B.change*(‖p‖*‖q‖) by
    rw [mul_comm (Real.log _),Real.exp_neg,Real.exp_nat_mul,Real.exp_log hq₀,← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hq₀ L)).mpr h
  have hzx := abs_le.mp hxz
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
  obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
  refine le_of_tendsto ((tendsto_const_nhds.sub (G.limit (spinDensity p) (translate ((b:ℤ)-a) (spinDensity q)) 0)).norm.mul_const _) ?_
  filter_upwards [Filter.eventually_ge_atTop (n+L)] with N hN
  obtain ⟨j,hj,ej⟩ := inBox_spin_at q ((b:ℤ)-a) N (by omega)
  rw [covariance,connected,ej,inBox_spin,conjTranspose_loc,hp,hz,zero_mul,sub_zero]
  have hm : ((middle N).castSucc).val = N+1 := rfl
  have hj' : (j.val:ℤ) = N+1+(b-a) := by
    rw [offset,hm] at hj
    push_cast at hj
    omega
  have ho : N+1-a+(n+1) ≤ edges N+1 := by unfold edges; omega
  have hpad : Kpz.Rows.padL d 0 (edges N+1) (N+1-a) (n+1) (spinAt p n a*spinAt q n b) = loc (middle N).castSucc p*loc j q := by
    rw [show spinAt p n a = loc (⟨a,by omega⟩ : Fin (n+1)) p from spinAt_loc p (⟨a,by omega⟩ : Fin (n+1)),show spinAt q n b = loc (⟨b,by omega⟩ : Fin (n+1)) q from spinAt_loc q (⟨b,by omega⟩ : Fin (n+1)),
      Kpz.Rows.padL_mul ho,Kpz.Rows.padL_loc ho 0 _ (middle N).castSucc (by rw [hm]; simp only; omega) p,Kpz.Rows.padL_loc ho 0 _ j (by simp only; omega) q]
  have h₁ : After (N+1-L) (loc (middle N).castSucc p*loc j q) := ((loc_after _ p).weaken (by omega)).mul ((loc_after j q).weaken (by omega))
  have h₂ : Before (N+1+L+1) (loc (middle N).castSucc p*loc j q) := ((loc_before _ p).weaken (by omega)).mul ((loc_before j q).weaken (by omega))
  refine (compare_fields η G.conserved G.real B le_rfl ho _ _ hpad h₁ h₂ (by unfold edges; omega) (t:=L) (by omega) (by omega)).trans ?_
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
  exact mul_le_mul (Kpz.Experiment.norm_loc_op_le _ _) (Kpz.Experiment.norm_loc_op_le _ _) (norm_nonneg _) (norm_nonneg _)

/-- The static covariance of two charges at zero momentum. -/
def covariance₀ (G : GibbsLimit η β ψ) (p q : One d) : ℝ := ∑' m : ℤ, (G.Q (spinDensity p) (translate m (spinDensity q))).re

theorem gibbs_sym {n : ℕ} {H X Y : Obs d n} (hH : Hᴴ = H) (hX : Xᴴ = X) (hY : Yᴴ = Y) : gibbs H β (sym X Y) = ((gibbs H β (X*Y)).re : ℂ) := by
  have h : gibbs H β (Y*X) = conj (gibbs H β (X*Y)) := by
    rw [gibbs_star _ _ _ hH,conjTranspose_mul,hX,hY]
  rw [sym_apply,gibbs_smul,gibbs_add,h,Complex.add_conj]
  push_cast
  ring

/-- Exponential weights absorb a linear factor. -/
theorem linear_exp {κ : ℝ} (hκ : 0 < κ) (L : ℕ) : L*Real.exp (-(κ*L)) ≤ 2/κ*Real.exp (-(κ/2*L)) := by
  have h : κ/2*L ≤ Real.exp (κ/2*L) := (lt_add_one _).le.trans (Real.add_one_le_exp _)
  have e : Real.exp (-(κ*L)) = Real.exp (-(κ/2*L))*Real.exp (-(κ/2*L)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h' : κ/2*L*Real.exp (-(κ/2*L)) ≤ 1 := by
    calc _ ≤ Real.exp (κ/2*L)*Real.exp (-(κ/2*L)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc _ = 2/κ*(κ/2*L*Real.exp (-(κ/2*L)))*Real.exp (-(κ/2*L)) := by
        rw [e]
        field_simp
    _ ≤ 2/κ*1*Real.exp (-(κ/2*L)) := by gcongr
    _ = _ := by ring

/-- The part of an exponentially decaying sum at distances at least `L`. -/
theorem tail_sum {f : ℤ → ℝ} {A κ : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hf : ∀ m, |f m| ≤ A*Real.exp (-(κ*|(m:ℝ)|))) (L : ℕ) :
    |∑' m, f m-∑ m ∈ Ioo (-(L:ℤ)) L, f m| ≤ A*(∑' m : ℤ, Real.exp (-(κ/2*|(m:ℝ)|)))*Real.exp (-(κ/2*L)) := by
  have hs := summable_exp (half_pos hκ)
  have hs' : Summable f := Summable.of_norm_bounded ((summable_exp hκ).mul_left A) hf
  have h₁ : ∑' m, f m-∑ m ∈ Ioo (-(L:ℤ)) L, f m = ∑' m : ↥((Ioo (-(L:ℤ)) L : Finset ℤ) : Set ℤ)ᶜ, f m := by
    rw [← hs'.sum_add_tsum_compl (s:=Ioo (-(L:ℤ)) L),add_sub_cancel_left]
  rw [h₁]
  have hb (m : ↥((Ioo (-(L:ℤ)) L : Finset ℤ) : Set ℤ)ᶜ) : ‖f m‖ ≤ A*Real.exp (-(κ/2*L))*Real.exp (-(κ/2*|((m:ℤ):ℝ)|)) := by
    refine (hf m).trans ?_
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
    have hm : (L:ℤ) ≤ |(m:ℤ)| := by
      have := m.2
      rw [Set.mem_compl_iff,Finset.mem_coe,mem_Ioo,← abs_lt] at this
      omega
    have hm' : (L:ℝ) ≤ |((m:ℤ):ℝ)| := by exact_mod_cast hm
    nlinarith
  have hs₂ := (hs.mul_left (A*Real.exp (-(κ/2*L)))).comp_injective (Subtype.val_injective (p:=fun m => m ∈ (((Ioo (-(L:ℤ)) L : Finset ℤ) : Set ℤ)ᶜ : Set ℤ)))
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hs₂.hasSum hb).trans ?_
  refine (Summable.tsum_subtype_le _ _ (fun m => by positivity) (hs.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  ring

/-- The sum of the symmetrized correlations with the charges at distance less than `L`. -/
theorem static_bulk (G : GibbsLimit η β ψ) {p q : One d} (hp : pᴴ = p) (hq : qᴴ = q) (hz : ∀ n, ∀ i : Fin (n+1), gibbs (fieldEnergy η β ψ n) 1 (loc i p) = 0) :
    ∃ A κ : ℝ, 0 ≤ A ∧ 0 < κ ∧ ∀ (n L : ℕ) (x : ℤ), 10*(L:ℤ)+10 ≤ x → x+10*L+10 ≤ n →
      ‖gibbs (fieldEnergy η β ψ n) 1 (merge L (spinAt p n) (spinAt q n) x)-(covariance₀ G p q:ℂ)‖ ≤ A*Real.exp (-(κ*L)) := by
  obtain ⟨A,κ,hA,hκ,h⟩ := spin_bulk G hp hz q
  obtain ⟨r,hr⟩ := (spinDensity p).2
  obtain ⟨s,hs⟩ := (spinDensity q).2
  have hC := G.coefficient
  have hB := G.growth
  let A' := G.C^2*G.B^(r+s)*‖spinDensity p‖*‖spinDensity q‖
  have hA' : 0 ≤ A' := by positivity
  let f (m : ℤ) := (G.Q (spinDensity p) (translate m (spinDensity q))).re
  have hf (m : ℤ) : |f m| ≤ A'*Real.exp (-(G.rate*|(m:ℝ)|)) := (Complex.abs_re_le_norm _).trans (G.cluster _ _ r s hr hs m)
  let Θ := ∑' m : ℤ, Real.exp (-(G.rate/2*|(m:ℝ)|))
  have hΘ : 0 ≤ Θ := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hg := G.decay
  let κ' := min (κ/2) (G.rate/2)
  refine ⟨2*A*(2/κ)+A'*Θ,κ',by positivity,lt_min (by positivity) (by positivity),fun n L x hx hx' => ?_⟩
  have hH := G.field_herm n
  have hstar (q : One d) (hq : qᴴ = q) (z : ℤ) : (spinAt q n z)ᴴ = spinAt q n z := by
    unfold spinAt
    split
    · rw [conjTranspose_loc,hq]
    · exact conjTranspose_zero
  have h₁ : gibbs (fieldEnergy η β ψ n) 1 (merge L (spinAt p n) (spinAt q n) x) = ((∑ m ∈ Ioo (-(L:ℤ)) L, (gibbs (fieldEnergy η β ψ n) 1 (spinAt p n x*spinAt q n (x+m))).re:ℝ):ℂ) := by
    rw [merge,gibbs_sum,Complex.ofReal_sum]
    symm
    refine sum_nbij' (fun m => x+m) (fun z => z-x) (fun m hm => ?_) (fun z hz => ?_) (fun m _ => by ring) (fun z _ => by ring) (fun m _ => (gibbs_sym hH (hstar p hp x) (hstar q hq _)).symm)
    · have := mem_Ioo.mp hm
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [add_sub_cancel_left,abs_lt]
      exact this
    · exact mem_Ioo.mpr (abs_lt.mp (mem_filter.mp hz).2)
  have h₂ : |∑ m ∈ Ioo (-(L:ℤ)) L, (gibbs (fieldEnergy η β ψ n) 1 (spinAt p n x*spinAt q n (x+m))).re-∑ m ∈ Ioo (-(L:ℤ)) L, f m| ≤ 2*A*(L*Real.exp (-(κ*L))) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m hm => ?_).trans (b:=∑ m ∈ Ioo (-(L:ℤ)) L, A*Real.exp (-(κ*L))) ?_)
    · have hm' := mem_Ioo.mp hm
      rw [← Complex.sub_re]
      have := h n L x (x+m) (by rw [add_sub_cancel_left]; exact (abs_lt.mpr hm').le) hx hx'
      rw [add_sub_cancel_left] at this
      exact (Complex.abs_re_le_norm _).trans this
    · rw [sum_const,nsmul_eq_mul,Int.card_Ioo]
      have : ((L-(-(L:ℤ))-1).toNat:ℝ) ≤ 2*L := by
        have : (L-(-(L:ℤ))-1).toNat ≤ 2*L := by omega
        exact_mod_cast this
      calc _ ≤ 2*L*(A*Real.exp (-(κ*L))) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
  have h₃ := tail_sum hg hA' hf L
  rw [h₁,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have e₁ : Real.exp (-(κ/2*L)) ≤ Real.exp (-(κ'*L)) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hL))
  have e₂ : Real.exp (-(G.rate/2*L)) ≤ Real.exp (-(κ'*L)) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hL))
  have h₄ : 2*A*(L*Real.exp (-(κ*L))) ≤ 2*A*(2/κ)*Real.exp (-(κ'*L)) := by
    rw [mul_assoc (2*A) (2/κ)]
    exact mul_le_mul_of_nonneg_left ((linear_exp hκ L).trans (mul_le_mul_of_nonneg_left e₁ (by positivity))) (by positivity)
  have h₅ : A'*Θ*Real.exp (-(G.rate/2*L)) ≤ A'*Θ*Real.exp (-(κ'*L)) := mul_le_mul_of_nonneg_left e₂ (by positivity)
  rw [abs_sub_comm] at h₃
  refine (abs_sub_le _ (∑ m ∈ Ioo (-(L:ℤ)) L, f m) _).trans ((add_le_add (h₂.trans h₄) (h₃.trans h₅)).trans_eq ?_)
  ring

end Kpz.ThermalOrder
