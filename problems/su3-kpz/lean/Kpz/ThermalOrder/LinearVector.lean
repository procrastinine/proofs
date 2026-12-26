import Kpz.ThermalOrder.TestVector
import Kpz.ThermalOrder.BulkMean

/-!
# Currents produced by nonzero means

Subtracting the means from an ordered pair of charges leaves one-site terms weighted by the position. The time derivative of the centred pairs is therefore, up to small terms, the current of a fixed
combination of the charges. The means of the other charges are the coefficients of this combination.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Setting Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d w w' m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z : Obs d w} {U : Obs d w'}

/-- The combination of the charges whose current is the time derivative of the centred ordered pairs. The coefficients are the means in the bulk. -/
def meanCharge (η : Bond d) (β : ℝ) (ψ : One d) (D : ι → One d) (c : ι × ι → ℝ) : One d := ∑ p : ι × ι, ((c p:ℂ)*bulkMean η β ψ (D p.2))•D p.1

/-- A charge without its mean at the given site. -/
def fluctuation (η : Bond d) (β : ℝ) (ψ q : One d) (n : ℕ) (x : ℤ) : Obs d (n+1) := centered (fieldEnergy η β ψ n) 1 (spinAt q n x)

theorem fluctuation_field (hψ : Admissible η ψ) {q : One d} {b : ℝ} (hb : 2*‖q‖ ≤ b) (l n : ℕ) : Field (fieldEnergy η β ψ n) 1 l b (fluctuation η β ψ q n) :=
  ⟨fun x => (spinAt_near _ _ _ _).centered _ _,fun x => (centered_norm (hψ.exponent β n) _).trans ((mul_le_mul_of_nonneg_left (spinAt_norm _ _ _) (by norm_num)).trans hb),fun x => centered_mean (hψ.exponent β n) _⟩

/-- The conservation of the ordered pairs without the means. The last term contains the means of the finite chain. -/
theorem Conserved.source (hZ : Conserved η D c Z U m) (n : ℕ) {x : ℤ} (hx : m ≤ x) (hx' : x+m ≤ n) :
    dot (η.HZ 0 (n+1)) (placeAt Z n x)+∑ p : ι × ι, (c p:ℂ)•(fluctuation η β ψ (D p.1) n x*placeAt (η.jcur2 (D p.2)) n x-placeAt (η.jcur2 (D p.1)) n x*fluctuation η β ψ (D p.2) n (x+1)) =
      placeAt U n (x-1)-placeAt U n x+∑ p : ι × ι, ((c p:ℂ)*(gibbs (fieldEnergy η β ψ n) 1 (spinAt (D p.2) n x)+gibbs (fieldEnergy η β ψ n) 1 (spinAt (D p.2) n (x+1))))•placeAt (η.jcur2 (D p.1)) n x := by
  let μ (i : ι) (x : ℤ) := gibbs (fieldEnergy η β ψ n) 1 (spinAt (D i) n x)
  let j (i : ι) := placeAt (η.jcur2 (D i)) n x
  have h := hZ.order n x hx hx'
  have hs : ∑ p : ι × ι, ((c p:ℂ)*μ p.1 x)•j p.2 = -∑ p : ι × ι, ((c p:ℂ)*μ p.2 x)•j p.1 := by
    rw [← sum_neg_distrib,← (Equiv.prodComm ι ι).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    change ((c p.swap:ℂ)*μ p.2 x)•j p.1 = _
    rw [hZ.skew p,Complex.ofReal_neg,neg_mul,neg_smul]
  have e : ∑ p : ι × ι, (c p:ℂ)•(fluctuation η β ψ (D p.1) n x*j p.2-j p.1*fluctuation η β ψ (D p.2) n (x+1)) =
      ∑ p : ι × ι, (c p:ℂ)•(spinAt (D p.1) n x*j p.2-j p.1*spinAt (D p.2) n (x+1))-∑ p : ι × ι, ((c p:ℂ)*μ p.1 x)•j p.2+∑ p : ι × ι, ((c p:ℂ)*μ p.2 (x+1))•j p.1 := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [fluctuation,centered,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_sub,mul_smul]
    change _-(c p:ℂ)•μ p.1 x•j p.2-(_-(c p:ℂ)•μ p.2 (x+1)•j p.1) = _
    abel
  change _+∑ p : ι × ι, (c p:ℂ)•(fluctuation η β ψ (D p.1) n x*j p.2-j p.1*fluctuation η β ψ (D p.2) n (x+1)) = _+∑ p : ι × ι, ((c p:ℂ)*(μ p.2 x+μ p.2 (x+1)))•j p.1
  rw [e,hs,← h]
  simp only [mul_add,add_smul,sum_add_distrib]
  abel

/-- The weighted centred pairs with a cutoff. -/
def pairVector (η : Bond d) (β : ℝ) (ψ : One d) (D : ι → One d) (c : ι × ι → ℝ) (Z : Obs d w) (n R : ℕ) (F : ℤ → ℂ) : Obs d (n+1) :=
  ∑ x ∈ box n, F x•mixed (fun p => (c p:ℂ)) (placeAt Z n) (positive (cutoff R R)) (fun p => fluctuation η β ψ (D p.1) n) (fun p => fluctuation η β ψ (D p.2) n) x

/-- The time derivative of the centred pairs. -/
theorem Conserved.pair_flow (hZ : Conserved η D c Z U m) (hc : ∀ i, η.Conserves (D i)) {n R : ℕ} (hR : 0 < R) {F : ℤ → ℂ} (hF : ∀ x, F x ≠ 0 → m+1 ≤ x ∧ x+m+1 ≤ n) :
    dot (η.HZ 0 (n+1)) (pairVector η β ψ D c Z n R F) =
      ∑ x ∈ box n, (F x-F (x-1))•mixed (fun p => (c p:ℂ)) (fun x => placeAt U n (x-1)) (positive (cutoff R R)) (fun p x => placeAt (η.jcur2 (D p.1)) n (x-1)) (fun p => fluctuation η β ψ (D p.2) n) x+
      ∑ p : ι × ι, (c p:ℂ)•(∑ x ∈ box n, F x•row (fun r => drop (cutoff R R) (r-1)) (placeAt (η.jcur2 (D p.1)) n) (fluctuation η β ψ (D p.2) n) x-
        ∑ x ∈ box n, F x•row (drop (cutoff R R)) (fluctuation η β ψ (D p.1) n) (placeAt (η.jcur2 (D p.2)) n) x)+
      ∑ p : ι × ι, ∑ x ∈ box n, (F x*((c p:ℂ)*(gibbs (fieldEnergy η β ψ n) 1 (spinAt (D p.2) n x)+gibbs (fieldEnergy η β ψ n) 1 (spinAt (D p.2) n (x+1)))))•placeAt (η.jcur2 (D p.1)) n x := by
  let P := mixed (fun p => (c p:ℂ)) (fun x => placeAt U n (x-1)) (positive (cutoff R R)) (fun p x => placeAt (η.jcur2 (D p.1)) n (x-1)) (fun p => fluctuation η β ψ (D p.2) n)
  have hx (x : ℤ) : F x•dot (η.HZ 0 (n+1)) (mixed (fun p => (c p:ℂ)) (placeAt Z n) (positive (cutoff R R)) (fun p => fluctuation η β ψ (D p.1) n) (fun p => fluctuation η β ψ (D p.2) n) x) =
      F x•P x-F x•P (x+1)+F x•∑ p : ι × ι, (c p:ℂ)•(row (fun r => drop (cutoff R R) (r-1)) (placeAt (η.jcur2 (D p.1)) n) (fluctuation η β ψ (D p.2) n) x-row (drop (cutoff R R)) (fluctuation η β ψ (D p.1) n) (placeAt (η.jcur2 (D p.2)) n) x)+
      F x•∑ p : ι × ι, ((c p:ℂ)*(gibbs (fieldEnergy η β ψ n) 1 (spinAt (D p.2) n x)+gibbs (fieldEnergy η β ψ n) 1 (spinAt (D p.2) n (x+1))))•placeAt (η.jcur2 (D p.1)) n x := by
    by_cases h₀ : F x = 0
    · simp only [h₀,zero_smul,sub_zero,add_zero]
    · obtain ⟨a₁,a₂⟩ := hF x h₀
      have hin (i : ι) : Inside n (placeAt (η.jcur2 (D i)) n) := fun x hx => placeAt_outside _ (by push_cast; omega)
      have hd (i : ι) (x : ℤ) : dot (η.HZ 0 (n+1)) (fluctuation η β ψ (D i) n x) = placeAt (η.jcur2 (D i)) n (x-1)-placeAt (η.jcur2 (D i)) n x := by
        rw [fluctuation,dot_centered,spin_flow (hc i)]
      rw [mixed_source hin hd (positive_cutoff hR).1 (positive_cutoff hR).2 (z:=placeAt Z n) (u:=fun x => placeAt U n (x-1)) (c:=fun p => (c p:ℂ)) (x:=x) ⟨by omega,by omega⟩ (by
        rw [add_sub_cancel_right]
        exact hZ.source (β:=β) (ψ:=ψ) n (by omega) (by omega))]
      simp only [smul_add,smul_sub]
      rfl
  have hshift : ∑ x ∈ box n, F x•P (x+1) = ∑ x ∈ box n, F (x-1)•P x := by
    have := sum_shift (n:=n) (fun x => F x•P (x+1)) fun x hx => by
      have := hF x (left_ne_zero_of_smul hx)
      omega
    simp only [sub_add_cancel] at this
    exact this.symm
  rw [pairVector,map_sum]
  simp only [map_smul,hx,sum_add_distrib,sum_sub_distrib,sub_smul]
  rw [hshift]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) rfl ?_) ?_
  · rw [sum_congr rfl fun x _ => smul_sum,sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib,smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [smul_comm,smul_sub (F x)]
  · simp only [smul_sum,smul_smul]
    exact sum_comm

/-- Two products of a current with a charge at the distance of the cutoff. -/
theorem drop_rows {n l L R : ℕ} {H : Obs d (n+1)} {C κ b : ℝ} {A B : ℤ → Obs d (n+1)} (hr : Rates H 1 C κ) (hA : Field H 1 l b A) (hB : Field H 1 l b B) (hb : 1 ≤ b) (hL : 8*l < L) (hs : (n+3)^2*Real.exp (-(κ*((L:ℝ)/4-2*l))) ≤ 1)
    (hR : 0 < R) (hLR : (L:ℝ)^2 ≤ √(R:ℝ)) (a : ℕ) (F : ℤ → ℂ) :
    deviation H 1 (∑ x ∈ box n, F x•row (fun r => drop (cutoff R R) (r-a)) A B x) ≤ 28*C*(l+1)^2*b^2*(2/√R)*√(∑ x ∈ box n, ‖F x‖^2) := by
  have hC := hr.one_le
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
  have hv : 0 < √(R:ℝ) := Real.sqrt_pos.mpr hR₀
  have hv₂ : √(R:ℝ)*√R = R := Real.mul_self_sqrt hR₀.le
  have hsup (r : ℤ) (hr : drop (cutoff R R) (r-a) ≠ 0) : ((R+a:ℕ):ℤ) ≤ r ∧ r < (R+a:ℕ)+(R:ℕ) := by
    have := (taper_cutoff hR).drop_support hr
    push_cast
    omega
  refine (row_sum hr hA hB hb hL hs (inv_pos.mpr hR₀) (Φ:=(√(R:ℝ))⁻¹) (by positivity) (fun r => drop_norm R R _) (fun r hr => by have := (hsup r hr).1; omega) (fun t => ?_) subset_rfl F).trans ?_
  · refine (square_support (fun r => drop_norm R R (r-a)) hsup t).trans ?_
    have e₁ : (R:ℝ)*((R:ℝ)⁻¹)^2 = (R:ℝ)⁻¹ := by field_simp
    have e₂ : (2*(√(R:ℝ))⁻¹)^2 = 4*(R:ℝ)⁻¹ := by rw [mul_pow,inv_pow,Real.sq_sqrt hR₀.le]; norm_num
    rw [e₁,e₂]
    linarith [inv_pos.mpr hR₀]
  · have h₁ : (L:ℝ)^2*(R:ℝ)⁻¹ ≤ (√(R:ℝ))⁻¹ := by
      have e : (√(R:ℝ))⁻¹*R = √R := by
        nth_rewrite 2 [← hv₂]
        rw [inv_mul_cancel_left₀ hv.ne']
      rw [← div_eq_mul_inv,div_le_iff₀ hR₀,e]
      exact hLR
    have h₂ : (L:ℝ)^2*(R:ℝ)⁻¹+(√(R:ℝ))⁻¹ ≤ 2/√R := by
      rw [div_eq_mul_inv]
      linarith
    gcongr

/-- The current of `q` summed with slowly varying weights is nearly a time derivative. An operator of range `R` leaves an error of relative size `1/√R`, apart from the change of the weights. -/
def NearDerivative (η : Bond d) (β : ℝ) (ψ q : One d) : Prop := ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ᶠ R : ℕ in atTop, ∀ (n : ℕ) (F : ℤ → ℂ), n ≤ R^k →
    (∀ x, F x ≠ 0 → 4*(R:ℤ) ≤ x ∧ x+4*R ≤ n) → ∃ W : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) W-∑ x ∈ box n, F x•placeAt (η.jcur2 q) n x) ≤
        B*(√(R:ℝ)*√(∑ x ∈ box n, ‖F x-F (x-1)‖^2)+√(∑ x ∈ box n, ‖F x‖^2)/√(R:ℝ)) ∧
      deviation (fieldEnergy η β ψ n) 1 W ≤ B*(√(R:ℝ)*√(∑ x ∈ box n, ‖F x‖^2))

/-- **The current of the mean charge is nearly a time derivative.** The operator is half the sum of the centred ordered pairs with a cutoff. -/
theorem Conserved.near_derivative (hZ : Conserved η D c Z U m) (hψ : Admissible η ψ) (hc : ∀ i, η.Conserves (D i)) : NearDerivative η β ψ (meanCharge η β ψ D c) := by
  obtain ⟨C,κ,hC,hκ,hrates⟩ := rates_exist η β hψ
  obtain ⟨g₁,g₂,g₃,g₄,g₅⟩ := scaleOf_bounds η D c Z U
  let b := 2*scaleOf η D c Z U
  have hb : 1 ≤ b := by simp only [b]; linarith
  have hb₀ : 0 < b := by linarith
  let l := w+w'+3
  let M := Fintype.card (ι × ι)
  let K := 28*(1+(M:ℝ))*C*(l+1)^2*b^3
  have hK : 0 < K := by positivity
  choose A κ' hA hκ' hmean using fun i : ι => mean_bulk (β:=β) hψ (D i)
  refine ⟨3*K,by positivity,fun k => ?_⟩
  have hsmall (i : ι) : ∀ᶠ R : ℕ in atTop, 2*A i*((R:ℝ)^1*Real.exp (-(κ' i*R))) ≤ 1 := by
    have := (power_exp 1 (hκ' i)).const_mul (2*A i)
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [spacing_bounds hκ l k,eventually_all.mpr hsmall,eventually_ge_atTop (m+5)] with R ⟨hL,hLR,hs⟩ he hR n F hn hF
  have hR₀ : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR₁ : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH : Hᴴ = H := hψ.exponent β n
  have hr := hrates n
  let v := √(R:ℝ)
  have hv : 0 < v := Real.sqrt_pos.mpr hR₀
  let X := √(∑ x ∈ box n, ‖F x‖^2)
  let Y := √(∑ x ∈ box n, ‖F x-F (x-1)‖^2)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hs' : ((n:ℝ)+3)^2*Real.exp (-(κ*((spacing R:ℝ)/4-2*l))) ≤ 1 := by
    refine le_trans ?_ hs
    have : (n:ℝ) ≤ (R:ℝ)^k := by exact_mod_cast hn
    gcongr
  have fD (i : ι) : Field H 1 l b (fluctuation η β ψ (D i) n) := fluctuation_field hψ (mul_le_mul_of_nonneg_left (g₂ i).1 (by norm_num)) l n
  have fj (i : ι) (t : ℤ) (ht : |t| ≤ 1) : Field H 1 l b fun x => placeAt (η.jcur2 (D i)) n (x-t) := place_field hψ (hc i) (by omega) n (by simp only [b]; linarith [(g₂ i).2]) t ht
  have fj₀ (i : ι) : Field H 1 l b (placeAt (η.jcur2 (D i)) n) := by simpa using fj i 0 (by norm_num)
  have hcp (p : ι × ι) : ‖(c p:ℂ)‖ ≤ b := by rw [Complex.norm_real]; simp only [b]; exact (g₃ p).trans (by linarith)
  have hw : (w:ℝ) ≤ l ∧ (w':ℝ)+1 ≤ l := by constructor <;> · simp only [l]; push_cast; linarith [show (0:ℝ) ≤ w from Nat.cast_nonneg w,show (0:ℝ) ≤ w' from Nat.cast_nonneg w']
  have hcut : ∀ r, positive (cutoff R R) r ≠ 0 → 1 ≤ r ∧ r ≤ 2*R := fun r hr => by have := (taper_cutoff (by omega : 0 < R)).positive_support hr; omega
  let V := pairVector η β ψ D c Z n R F
  have hV : deviation H 1 V ≤ K*(2*v)*X := by
    refine (mixed_weighted hr (fun p : ι × ι => fD p.1) (fun p => fD p.2) hb hcp (fun x => (placeAt_near Z n x).mono hw.1) (fun x => (placeAt_norm _ _ _).trans (by simp only [b]; linarith)) hL hs' (positive_norm R R) hcut subset_rfl F).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le) hX
    linarith
  have hflow := hZ.pair_flow (β:=β) (ψ:=ψ) hc (R:=R) (by omega) (F:=F) (n:=n) fun x hx => by have := hF x hx; omega
  let P := ∑ x ∈ box n, (F x-F (x-1))•mixed (fun p => (c p:ℂ)) (fun x => placeAt U n (x-1)) (positive (cutoff R R)) (fun p x => placeAt (η.jcur2 (D p.1)) n (x-1)) (fun p => fluctuation η β ψ (D p.2) n) x
  have hP : deviation H 1 P ≤ K*(2*v)*Y := by
    refine (mixed_weighted hr (fun p : ι × ι => fj p.1 1 (by norm_num)) (fun p => fD p.2) hb hcp (fun x => ((placeAt_near U n (x-1)).move (l':=l) ?_)) (fun x => (placeAt_norm _ _ _).trans (by simp only [b]; linarith)) hL hs' (positive_norm R R) hcut subset_rfl fun x => F x-F (x-1)).trans ?_
    · push_cast
      rw [sub_sub_cancel_left,abs_neg,abs_one]
      exact hw.2
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le) hY
      linarith
  let S (p : ι × ι) := ∑ x ∈ box n, F x•row (fun r => drop (cutoff R R) (r-1)) (placeAt (η.jcur2 (D p.1)) n) (fluctuation η β ψ (D p.2) n) x-∑ x ∈ box n, F x•row (drop (cutoff R R)) (fluctuation η β ψ (D p.1) n) (placeAt (η.jcur2 (D p.2)) n) x
  have hS (p : ι × ι) : deviation H 1 ((c p:ℂ)•S p) ≤ 112*C*(l+1)^2*b^3*(X/v) := by
    have k₁ := drop_rows hr (fj₀ p.1) (fD p.2) hb hL hs' (by omega) hLR 1 F
    have k₂ := drop_rows hr (fD p.1) (fj₀ p.2) hb hL hs' (by omega) hLR 0 F
    simp only [Nat.cast_one,Nat.cast_zero,sub_zero] at k₁ k₂
    rw [dev_smul hH]
    calc _ ≤ b*(28*C*(l+1)^2*b^2*(2/v)*X+28*C*(l+1)^2*b^2*(2/v)*X) := mul_le_mul (hcp p) ((dev_sub hH _ _).trans (add_le_add k₁ k₂)) (dev_nonneg _ _ _) hb₀.le
      _ = _ := by ring
  let μ (i : ι) (x : ℤ) := gibbs H 1 (spinAt (D i) n x)
  let T (p : ι × ι) := ∑ x ∈ box n, (F x*((c p:ℂ)*(μ p.2 x+μ p.2 (x+1)-2*bulkMean η β ψ (D p.2))))•placeAt (η.jcur2 (D p.1)) n x
  have hT (p : ι × ι) : deviation H 1 (T p) ≤ 4*C*(l+1)*b^2*(X/v) := by
    have k₁ := hr.locals (fj₀ p.1).near hb₀ (fj₀ p.1).norm (box n) fun x => F x*((c p:ℂ)*(μ p.2 x+μ p.2 (x+1)-2*bulkMean η β ψ (D p.2)))
    have k₂ (x : ℤ) : ‖F x*((c p:ℂ)*(μ p.2 x+μ p.2 (x+1)-2*bulkMean η β ψ (D p.2)))‖^2 ≤ (b/v)^2*‖F x‖^2 := by
      by_cases h₀ : F x = 0
      · rw [h₀,zero_mul,norm_zero]
        norm_num
      · obtain ⟨a₁,a₂⟩ := hF x h₀
        have m₁ := hmean p.2 n R x (by omega) (by omega)
        have m₂ := hmean p.2 n R (x+1) (by omega) (by omega)
        have m₃ : ‖μ p.2 x+μ p.2 (x+1)-2*bulkMean η β ψ (D p.2)‖ ≤ v⁻¹ := by
          rw [show μ p.2 x+μ p.2 (x+1)-2*bulkMean η β ψ (D p.2) = (μ p.2 x-bulkMean η β ψ (D p.2))+(μ p.2 (x+1)-bulkMean η β ψ (D p.2)) by ring]
          refine (norm_add_le _ _).trans ((add_le_add m₁ m₂).trans ?_)
          have k₃ := he p.2
          have k₄ : v ≤ R := Real.sqrt_le_iff.mpr ⟨hR₀.le,by nlinarith⟩
          rw [← one_div,le_div_iff₀ hv]
          have k₅ : 0 ≤ 2*A p.2*Real.exp (-(κ' p.2*R)) := mul_nonneg (mul_nonneg (by norm_num) (hA p.2)) (Real.exp_pos _).le
          calc _ = 2*A p.2*Real.exp (-(κ' p.2*R))*v := by ring
            _ ≤ 2*A p.2*Real.exp (-(κ' p.2*R))*R := mul_le_mul_of_nonneg_left k₄ k₅
            _ = 2*A p.2*((R:ℝ)^1*Real.exp (-(κ' p.2*R))) := by ring
            _ ≤ 1 := k₃
        rw [norm_mul,norm_mul,mul_pow,mul_comm]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
        rw [div_eq_mul_inv]
        exact mul_le_mul (hcp p) m₃ (norm_nonneg _) hb₀.le
    refine k₁.trans ?_
    have k₅ : √(∑ x ∈ box n, ‖F x*((c p:ℂ)*(μ p.2 x+μ p.2 (x+1)-2*bulkMean η β ψ (D p.2)))‖^2) ≤ b/v*X := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,(sum_le_sum fun x _ => k₂ x).trans_eq ?_⟩
      rw [← mul_sum,mul_pow (b/v),Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    calc _ ≤ 4*C*(l+1)*b*(b/v*X) := by gcongr
      _ = _ := by ring
  have hE : ∑ x ∈ box n, F x•placeAt (η.jcur2 (meanCharge η β ψ D c)) n x = ∑ p : ι × ι, ∑ x ∈ box n, (F x*((c p:ℂ)*bulkMean η β ψ (D p.2)))•placeAt (η.jcur2 (D p.1)) n x := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [meanCharge,current_sum η univ (fun p : ι × ι => (c p:ℂ)*bulkMean η β ψ (D p.2)) (fun p => D p.1) n x,smul_sum]
    exact sum_congr rfl fun p _ => smul_smul _ _ _
  have hdot : dot H₀ ((1/2:ℂ)•V)-∑ x ∈ box n, F x•placeAt (η.jcur2 (meanCharge η β ψ D c)) n x = (1/2:ℂ)•(P+∑ p, (c p:ℂ)•S p+∑ p, T p) := by
    have e₁ : ∑ p, T p = ∑ p : ι × ι, ∑ x ∈ box n, (F x*((c p:ℂ)*(μ p.2 x+μ p.2 (x+1))))•placeAt (η.jcur2 (D p.1)) n x-(2:ℂ)•∑ x ∈ box n, F x•placeAt (η.jcur2 (meanCharge η β ψ D c)) n x := by
      rw [hE,smul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [smul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [smul_smul,← sub_smul]
      congr 1
      ring
    have e₂ : dot H₀ V = P+∑ p, (c p:ℂ)•S p+∑ p : ι × ι, ∑ x ∈ box n, (F x*((c p:ℂ)*(μ p.2 x+μ p.2 (x+1))))•placeAt (η.jcur2 (D p.1)) n x := hflow
    rw [map_smul,e₂,e₁,smul_add,smul_add _ _ (_-_),smul_sub,smul_smul]
    norm_num
    abel
  have hhalf : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have hl₁ : (1:ℝ) ≤ (l:ℝ)+1 := by linarith [show (0:ℝ) ≤ l from Nat.cast_nonneg l]
  refine ⟨(1/2:ℂ)•V,?_,?_⟩
  · change deviation H 1 (dot H₀ ((1/2:ℂ)•V)-_) ≤ 3*K*(v*Y+X/v)
    rw [hdot,dev_smul hH,hhalf]
    have q₁ : deviation H 1 (∑ p, (c p:ℂ)•S p) ≤ M*(112*C*(l+1)^2*b^3*(X/v)) := (dev_sum hH _ _).trans ((sum_le_sum fun p _ => hS p).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
    have q₂ : deviation H 1 (∑ p, T p) ≤ M*(4*C*(l+1)*b^2*(X/v)) := (dev_sum hH _ _).trans ((sum_le_sum fun p _ => hT p).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
    have q₃ : M*(112*C*(l+1)^2*b^3*(X/v)) ≤ 4*(K*(X/v)) := by
      have : 0 ≤ 112*C*(l+1)^2*b^3*(X/v) := by positivity
      simp only [K]
      nlinarith
    have q₄ : M*(4*C*(l+1)*b^2*(X/v)) ≤ K*(X/v) := by
      have k₁ : (l:ℝ)+1 ≤ (l+1)^2 := le_self_pow₀ hl₁ (by norm_num)
      have k₂ : b^2 ≤ b^3 := pow_le_pow_right₀ hb (by norm_num)
      calc _ ≤ (1+(M:ℝ))*(28*C*(l+1)^2*b^3*(X/v)) := by gcongr <;> linarith
        _ = _ := by simp only [K]; ring
    have q₅ := (deviation_sum H 1 (P+∑ p, (c p:ℂ)•S p) (∑ p, T p) hH).trans (add_le_add_left (deviation_sum H 1 P (∑ p, (c p:ℂ)•S p) hH) _)
    have q₆ : 0 ≤ K*(X/v) := by positivity
    have q₇ : 0 ≤ K*(v*Y) := by positivity
    calc _ ≤ 1/2*(K*(2*v)*Y+4*(K*(X/v))+K*(X/v)) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  · rw [dev_smul hH,hhalf]
    calc _ ≤ 1/2*(K*(2*v)*X) := mul_le_mul_of_nonneg_left hV (by norm_num)
      _ = K*(v*X) := by ring
      _ ≤ 3*K*(v*X) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Kpz.ThermalOrder
