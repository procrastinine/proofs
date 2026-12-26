import Kpz.ThermalOrder.FiveTerms

/-!
# Currents on a block at one size of the cutoff

At one size, a combination of the total currents on a block is a time derivative up to products of three separated operators and small errors. The operators of two different sizes are nearly uncorrelated,
because the triples of the larger size are spread over a distance much greater than the diameter of the smaller triples.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

section placements
variable {F F' : ℤ → ℂ} {k k' : ℤ → ℤ → ℂ} {g q q' : ℕ}

/-- A wide triple and a narrow triple have a loose point. -/
theorem placements_loose (hk : ∀ x y, k x y ≠ 0 → ((8*q:ℕ):ℤ) ≤ |x| ∨ ((8*q:ℕ):ℤ) ≤ |y|) (hk' : ∀ x y, k' x y ≠ 0 → |x| ≤ (65*q':ℕ) ∧ |y| ≤ (65*q':ℕ)) (hq : 64*q' ≤ q) (hg : 4*g ≤ q) (hq₀ : 0 < q) {u v : ℝ × (Fin 3 → ℝ)}
    (hu : u ∈ Placements (point F k) g q) (hv : v ∈ Placements (point F' k') g q') : Loose g u v := by
  obtain ⟨⟨-,h₁⟩,-,p,hp,h₂⟩ := hu
  obtain ⟨⟨-,h₃⟩,-,p',hp',h₄⟩ := hv
  have hq₁ : 64*(q':ℝ) ≤ q := by exact_mod_cast hq
  have hg₁ : 4*(g:ℝ) ≤ q := by exact_mod_cast hg
  have hq₂ : (0:ℝ) < q := by exact_mod_cast hq₀
  have near (s : Fin 3) : |(p' s:ℝ)-p' 0| ≤ 65*q' := by
    have h := hk' _ _ (right_ne_zero_of_mul hp')
    fin_cases s
    · simp
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have close (s s' : Fin 3) : |v.2 s-v.2 s'| ≤ 132*q' := by
    have a₁ := abs_le.mp (h₄ s)
    have a₂ := abs_le.mp (h₄ s')
    have a₃ := abs_le.mp (near s)
    have a₄ := abs_le.mp (near s')
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have key (t : Fin 3) (ht : 8*(q:ℝ) ≤ |(p t:ℝ)-p 0|) : Loose g u v := by
    refine .inl ?_
    by_contra hc
    push Not at hc
    obtain ⟨s,hs⟩ := hc t
    obtain ⟨s',hs'⟩ := hc 0
    have b₁ := abs_lt.mp hs
    have b₂ := abs_lt.mp hs'
    have b₃ := abs_le.mp (close s s')
    have b₄ := abs_le.mp (h₂ t)
    have b₅ := abs_le.mp (h₂ 0)
    have : |(p t:ℝ)-p 0| < 8*q := abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith
  rcases hk _ _ (right_ne_zero_of_mul hp) with h | h
  · exact key 1 (by exact_mod_cast h)
  · exact key 2 (by exact_mod_cast h)

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d n} {β : ℝ} {P : Fin n → Prop}

theorem Cell.avoid {r a N : ℝ} {p : Fin 3 → ℝ} {X : Obs d n} (h : Cell H β r p a N X) (hP : ∀ i, P i → ∀ s, r < |(i.val:ℝ)-p s|) : Avoid P X := by
  induction h with
  | zero => exact Avoid.zero
  | prod near _ _ _ => exact ((Avoid.mono (near 0) fun i hi => hP i hi 0).mul (Avoid.mono (near 1) fun i hi => hP i hi 1)).mul (Avoid.mono (near 2) fun i hi => hP i hi 2)
  | add _ _ ih ih' => exact ih.add ih'
  | smul z _ ih => exact ih.smul z
  | mono _ _ _ ih => exact ih

theorem Cloud.avoid {S : Set (ℝ × (Fin 3 → ℝ))} {N : ℝ} {X : Obs d n} (h : Cloud H β S N X) (hP : ∀ i, P i → ∀ u ∈ S, ∀ s, u.1 < |(i.val:ℝ)-u.2 s|) : Avoid P X := by
  induction h with
  | zero => exact Avoid.zero
  | cell hp h => exact h.avoid fun i hi s => hP i hi _ hp s
  | add _ _ ih ih' => exact ih.add ih'
  | mono _ _ ih => exact ih

/-- The operators for a kernel have their support near the support of the weights. -/
theorem placements_avoid {x₀ : ℤ} {a : ℕ} (hF : ∀ x, F x ≠ 0 → x₀ ≤ x ∧ x ≤ x₀+a) (hk : ∀ x y, k x y ≠ 0 → |x| ≤ (65*q:ℕ) ∧ |y| ≤ (65*q:ℕ)) (hP : ∀ i, P i → ∀ y : ℤ, x₀ ≤ y → y ≤ x₀+a → 70*(q:ℝ) < |(i.val:ℝ)-y|) (hq : 0 < q) (i : Fin n) (hi : P i)
    (u : ℝ × (Fin 3 → ℝ)) (hu : u ∈ Placements (point F k) g q) (s : Fin 3) : u.1 < |(i.val:ℝ)-u.2 s| := by
  obtain ⟨⟨-,h₁⟩,-,p,hp,h₂⟩ := hu
  have hq₂ : (0:ℝ) < q := by exact_mod_cast hq
  have h₃ := hF _ (left_ne_zero_of_mul hp)
  have h₄ := hP i hi (p 0) h₃.1 h₃.2
  have near : |(p s:ℝ)-p 0| ≤ 65*q := by
    have h := hk _ _ (right_ne_zero_of_mul hp)
    fin_cases s
    · simp
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  by_contra hc
  push Not at hc
  have b₁ := abs_le.mp (hc.trans h₁)
  have b₂ := abs_le.mp (h₂ s)
  have b₃ := abs_le.mp near
  have : |(i.val:ℝ)-p 0| ≤ 70*q := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

end placements

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β : ℝ} {r : ℕ} {ι : Type} [Fintype ι]
variable {l L m : ℕ} {b C κ Φ Φ' Δ Δ' K : ℝ} {F : ℤ → ℂ} {D j : ι → ℤ → Obs d (n+1)} {c : ι × ι → ℂ} {z u : ℤ → Obs d (n+1)} {s : ι → ι → ℂ} {P : Fin (n+1) → Prop}

theorem avg_norm (hr : 0 < r) (f : ℕ → Obs d (n+1)) {t : ℝ} (h : ∀ R, r ≤ R → R < 2*r → ‖f R‖ ≤ t) : ‖avg r f‖ ≤ t := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [avg,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hr']
  refine (norm_sum_le_of_le _ fun R hR => h R (mem_Ico.mp hR).1 (mem_Ico.mp hR).2).trans_eq ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*r-r = r by omega]

/-- The averaged primitive. -/
theorem primitive_avg (hr : 0 < r) (w : ∀ R, r ≤ R → R < 2*r → Window H β C κ l L R F Φ Δ) (hP : Pairing H₀ H β l b D j c z u m) (hB : ∀ R, r ≤ R → R < 2*r → Balance H β κ l L R D j s K) (hb : 1 ≤ b) (hK : 0 ≤ K) (e : ι)
    (hfar : ∀ i, P i → ∀ x, F x ≠ 0 → ((l+8*r:ℕ):ℝ) < |(i.val:ℝ)-x|) : deviation H β (avg r fun R => primitive H β R F D c z e) ≤ primCost C b K l (Fintype.card (ι × ι))*(2*r*√Φ+L^3*√(Φ*(2*r))+tail κ l n L) ∧
      ‖avg r fun R => primitive H β R F D c z e‖ ≤ (n+3)*(2*(1+Fintype.card (ι × ι))*(16*r+1)^2*b^4) ∧ Avoid P (avg r fun R => primitive H β R F D c z e) := by
  have w₀ := w r le_rfl (by omega)
  have hH := w₀.rates.herm
  have hC := w₀.rates.one_le
  have hb₀ : 0 < b := by linarith
  have hΦ : 0 ≤ Φ := (sum_nonneg fun _ _ => sq_nonneg _).trans w₀.total
  refine ⟨avg_dev hH hr _ fun R h₁ h₂ => ?_,avg_norm hr _ fun R h₁ h₂ => ?_,(Avoid.sum _ _ fun R hR => ?_).smul _⟩
  · have h₂' : (R:ℝ) ≤ 2*r := by exact_mod_cast h₂.le
    refine ((w R h₁ h₂).primitive_sharp hP (hB R h₁ h₂) hb hK e).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂' (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₂' hΦ)) (by positivity))) le_rfl) ?_)
    unfold primCost nearCost
    positivity
  · have h₂' : (R:ℝ) ≤ 2*r := by exact_mod_cast h₂.le
    obtain ⟨X,e₁,-,hX⟩ := primitive_local (F:=F) (β:=β) hP hH hb R e
    rw [e₁]
    refine (norm_sum_le_of_le _ fun x _ => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,box_card,Nat.cast_add,Nat.cast_ofNat])
    rw [norm_smul]
    refine (mul_le_mul (w₀.weight x) (hX x) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    have h₃ : (8*(R:ℝ)+1)^2 ≤ (16*r+1)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    gcongr
  · have h₂ := (mem_Ico.mp hR).2
    obtain ⟨X,e₁,hX,-⟩ := primitive_local (F:=F) (β:=β) hP hH hb R e
    rw [e₁]
    refine Avoid.sum _ _ fun x _ => ?_
    by_cases hx : F x = 0
    · rw [hx,zero_smul]
      exact Avoid.zero
    · refine (Avoid.mono (hX x) fun i hi => lt_of_le_of_lt ?_ (hfar i hi x hx)).smul _
      exact_mod_cast (by omega : l+4*R ≤ l+8*r)

variable {A₀ e₀ N₀ A₁ N₁ ε₁ A₂ N₂ ε₂ : ℝ} {x : ℤ} {h w k : ℕ} {lo hi : ℤ}

/-- The products of three operators are replaced by their remainders. -/
theorem five_remainders (hH : Hᴴ = H) (hc : ∀ p, ‖c p‖ ≤ b) (hb : 0 ≤ b) (e : ι) {V Y : Obs d (n+1)} (hV : deviation H β V ≤ A₁ ∧ ‖V‖ ≤ N₁ ∧ Avoid P V) (T W E : ι × ι → Fin 5 → Obs d (n+1))
    (hflow : deviation H β (dot H₀ V-Y-∑ p, c p•∑ i, sign i•T p i) ≤ ε₁) (hE : ∀ p i, deviation H β (T p i-(dot H₀ (W p i)-E p i)) ≤ ε₂) (hW : ∀ p i, deviation H β (W p i) ≤ A₂ ∧ ‖W p i‖ ≤ N₂ ∧ Avoid P (W p i)) :
    Prim H₀ H β P (A₁+Fintype.card (ι × ι)*(b*(5*A₂))) (ε₁+Fintype.card (ι × ι)*(b*(5*ε₂))) (N₁+Fintype.card (ι × ι)*(b*(5*N₂))) (Y-∑ p, c p•∑ i, sign i•E p i) := by
  have five (X : ι × ι → Fin 5 → Obs d (n+1)) {t : ℝ} (hX : ∀ p i, deviation H β (X p i) ≤ t) : deviation H β (∑ p, c p•∑ i, sign i•X p i) ≤ Fintype.card (ι × ι)*(b*(5*t)) := by
    refine (dev_sum hH _ _).trans ((sum_le_sum (g:=fun _ => b*(5*t)) fun p _ => ?_).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
    rw [dev_smul hH]
    refine mul_le_mul (hc p) ((dev_sum hH _ _).trans ((sum_le_sum (g:=fun _ => t) fun i _ => ?_).trans_eq (by simp))) (dev_nonneg _ _ _) hb
    rw [dev_smul hH,sign_norm,one_mul]
    exact hX p i
  refine ⟨V-∑ p, c p•∑ i, sign i•W p i,?_,?_,?_,?_⟩
  · exact (dev_sub hH _ _).trans (add_le_add hV.1 (five W fun p i => (hW p i).1))
  · have e₁ : dot H₀ (V-∑ p, c p•∑ i, sign i•W p i)-(Y-∑ p, c p•∑ i, sign i•E p i) = dot H₀ V-Y-∑ p, c p•∑ i, sign i•T p i+∑ p, c p•∑ i, sign i•(T p i-(dot H₀ (W p i)-E p i)) := by
      simp only [map_sub,map_sum,map_smul,smul_sub,sum_sub_distrib]
      abel
    rw [e₁]
    exact (deviation_sum _ _ _ _ hH).trans (add_le_add hflow (five _ hE))
  · refine (norm_sub_le _ _).trans (add_le_add hV.2.1 ?_)
    refine (norm_sum_le_of_le (n:=fun _ => b*(5*N₂)) _ fun p _ => ?_).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
    rw [norm_smul]
    refine mul_le_mul (hc p) ((norm_sum_le_of_le (n:=fun _ => N₂) _ fun i _ => ?_).trans_eq (by simp)) (norm_nonneg _) hb
    rw [norm_smul,sign_norm,one_mul]
    exact (hW p i).2.1
  · exact hV.2.2.sub (Avoid.sum _ _ fun p _ => (Avoid.sum _ _ fun i _ => (hW p i).2.2.smul _).smul _)

theorem coefficient_total {I : Type*} [Fintype I] (v : I → ℂ) {t : ℝ} (h : ∀ p, ‖v p‖ ≤ t) : ∑ p, ‖v p‖ ≤ Fintype.card I*t := (sum_le_sum fun p _ => h p).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

theorem edge_terms (hH : Hᴴ = H) (hw : 0 < w) (hS : ∀ i, Short H₀ H β P A₀ e₀ N₀ (j i) (2*w) lo hi) (hlo : lo ≤ x) (hhi : x+h+2*w ≤ hi) (hx : 0 ≤ x) (hx' : x+h+2*w ≤ n) (v : ι × ι → ℂ) {t : ℝ} (hv : ∀ p, ‖v p‖ ≤ t) (ht : 0 ≤ t) (e : ι) :
    Prim H₀ H β P (Fintype.card (ι × ι)*t*(2*A₀)) (Fintype.card (ι × ι)*t*(2*e₀)) (Fintype.card (ι × ι)*t*(2*N₀)) (∑ p : ι × ι, v p•(lump (j p.1) x h-∑ y ∈ box n, ramp x h w y•j p.1 y)) := by
  obtain ⟨hA₀,he₀,hN₀⟩ : 0 ≤ A₀ ∧ 0 ≤ e₀ ∧ 0 ≤ N₀ := (hS e).nonneg (by omega)
  exact Prim.sum hH univ v _ (fun p _ => (hS p.1).edge hH hw le_rfl hlo hhi (by omega) (by omega)) (coefficient_total _ hv) (by positivity) (by positivity) (by positivity)

theorem Short.smear_avg {j : ℤ → Obs d (n+1)} (hH : Hᴴ = H) (hr : 0 < r) (hw : 0 < w) (hrw : 2*r ≤ w) (hS : Short H₀ H β P A₀ e₀ N₀ j (2*w) lo hi) (hlo : lo ≤ x) (hhi : x+h+4*w ≤ hi) (hx : 0 ≤ x) (hx' : x+h+4*w ≤ n) :
    Prim H₀ H β P (4*A₀) (4*e₀) (4*N₀) (avg r fun R => smeared R (ramp x h w) j) := by
  have hR' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨hA₀,he₀,hN₀⟩ := hS.nonneg (by omega)
  unfold avg
  rw [smul_sum]
  have key := Prim.sum (Z:=1) (A:=4*A₀) (e:=4*e₀) (N:=4*N₀) hH (Ico r (2*r)) (fun _ => (r:ℂ)⁻¹) (fun R => smeared R (ramp x h w) j) (fun R hR => by
    have := mem_Ico.mp hR
    exact hS.smear hH hw (by omega) (by omega) hlo (by omega) hx (by omega)) (le_of_eq (by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*r-r = r by omega,norm_inv,Complex.norm_natCast,mul_inv_cancel₀ hR'.ne'])) (by positivity) (by positivity) (by positivity)
  simpa only [one_mul] using key

theorem smear_terms (hH : Hᴴ = H) (hr : 0 < r) (hw : 0 < w) (hrw : 2*r ≤ w) (hS : ∀ i, Short H₀ H β P A₀ e₀ N₀ (j i) (2*w) lo hi) (hlo : lo ≤ x) (hhi : x+h+4*w ≤ hi) (hx : 0 ≤ x) (hx' : x+h+4*w ≤ n) (v : ι × ι → ℂ) {t : ℝ} (hv : ∀ p, ‖v p‖ ≤ t)
    (ht : 0 ≤ t) (e : ι) : Prim H₀ H β P (Fintype.card (ι × ι)*t*(4*A₀)) (Fintype.card (ι × ι)*t*(4*e₀)) (Fintype.card (ι × ι)*t*(4*N₀)) (∑ p : ι × ι, v p•avg r fun R => smeared R (ramp x h w) (j p.2)) := by
  obtain ⟨hA₀,he₀,hN₀⟩ : 0 ≤ A₀ ∧ 0 ≤ e₀ ∧ 0 ≤ N₀ := (hS e).nonneg (by omega)
  exact Prim.sum hH univ v _ (fun p _ => (hS p.2).smear_avg hH hr hw hrw hlo hhi hx hx') (coefficient_total _ hv) (by positivity) (by positivity) (by positivity)

theorem slope_terms (hH : Hᴴ = H) (hw : 0 < w) (hrw : 2*r ≤ w) (hS : ∀ i, Short H₀ H β P A₀ e₀ N₀ (j i) (2*w) lo hi) (hlo : lo+1 ≤ x) (hhi : x+h+2*w ≤ hi) (hx : 0 ≤ x) (hx' : x+h+2*w ≤ n) (v : ι × ι → ℂ) {t : ℝ} (hv : ∀ p, ‖v p‖ ≤ t*(4*r)) (ht : 0 ≤ t)
    (e : ι) : Prim H₀ H β P (Fintype.card (ι × ι)*t*(4*A₀)) (Fintype.card (ι × ι)*t*(4*e₀)) (Fintype.card (ι × ι)*t*(4*N₀)) (∑ p : ι × ι, v p•∑ y ∈ box n, (ramp x h w y-ramp x h w (y-1))•j p.1 (y-1)) := by
  obtain ⟨hA₀,he₀,hN₀⟩ : 0 ≤ A₀ ∧ 0 ≤ e₀ ∧ 0 ≤ N₀ := (hS e).nonneg (by omega)
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hrw' : 2*(r:ℝ) ≤ w := by exact_mod_cast hrw
  have key := Prim.sum hH univ v _ (fun p _ => (hS p.1).slope hH hw (by omega) hlo hhi hx (by omega)) (coefficient_total _ hv) (by positivity) (by positivity) (by positivity)
  have hq {y : ℝ} (hy : 0 ≤ y) : Fintype.card (ι × ι)*(t*(4*r))*(2*y/w) ≤ Fintype.card (ι × ι)*t*(4*y) := by
    have : 2*(r:ℝ)/w ≤ 1 := (div_le_one hw').mpr hrw'
    calc _ = Fintype.card (ι × ι)*t*(4*y)*(2*r/w) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) this
  exact key.mono (hq hA₀) (hq he₀) (hq hN₀)

/-- **Currents on a block at one size of the cutoff.** The operators `E` remain. -/
theorem one_size (hH : Hᴴ = H) (hr : 0 < r) (hw : 0 < w) (hrw : 2*r ≤ w) (hS : ∀ i, Short H₀ H β P A₀ e₀ N₀ (j i) (2*w) lo hi) (hlo : lo+1 ≤ x) (hhi : x+h+4*w ≤ hi) (hx : 0 ≤ x) (hx' : x+h+4*w ≤ n)
    (hc : ∀ p, ‖c p‖ ≤ b) (hs : ∀ i e, ‖s i e‖ ≤ K) (hb : 0 ≤ b) (hK : 0 ≤ K) (e : ι) (V : Obs d (n+1)) (hV : deviation H β V ≤ A₁ ∧ ‖V‖ ≤ N₁ ∧ Avoid P V)
    (hflow : deviation H β (dot H₀ V-∑ p : ι × ι, (2*c p*s p.2 e)•∑ y ∈ box n, ramp x h w y•j p.1 y-∑ p, c p•∑ i, sign i•product₃ L r (ramp x h w) D j p e i+
      ∑ p : ι × ι, (c p*s p.1 e)•avg r (fun R => smeared R (ramp x h w) (j p.2))-∑ p : ι × ι, (c p*(s p.2 e*avg r (mass L)))•∑ y ∈ box n, (ramp x h w y-ramp x h w (y-1))•j p.1 (y-1)) ≤ ε₁)
    (W E : ι × ι → Fin 5 → Obs d (n+1)) (hE : ∀ p i, deviation H β (product₃ L r (ramp x h w) D j p e i-(dot H₀ (W p i)-E p i)) ≤ ε₂) (hW : ∀ p i, deviation H β (W p i) ≤ A₂ ∧ ‖W p i‖ ≤ N₂ ∧ Avoid P (W p i)) :
    Prim H₀ H β P (Fintype.card (ι × ι)*(b*(12*K*A₀+5*A₂))+A₁) (Fintype.card (ι × ι)*(b*(12*K*e₀+5*ε₂))+ε₁) (Fintype.card (ι × ι)*(b*(12*K*N₀+5*N₂))+N₁)
      (∑ p : ι × ι, (2*c p*s p.2 e)•lump (j p.1) x h-∑ p, c p•∑ i, sign i•E p i) := by
  have cs (p : ι × ι) (i : ι) : ‖c p*s i e‖ ≤ b*K := by
    rw [norm_mul]
    exact mul_le_mul (hc p) (hs i e) (norm_nonneg _) hb
  have k₁ := edge_terms (β:=β) (h:=h) hH hw hS (by omega : lo ≤ x) (by omega) hx (by omega) (fun p => 2*c p*s p.2 e) (t:=2*(b*K)) (fun p => by
    rw [mul_assoc,norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (cs p p.2) (by norm_num)) (by positivity) e
  have k₂ := smear_terms (β:=β) hH hr hw hrw hS (by omega : lo ≤ x) hhi hx hx' (fun p => c p*s p.1 e) (fun p => cs p p.1) (by positivity) e
  have k₃ := slope_terms (β:=β) hH hw hrw hS hlo (by omega : x+h+2*w ≤ hi) hx (by omega) (fun p => c p*(s p.2 e*avg r (mass L))) (t:=b*K) (fun p => by
    rw [norm_mul,norm_mul,mul_assoc b]
    refine mul_le_mul (hc p) (mul_le_mul (hs _ e) (avg_const hr _ fun R _ h₂ => (mass_norm L R).trans ?_) (norm_nonneg _) hK) (by positivity) hb
    have : (R:ℝ) ≤ 2*r := by exact_mod_cast h₂.le
    linarith) (by positivity) e
  simp only [smul_sub] at k₁
  rw [sum_sub_distrib] at k₁
  generalize ∑ p : ι × ι, (2*c p*s p.2 e)•lump (j p.1) x h = T₀ at k₁ ⊢
  generalize ∑ p : ι × ι, (2*c p*s p.2 e)•∑ y ∈ box n, ramp x h w y•j p.1 y = T₁ at k₁ hflow
  generalize ∑ p : ι × ι, (c p*s p.1 e)•avg r (fun R => smeared R (ramp x h w) (j p.2)) = T₂ at k₂ hflow
  generalize ∑ p : ι × ι, (c p*(s p.2 e*avg r (mass L)))•∑ y ∈ box n, (ramp x h w y-ramp x h w (y-1))•j p.1 (y-1) = T₃ at k₃ hflow
  have k₄ := five_remainders (ε₁:=ε₁) hH hc hb e (Y:=T₁-T₂+T₃) hV (fun p i => product₃ L r (ramp x h w) D j p e i) W E (by
    rw [show dot H₀ V-T₁-∑ p, c p•∑ i, sign i•product₃ L r (ramp x h w) D j p e i+T₂-T₃ = dot H₀ V-(T₁-T₂+T₃)-∑ p, c p•∑ i, sign i•product₃ L r (ramp x h w) D j p e i by abel] at hflow
    exact hflow) hE hW
  have key := ((k₁.add hH k₂).sub hH k₃).add hH k₄
  rw [show T₀-T₁+T₂-T₃+(T₁-T₂+T₃-∑ p, c p•∑ i, sign i•E p i) = T₀-∑ p, c p•∑ i, sign i•E p i by abel] at key
  exact key.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

end Kpz.ThermalOrder
