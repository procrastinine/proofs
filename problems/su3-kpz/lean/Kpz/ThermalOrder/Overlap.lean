import Kpz.ThermalOrder.TestVector

/-!
# The coupling of the current to the ordered pairs

The correlation of the current with the full ordered sum equals the correlation of the operator at the left end with the total charge, up to an exponentially small error. The ordered pairs with a cutoff
have the same correlation with a current in the interior of their block.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

variable {d n : ℕ} [NeZero d] {H : Obs d (n+1)} {β C κ : ℝ} {l g : ℕ}

omit [NeZero d] in
/-- Operators near positions on one side of a given position leave the operator at this position alone. -/
theorem alone_near {x : ℤ} {X : Obs d (n+1)} {S : Set (Obs d (n+1))} (hX : Near l x X) (h : (∀ Y ∈ S, ∃ y : ℤ, Near l y Y ∧ x+g ≤ y) ∨ ∀ Y ∈ S, ∃ y : ℤ, Near l y Y ∧ y+g ≤ x) :
    Alone ((g:ℝ)-2*l) X S := by
  rcases h with h | h
  · refine ⟨x+l,x+g-l,by linarith,.inl ⟨Avoid.mono hX fun k hk => lt_of_lt_of_le (by linarith) (le_abs_self _),fun Y hY => ?_⟩⟩
    obtain ⟨y,hy,hxy⟩ := h Y hY
    have : (x:ℝ)+g ≤ y := by exact_mod_cast hxy
    exact Avoid.mono hy fun k hk => by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · refine ⟨x-g+l,x-l,by linarith,.inr ⟨Avoid.mono hX fun k hk => by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _),fun Y hY => ?_⟩⟩
    obtain ⟨y,hy,hxy⟩ := h Y hY
    have : (y:ℝ)+g ≤ x := by exact_mod_cast hxy
    exact Avoid.mono hy fun k hk => lt_of_lt_of_le (by linarith) (le_abs_self _)

omit [NeZero d] in
theorem Alone.mul {g : ℝ} {X A B : Obs d (n+1)} (h : Alone g X {A,B}) : Alone g X {A*B} := by
  obtain ⟨a,b,hab,h | h⟩ := h
  · exact ⟨a,b,hab,.inl ⟨h.1,by rintro _ rfl; exact (h.2 A (by simp)).mul (h.2 B (by simp))⟩⟩
  · exact ⟨a,b,hab,.inr ⟨h.1,by rintro _ rfl; exact (h.2 A (by simp)).mul (h.2 B (by simp))⟩⟩

/-- Two operators far from each other are nearly uncorrelated. -/
theorem pair_far (hr : Rates H β C κ) {x y : ℤ} {X A : Obs d (n+1)} (hX : Near l x X) (hA : Near l y A) (zX : gibbs H β X = 0) (hg : 2*l < g) (h : (g:ℤ) ≤ |x-y|) :
    ‖gibbs H β (X*A)‖ ≤ C*Real.exp (-(κ*((g:ℝ)-2*l)))*(‖X‖*‖A‖) := by
  have hg' : (0:ℝ) < g-2*l := by
    have : 2*(l:ℝ) < g := by exact_mod_cast hg
    linarith
  refine (alone_near hX ?_).small hr hg' zX
  rcases le_abs.mp h with h | h
  · exact .inr (by rintro _ rfl; exact ⟨y,hA,by omega⟩)
  · exact .inl (by rintro _ rfl; exact ⟨y,hA,by omega⟩)

/-- Three operators with mean zero at positions that are not all close have a small joint expectation. -/
theorem three_far (hr : Rates H β C κ) {x u v : ℤ} {X A B : Obs d (n+1)} (hX : Near l x X) (hA : Near l u A) (hB : Near l v B) (zX : gibbs H β X = 0) (zA : gibbs H β A = 0) (zB : gibbs H β B = 0)
    (hg : 2*l < g) (h : (2*g:ℤ) ≤ |x-u| ∨ (2*g:ℤ) ≤ |v-u|) : ‖gibbs H β (X*(A*B))‖ ≤ C*Real.exp (-(κ*((g:ℝ)-2*l)))*(‖X‖*(‖A‖*‖B‖)) := by
  have hC := hr.one_le
  have hg' : (0:ℝ) < g-2*l := by
    have : 2*(l:ℝ) < g := by exact_mod_cast hg
    linarith
  have hE : 0 ≤ C*Real.exp (-(κ*((g:ℝ)-2*l))) := by positivity
  have caseX (h : Alone ((g:ℝ)-2*l) X {A,B}) : ‖gibbs H β (X*(A*B))‖ ≤ C*Real.exp (-(κ*((g:ℝ)-2*l)))*(‖X‖*(‖A‖*‖B‖)) :=
    (h.mul.small hr hg' zX).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)) hE)
  have caseA (h : Alone ((g:ℝ)-2*l) A {X,B}) : ‖gibbs H β (X*(A*B))‖ ≤ C*Real.exp (-(κ*((g:ℝ)-2*l)))*(‖X‖*(‖A‖*‖B‖)) := by
    have hc := (h.subset (by simp : ({X} : Set _) ⊆ _)).commute hg'
    rw [← Matrix.mul_assoc,← hc.eq,Matrix.mul_assoc]
    refine (h.mul.small hr hg' zA).trans (mul_le_mul_of_nonneg_left ?_ hE)
    calc _ ≤ ‖A‖*(‖X‖*‖B‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by ring
  have caseB (h : Alone ((g:ℝ)-2*l) B {X,A}) : ‖gibbs H β (X*(A*B))‖ ≤ C*Real.exp (-(κ*((g:ℝ)-2*l)))*(‖X‖*(‖A‖*‖B‖)) := by
    rw [← Matrix.mul_assoc,← (h.mul.commute hg').eq]
    refine (h.mul.small hr hg' zB).trans (mul_le_mul_of_nonneg_left ?_ hE)
    calc _ ≤ ‖B‖*(‖X‖*‖A‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by ring
  have hcases : (x+g ≤ u ∧ x+g ≤ v) ∨ (u+g ≤ x ∧ v+g ≤ x) ∨ (u+g ≤ x ∧ u+g ≤ v) ∨ (x+g ≤ u ∧ v+g ≤ u) ∨ (v+g ≤ x ∧ v+g ≤ u) ∨ (x+g ≤ v ∧ u+g ≤ v) := by
    simp only [le_abs] at h
    omega
  rcases hcases with h | h | h | h | h | h
  · exact caseX (alone_near hX (.inl (by rintro _ (rfl | rfl); exacts [⟨u,hA,h.1⟩,⟨v,hB,h.2⟩])))
  · exact caseX (alone_near hX (.inr (by rintro _ (rfl | rfl); exacts [⟨u,hA,h.1⟩,⟨v,hB,h.2⟩])))
  · exact caseA (alone_near hA (.inl (by rintro _ (rfl | rfl); exacts [⟨x,hX,h.1⟩,⟨v,hB,h.2⟩])))
  · exact caseA (alone_near hA (.inr (by rintro _ (rfl | rfl); exacts [⟨x,hX,h.1⟩,⟨v,hB,h.2⟩])))
  · exact caseB (alone_near hB (.inl (by rintro _ (rfl | rfl); exacts [⟨x,hX,h.1⟩,⟨u,hA,h.2⟩])))
  · exact caseB (alone_near hB (.inr (by rintro _ (rfl | rfl); exacts [⟨x,hX,h.1⟩,⟨u,hA,h.2⟩])))

/-- The weights of the full ordered sum. -/
def step (r : ℤ) : ℂ := if 1 ≤ r then 1 else 0

section Comparison
variable {J : Type} [Fintype J] {b : ℝ} {c : J → ℂ} {z : ℤ → Obs d (n+1)} {A B : J → ℤ → Obs d (n+1)} {X : Obs d (n+1)} {x : ℤ}

/-- The cutoff and the restriction to a long block do not change the correlations with an operator inside the block. -/
theorem truncation (hr : Rates H β C κ) (hA : ∀ i, Field H β l b (A i)) (hB : ∀ i, Field H β l b (B i)) (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) (hz : ∀ x : ℤ, Near l x (z x)) (hz' : ∀ x, ‖z x‖ ≤ b)
    (hX : Near l x X) (zX : gibbs H β X = 0) (hg : 2*l < g) {a : ℤ → ℂ} (ha : ∀ r, ‖step r-a r‖ ≤ 1) (ha' : ∀ r, step r ≠ a r → 2*g ≤ r) {s : Finset ℤ} (hs : s ⊆ box n)
    (hs' : ∀ u ∈ box n, u ∉ s → (2*g:ℤ) ≤ |x-u|) :
    ‖gibbs H β (X*∑ u ∈ box n, mixed c z step A B u)-gibbs H β (X*∑ u ∈ s, mixed c z a A B u)‖ ≤ (1+Fintype.card J)*((n+3)^2*(C*Real.exp (-(κ*((g:ℝ)-2*l)))*(‖X‖*b^3))) := by
  have hC := hr.one_le
  have hb₀ : 0 ≤ b := by linarith
  let E := C*Real.exp (-(κ*((g:ℝ)-2*l)))
  have hE : 0 ≤ E := by positivity
  let e (u r : ℤ) : ℂ := if u ∈ s then step r-a r else step r
  let y (u : ℤ) : Obs d (n+1) := if u ∈ s then 0 else z u
  have he (u r : ℤ) : ‖e u r‖ ≤ 1 := by
    simp only [e]
    split
    · exact ha r
    · unfold step
      split <;> simp
  have hdiff : X*∑ u ∈ box n, mixed c z step A B u-X*∑ u ∈ s, mixed c z a A B u = ∑ u ∈ box n, X*y u+∑ i, ∑ u ∈ box n, ∑ v ∈ box n, (c i*e u (v-u))•(X*(A i u*B i v)) := by
    have h₁ : ∑ u ∈ s, mixed c z a A B u = ∑ u ∈ box n, if u ∈ s then mixed c z a A B u else 0 := by rw [sum_ite_mem,inter_eq_right.mpr hs]
    rw [h₁,← mul_sub,← sum_sub_distrib,mul_sum,sum_comm (s:=univ),← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have h₂ : ∑ i, ∑ v ∈ box n, (c i*e u (v-u))•(X*(A i u*B i v)) = X*∑ i, c i•row (e u) (A i) (B i) u := by
      simp only [row,mul_sum,smul_sum,mul_smul_comm,smul_smul]
    rw [h₂,← mul_add]
    congr 1
    by_cases hu : u ∈ s
    · simp only [y,e,ite_eq_left hu,mixed,row,sub_smul,sum_sub_distrib,smul_sub]
      abel
    · simp only [y,e,ite_eq_right hu,mixed,sub_zero]
  rw [← gibbs_sub,hdiff,gibbs_add,gibbs_sum,gibbs_sum]
  have h₁ (u : ℤ) (hu : u ∈ box n) : ‖gibbs H β (X*y u)‖ ≤ E*(‖X‖*b^3) := by
    by_cases h : u ∈ s
    · simp only [y,ite_eq_left h,mul_zero]
      rw [show gibbs H β (0:Obs d (n+1)) = 0 by simp [gibbs],norm_zero]
      positivity
    · simp only [y,ite_eq_right h]
      refine (pair_far hr hX (hz u) zX hg (le_trans (by omega) (hs' u hu h))).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hz' u).trans (le_self_pow₀ hb (by norm_num))) (norm_nonneg _)) hE)
  have h₂ (i : J) (u : ℤ) (hu : u ∈ box n) (v : ℤ) : ‖gibbs H β ((c i*e u (v-u))•(X*(A i u*B i v)))‖ ≤ E*(‖X‖*b^3) := by
    rw [gibbs_smul,norm_mul]
    by_cases h : e u (v-u) = 0
    · rw [h,mul_zero,norm_zero,zero_mul]
      positivity
    · have hfar : (2*g:ℤ) ≤ |x-u| ∨ (2*g:ℤ) ≤ |v-u| := by
        by_cases hs₁ : u ∈ s
        · right
          simp only [e,ite_eq_left hs₁] at h
          exact (ha' _ (sub_ne_zero.mp h)).trans (le_abs_self _)
        · exact .inl (hs' u hu hs₁)
      have h₃ := three_far hr hX ((hA i).near u) ((hB i).near v) zX ((hA i).mean u) ((hB i).mean v) hg hfar
      have h₄ : ‖c i*e u (v-u)‖ ≤ b := by
        rw [norm_mul]
        exact (mul_le_mul (hc i) (he _ _) (norm_nonneg _) hb₀).trans_eq (mul_one b)
      calc _ ≤ b*(E*(‖X‖*(‖A i u‖*‖B i v‖))) := mul_le_mul h₄ h₃ (norm_nonneg _) hb₀
        _ ≤ b*(E*(‖X‖*(b*b))) := by
          have := (hA i).norm u
          have := (hB i).norm v
          gcongr
        _ = _ := by ring
  have hn : (1:ℝ) ≤ n+3 := by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  have hP : 0 ≤ E*(‖X‖*b^3) := by positivity
  have hcard : ((box n).card:ℝ) = n+3 := by rw [box_card]; push_cast; rfl
  have k₁ : ‖∑ u ∈ box n, gibbs H β (X*y u)‖ ≤ (n+3)^2*(E*(‖X‖*b^3)) := by
    refine (norm_sum_le_of_le _ h₁).trans ?_
    rw [sum_const,nsmul_eq_mul,hcard]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hn (by norm_num)) hP
  have k₂ : ‖∑ i, gibbs H β (∑ u ∈ box n, ∑ v ∈ box n, (c i*e u (v-u))•(X*(A i u*B i v)))‖ ≤ Fintype.card J*((n+3)^2*(E*(‖X‖*b^3))) := by
    refine (norm_sum_le_of_le (n:=fun _ => (n+3)^2*(E*(‖X‖*b^3))) _ fun i _ => ?_).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
    rw [gibbs_sum]
    refine (norm_sum_le_of_le (n:=fun _ => (n+3)*(E*(‖X‖*b^3))) _ fun u hu => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,hcard]; ring)
    rw [gibbs_sum]
    exact (norm_sum_le_of_le _ fun v _ => h₂ i u hu v).trans_eq (by rw [sum_const,nsmul_eq_mul,hcard])
  refine (norm_add_le _ _).trans ((add_le_add k₁ k₂).trans_eq (by ring))

end Comparison

/-- A sum over the sites of the chain. -/
theorem sum_box {M : Type*} [AddCommMonoid M] (f : ℤ → M) (h : ∀ x : ℤ, ¬(0 ≤ x ∧ x ≤ n) → f x = 0) : ∑ x ∈ box n, f x = ∑ y ∈ Ico 0 (n+1), f (y:ℕ) := by
  symm
  refine sum_bij_ne_zero (fun y _ _ => (y:ℤ)) (fun y hy _ => ?_) (fun a _ _ b _ _ h => by exact_mod_cast h) (fun x _ hx => ?_) (fun _ _ _ => rfl)
  · have := mem_Ico.mp hy
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · have h₁ : 0 ≤ x ∧ x ≤ n := by
      by_contra hc
      exact hx (h x hc)
    have e : ((x.toNat:ℕ):ℤ) = x := by omega
    exact ⟨x.toNat,mem_Ico.mpr ⟨by omega,by omega⟩,by rw [e]; exact hx,e⟩

variable {η : Bond d} {ψ : One d} {w m : ℕ} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z L R : Obs d w} {q : One d}

/-- The local corrections at the sites of the chain. -/
def inside (Z : Obs d w) (n : ℕ) (x : ℤ) : Obs d (n+1) := if 0 ≤ x ∧ x ≤ n then placeAt Z n x else 0

/-- The ordered sum in terms of weights. -/
theorem ordered_box : ordered D c Z n = ∑ u ∈ box n, mixed (fun p => (c p:ℂ)) (inside Z n) step (fun p => spinAt (D p.1) n) (fun p => spinAt (D p.2) n) u := by
  rw [sum_box]
  · refine sum_congr rfl fun x hx => ?_
    have hx' := mem_Ico.mp hx
    rw [first,mixed,inside,ite_eq_left (by omega)]
    refine congrArg _ (sum_congr rfl fun p _ => ?_)
    rw [row,sum_box _ fun v hv => by rw [spinAt_outside _ hv,mul_zero,smul_zero],mul_sum]
    congr 1
    have e := sum_subset (s₁:=Ico (x+1) (n+1)) (s₂:=Ico 0 (n+1)) (f:=fun y : ℕ => step (y-x)•(spinAt (D p.1) n x*spinAt (D p.2) n y)) (fun y hy => mem_Ico.mpr ⟨Nat.zero_le y,(mem_Ico.mp hy).2⟩) fun y hy hy' => by
      have h₁ := mem_Ico.mp hy
      have h₂ : ¬(1:ℤ) ≤ (y:ℤ)-x := fun h => hy' (mem_Ico.mpr ⟨by omega,h₁.2⟩)
      simp only [step,ite_eq_right h₂,zero_smul]
    rw [← e]
    refine sum_congr rfl fun y hy => ?_
    have h₁ := (mem_Ico.mp hy).1
    have h₂ : (1:ℤ) ≤ (y:ℤ)-x := by omega
    simp only [step,ite_eq_left h₂,one_smul]
  · intro x hx
    rw [mixed,inside,ite_eq_right hx,zero_add]
    exact sum_eq_zero fun p _ => by
      rw [row,sum_eq_zero fun y _ => by rw [spinAt_outside _ hx,zero_mul,smul_zero],smul_zero]

/-- The charge of the sites from `x` on. -/
def tailSpin (q : One d) (n x : ℕ) : Obs d (n+1) := ∑ y ∈ Ico x (n+1), spinAt q n y

/-- The correlation of a current with the ordered sum in terms of the operators at the ends. -/
theorem EndConserved.correlation (h : EndConserved η D c Z L R m) (hψ : Admissible η ψ) (hc : η.Conserves q) (hm : m ≤ n) {x : ℕ} (hx : x ≤ n) :
    gibbs (fieldEnergy η β ψ n) 1 (placeAt (η.jcur2 q) n x*ordered D c Z n) = gibbs (fieldEnergy η β ψ n) 1 (tailSpin q n 0*placeAt L n 0)-gibbs (fieldEnergy η β ψ n) 1 (tailSpin q n (x+1)*placeAt L n 0)+
      gibbs (fieldEnergy η β ψ n) 1 ((tailSpin q n 0-tailSpin q n (x+1))*placeAt R n (n+1-w)) := by
  let O := ordered D c Z n
  have hO : dot (η.HZ 0 (n+1)) O = placeAt L n 0+placeAt R n (n+1-w) := h.ends n hm
  have h₁ : dot (η.HZ 0 (n+1)) (tailSpin q n (x+1)) = placeAt (η.jcur2 q) n x := spins_flow hc hx
  have h₀ : dot (η.HZ 0 (n+1)) (tailSpin q n 0) = 0 := by
    rw [tailSpin,sum_eq_sum_Ico_succ_bot (by omega),map_add,spin_flow hc,spins_flow hc (Nat.zero_le n),placeAt_outside _ (by simp)]
    simp
  have parts (A : Obs d (n+1)) : gibbs (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) A*O) = -(gibbs (fieldEnergy η β ψ n) 1 (A*placeAt L n 0)+gibbs (fieldEnergy η β ψ n) 1 (A*placeAt R n (n+1-w))) := by
    have h₂ := dot_mean (hψ.stationary β n).commute (A*O) 1
    rw [dot_mul,gibbs_add,hO,mul_add,gibbs_add] at h₂
    exact eq_neg_of_add_eq_zero_left h₂
  have k₁ := parts (tailSpin q n (x+1))
  have k₀ := parts (tailSpin q n 0)
  rw [h₀,zero_mul,show gibbs (fieldEnergy η β ψ n) 1 (0:Obs d (n+1)) = 0 by simp [gibbs]] at k₀
  rw [h₁] at k₁
  change gibbs _ _ (_*O) = _
  rw [k₁,Matrix.sub_mul,gibbs_sub]
  linear_combination -k₀

/-- **The coupling to the end response.** The correlation of a current in the interior of a long block with the truncated pairs on this block is the correlation of the operator at the left end with the
total charge, up to an exponentially small error. -/
theorem EndConserved.overlap (h : EndConserved η D c Z L R m) (hC : Charges η β ψ D) (hc : η.Conserves q) (hqψ : Commute q ψ) (hq : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x) = 0) : ∃ (l : ℕ) (A κ : ℝ), 0 < κ ∧ 0 < A ∧
    ∀ (n r g M : ℕ) (f : ℤ → ℂ) (a : ℤ) (x : ℕ), Taper r f → m ≤ n → 2*l < g → 2*g ≤ r → 0 ≤ a → a+M ≤ n+1 → a+2*g ≤ x → x+2*g ≤ a+M → ‖gibbs (fieldEnergy η β ψ n) 1 (placeAt (η.jcur2 q) n x*truncated D c Z n f (Ico a (a+M)))-
      gibbs (fieldEnergy η β ψ n) 1 (placeAt L n 0*sumSpin q (n+1))‖ ≤ A*((n+3)^2*Real.exp (-(κ*g))) := by
  obtain ⟨C,κ,hC₁,hκ,hr⟩ := rates_exist η β hC.field
  let l := w+3
  let b := scaleOf η D c Z L
  obtain ⟨hb,hb₁,hb₂,hb₃,hb₄⟩ := scaleOf_bounds η D c Z L
  have hb₀ : 0 < b := by linarith
  let N : ℝ := Fintype.card (ι × ι)
  let B := (1+N)*(‖η.jcur2 q‖*b^3)+‖q‖*‖L‖+‖q‖*‖R‖+1
  have hB : 0 < B := by positivity
  refine ⟨l,C*Real.exp (κ*(2*l))*B,κ,hκ,by positivity,fun n r g M f a x hf hm hg hgr ha hM hx hx' => ?_⟩
  have hH := hC.field.exponent β n
  let s := Ico a (a+M)
  let E := C*Real.exp (-(κ*((g:ℝ)-2*l)))
  have hE : 0 ≤ E := by positivity
  have hEe : E = C*Real.exp (κ*(2*l))*Real.exp (-(κ*g)) := by
    simp only [E]
    rw [mul_assoc C,← Real.exp_add]
    congr 2
    ring
  have hxn : x ≤ n := by omega
  have near₀ {X : Obs d w} (y : ℤ) : Near l y (placeAt X n y) := (placeAt_near X n y).mono (by simp only [l]; push_cast; linarith)
  have nearJ : Near l (x:ℤ) (placeAt (η.jcur2 q) n x) := (placeAt_near _ n x).mono (by simp only [l]; push_cast; linarith [show (0:ℝ) ≤ w from Nat.cast_nonneg w])
  have htrunc := truncation (hr n) (c:=fun p : ι × ι => (c p:ℂ)) (z:=inside Z n) (fun p => spin_field hC l n p.1 (hb₁ p.1).1) (fun p => spin_field hC l n p.2 (hb₁ p.2).1) hb
    (fun p => by rw [Complex.norm_real]; exact hb₂ p) (fun y => by
      unfold inside
      split
      · exact near₀ y
      · exact Avoid.zero) (fun y => by
      unfold inside
      split
      · exact (placeAt_norm _ _ _).trans hb₃
      · rw [norm_zero]
        exact hb₀.le) nearJ (current_mean hC.field hc n x) hg (a:=positive f) (fun y => by
      unfold step positive
      split
      · exact hf.rest y
      · simp) (fun y hy => by
      by_contra hc
      refine hy ?_
      unfold step positive
      split
      · rw [hf.one y (by rw [abs_of_nonneg (by omega)]; omega)]
      · rfl) (s:=s) (fun y hy => by
      have := mem_Ico.mp hy
      exact mem_Icc.mpr ⟨by omega,by omega⟩) fun y _ hy => by
      have hy' : y < a ∨ a+M ≤ y := by
        by_contra hc
        push Not at hc
        exact hy (mem_Ico.mpr hc)
      rw [le_abs]
      omega
  have htr : truncated D c Z n f s = ∑ u ∈ s, mixed (fun p => (c p:ℂ)) (inside Z n) (positive f) (fun p => spinAt (D p.1) n) (fun p => spinAt (D p.2) n) u := by
    refine sum_congr rfl fun u hu => ?_
    have := mem_Ico.mp hu
    rw [mixed,mixed,inside,ite_eq_left (by omega)]
  rw [← ordered_box,← htr,h.correlation hC.field hc hm hxn] at htrunc
  have hfar (S : Finset ℕ) (hS : S ⊆ Ico 0 (n+1)) {X : Obs d w} (y : ℤ) (hy : ∀ v ∈ S, (g:ℤ) ≤ |(v:ℤ)-y|) : ‖gibbs (fieldEnergy η β ψ n) 1 ((∑ v ∈ S, spinAt q n v)*placeAt X n y)‖ ≤ (n+3)^2*(E*(‖q‖*‖X‖)) := by
    rw [sum_mul,gibbs_sum]
    refine (norm_sum_le_of_le (n:=fun _ => E*(‖q‖*‖X‖)) _ fun v hv => ?_).trans ?_
    · exact (pair_far (hr n) (spinAt_near q n l v) (near₀ y) (hq n v) hg (hy v hv)).trans (mul_le_mul_of_nonneg_left (mul_le_mul (spinAt_norm _ _ _) (placeAt_norm _ _ _) (norm_nonneg _) (norm_nonneg _)) hE)
    · rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h₁ : S.card ≤ (n+3)^2 := by
        have h₂ : (n+3)*1 ≤ (n+3)*(n+3) := Nat.mul_le_mul_left _ (by omega)
        have h₃ := (card_le_card hS).trans_eq (Nat.card_Ico _ _)
        rw [sq]
        omega
      exact_mod_cast h₁
  have k₁ := hfar (Ico (x+1) (n+1)) (fun y hy => mem_Ico.mpr ⟨by omega,(mem_Ico.mp hy).2⟩) (X:=L) 0 fun v hv => by
    have := (mem_Ico.mp hv).1
    rw [sub_zero,abs_of_nonneg (by omega)]
    omega
  have k₂ := hfar (Ico 0 (x+1)) (fun y hy => mem_Ico.mpr ⟨by omega,by have := (mem_Ico.mp hy).2; omega⟩) (X:=R) (n+1-w) fun v hv => by
    have := (mem_Ico.mp hv).2
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    omega
  have e₁ : tailSpin q n 0-tailSpin q n (x+1) = ∑ v ∈ Ico 0 (x+1), spinAt q n v := by
    rw [sub_eq_iff_eq_add,tailSpin,tailSpin,sum_Ico_consecutive _ (by omega) (by omega)]
  have e₂ : gibbs (fieldEnergy η β ψ n) 1 (placeAt L n 0*sumSpin q (n+1)) = gibbs (fieldEnergy η β ψ n) 1 (tailSpin q n 0*placeAt L n 0) := by
    have e₃ : tailSpin q n 0 = sumSpin q (n+1) := by
      rw [← spinAt_total,sum_box _ fun v hv => spinAt_outside _ hv]
      rfl
    rw [e₃]
    exact (gibbs_cycle _ _ _ _ (hC.field.total hc hqψ β n)).symm
  rw [e₂]
  rw [e₁] at htrunc
  change ‖gibbs (fieldEnergy η β ψ n) 1 (tailSpin q n (x+1)*placeAt L n 0)‖ ≤ _ at k₁
  let α := gibbs (fieldEnergy η β ψ n) 1 (placeAt (η.jcur2 q) n x*truncated D c Z n f s)
  let α₀ := gibbs (fieldEnergy η β ψ n) 1 (tailSpin q n 0*placeAt L n 0)
  let α₁ := gibbs (fieldEnergy η β ψ n) 1 (tailSpin q n (x+1)*placeAt L n 0)
  let α₂ := gibbs (fieldEnergy η β ψ n) 1 ((∑ v ∈ Ico 0 (x+1), spinAt q n v)*placeAt R n (n+1-w))
  change ‖α₀-α₁+α₂-α‖ ≤ _ at htrunc
  change ‖α₁‖ ≤ _ at k₁
  change ‖α₂‖ ≤ _ at k₂
  change ‖α-α₀‖ ≤ _
  have e₃ : α-α₀ = -(α₀-α₁+α₂-α)-α₁+α₂ := by ring
  have hn₀ : (0:ℝ) ≤ (n+3)^2 := by positivity
  have k₃ : (1+N)*((n+3)^2*(E*(‖placeAt (η.jcur2 q) n x‖*b^3))) ≤ (1+N)*((n+3)^2*(E*(‖η.jcur2 q‖*b^3))) := by
    have := placeAt_norm (η.jcur2 q) n x
    gcongr
  rw [e₃]
  calc _ ≤ ‖α₀-α₁+α₂-α‖+‖α₁‖+‖α₂‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq ?_) le_rfl)
        rw [norm_neg]
    _ ≤ (1+N)*((n+3)^2*(E*(‖η.jcur2 q‖*b^3)))+(n+3)^2*(E*(‖q‖*‖L‖))+(n+3)^2*(E*(‖q‖*‖R‖)) := add_le_add (add_le_add (htrunc.trans k₃) k₁) k₂
    _ = (n+3)^2*E*((1+N)*(‖η.jcur2 q‖*b^3)+‖q‖*‖L‖+‖q‖*‖R‖) := by ring
    _ ≤ (n+3)^2*E*B := mul_le_mul_of_nonneg_left (by simp only [B]; linarith) (by positivity)
    _ = _ := by rw [hEe]; ring

end Kpz.ThermalOrder
