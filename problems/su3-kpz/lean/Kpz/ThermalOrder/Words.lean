import Kpz.ThermalOrder.Decay

/-!
# Products of separated letters

Two products of centred letters at separated positions are nearly orthogonal unless their positions match. The norm of a sum of such products is therefore comparable with the Euclidean norm
of its coefficients.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

variable {d n m : ℕ}

/-- Contractions with mean zero that act near a given position. -/
structure Letter (H : Obs d n) (β : ℝ) (l : ℕ) (A : ℤ → Obs d n) : Prop where
  near : ∀ x : ℤ, Near l x (A x)
  norm : ∀ x, ‖A x‖ ≤ 1
  mean : ∀ x, gibbs H β (A x) = 0

/-- The product of letters at given positions. -/
def word (G : Fin m → ℤ → Obs d n) (p : Fin m → ℤ) : Obs d n := ((List.finRange m).map fun i => G i (p i)).prod

/-- Exponential decay beyond the distance `2l`. -/
def decay (c : ℝ) (l : ℕ) (x : ℤ) : ℝ := Real.exp (-(c*max (|(x:ℝ)|-2*l) 0))

theorem decay_pos (c : ℝ) (l : ℕ) (x : ℤ) : 0 < decay c l x := Real.exp_pos _

theorem decay_le {c : ℝ} (hc : 0 < c) (l : ℕ) (x : ℤ) : decay c l x ≤ ∑ u ∈ Icc (-(2*l:ℤ)) (2*l), Real.exp (-(c*|((x-u:ℤ):ℝ)|)) := by
  have hs (u : ℤ) (hu : u ∈ Icc (-(2*l:ℤ)) (2*l)) : Real.exp (-(c*|((x-u:ℤ):ℝ)|)) ≤ ∑ u ∈ Icc (-(2*l:ℤ)) (2*l), Real.exp (-(c*|((x-u:ℤ):ℝ)|)) :=
    single_le_sum (f:=fun u : ℤ => Real.exp (-(c*|((x-u:ℤ):ℝ)|))) (fun _ _ => (Real.exp_pos _).le) hu
  rcases le_or_gt x (-(2*l:ℤ)) with h | h
  · refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))) (hs (-(2*l:ℤ)) (by simp))
    refine le_max_of_le_left ?_
    have h' : (x:ℝ) ≤ -(2*l) := by exact_mod_cast h
    push_cast
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by have : (0:ℝ) ≤ l := Nat.cast_nonneg l; linarith)]
    linarith
  rcases le_or_gt (2*l:ℤ) x with h₂ | h₂
  · refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))) (hs (2*l:ℤ) (by simp))
    refine le_max_of_le_left ?_
    have h' : (2*l:ℝ) ≤ x := by exact_mod_cast h₂
    push_cast
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by have : (0:ℝ) ≤ l := Nat.cast_nonneg l; linarith)]
  · refine le_trans ?_ (hs x (mem_Icc.mpr ⟨h.le,h₂.le⟩))
    rw [sub_self,Int.cast_zero,abs_zero,mul_zero,neg_zero,Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (le_max_right _ _)))

theorem summable_exp {c : ℝ} (hc : 0 < c) : Summable fun x : ℤ => Real.exp (-(c*|(x:ℝ)|)) := by
  have h : Summable fun x : ℕ => Real.exp (-(c*x)) := by
    have := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)
    refine this.congr fun x => ?_
    congr 1
    ring
  refine Summable.of_nat_of_neg ?_ ?_ <;> refine h.congr fun x => ?_ <;> simp

/-- The sum of the decay over positions grows at most linearly in the size of the letters. -/
theorem decay_sum {c : ℝ} (hc : 0 < c) : ∃ Θ : ℝ, 1 ≤ Θ ∧ ∀ (l : ℕ) (F : Finset ℤ) (p : ℤ), ∑ x ∈ F, decay c l (p-x) ≤ Θ*(l+1) := by
  let Θ := ∑' x : ℤ, Real.exp (-(c*|(x:ℝ)|))
  have hΘ : 1 ≤ Θ := by
    have h := (summable_exp hc).le_tsum 0 fun _ _ => (Real.exp_pos _).le
    simpa using h
  refine ⟨4*Θ,by linarith,fun l F p => ?_⟩
  have h₁ (u : ℤ) : ∑ x ∈ F, Real.exp (-(c*|((p-x-u:ℤ):ℝ)|)) ≤ Θ := by
    have hi : Function.Injective fun x : ℤ => p-x-u := fun a b h => by simpa using h
    rw [← sum_image (s:=F) (g:=fun x : ℤ => p-x-u) (f:=fun y : ℤ => Real.exp (-(c*|(y:ℝ)|))) (hi.injOn)]
    exact (summable_exp hc).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
  calc _ ≤ ∑ x ∈ F, ∑ u ∈ Icc (-(2*l:ℤ)) (2*l), Real.exp (-(c*|((p-x-u:ℤ):ℝ)|)) := sum_le_sum fun x _ => decay_le hc l _
    _ = ∑ u ∈ Icc (-(2*l:ℤ)) (2*l), ∑ x ∈ F, Real.exp (-(c*|((p-x-u:ℤ):ℝ)|)) := sum_comm
    _ ≤ ∑ u ∈ Icc (-(2*l:ℤ)) (2*l), Θ := sum_le_sum fun u _ => h₁ u
    _ = (4*l+1)*Θ := by
      rw [sum_const,Int.card_Icc,nsmul_eq_mul]
      congr 1
      have : (2*(l:ℤ)+1-(-(2*l))).toNat = 4*l+1 := by omega
      rw [this]
      push_cast
      ring
    _ ≤ _ := by nlinarith [show (0:ℝ) ≤ l from Nat.cast_nonneg l]

variable [NeZero d] {H : Obs d n} {β K κ : ℝ} {l : ℕ} {G : Fin m → ℤ → Obs d n}

theorem word_split (p : Fin m → ℤ) (i : Fin m) : ∃ U V : Obs d n, word G p = U*G i (p i)*V ∧
    ∀ a g : ℝ, 0 < g → (∀ j, j ≠ i → Apart a g (G j (p j))) → Apart a g U ∧ Apart a g V := by
  obtain ⟨s,t,h⟩ := List.append_of_mem (List.mem_finRange i)
  have hn := h ▸ List.nodup_finRange m
  refine ⟨(s.map fun i => G i (p i)).prod,(t.map fun i => G i (p i)).prod,?_,fun a g hg hj => ?_⟩
  · rw [word,h,List.map_append,List.prod_append,List.map_cons,List.prod_cons,Matrix.mul_assoc]
  have k (L : List (Fin m)) (hL : i ∉ L) : Apart a g (L.map fun i => G i (p i)).prod := by
    induction L with
    | nil => exact Apart.one a g
    | cons j L ih =>
      rw [List.map_cons,List.prod_cons]
      exact (hj j fun e => hL (e ▸ List.mem_cons_self)).mul hg (ih fun h' => hL (List.mem_cons_of_mem _ h'))
  have hn' := List.nodup_append.mp hn
  refine ⟨k s fun hs => hn'.2.2 i hs i List.mem_cons_self rfl,k t (List.nodup_cons.mp hn'.2.1).1⟩

theorem word_apart (p : Fin m → ℤ) {a g : ℝ} (hg : 0 < g) (h : ∀ j, Apart a g (G j (p j))) : Apart a g (word G p) := by
  have k (L : List (Fin m)) : Apart a g (L.map fun i => G i (p i)).prod := by
    induction L with
    | nil => exact Apart.one a g
    | cons j L ih =>
      rw [List.map_cons,List.prod_cons]
      exact (h j).mul hg ih
  exact k _

omit [NeZero d] in
theorem word_norm (hG : ∀ i, Letter H β l (G i)) (p : Fin m → ℤ) [Nonempty (Cfg d n)] : ‖word G p‖ ≤ 1 := by
  have k (L : List (Fin m)) : ‖(L.map fun i => G i (p i)).prod‖ ≤ 1 := by
    induction L with
    | nil => exact norm_one.le
    | cons j L ih =>
      rw [List.map_cons,List.prod_cons]
      exact short ((hG j).norm _) ih
  exact k _

/-- Exponential decorrelation of an open chain. -/
def Decorrelated (H : Obs d n) (β K κ : ℝ) : Prop := ∀ (X Y : Obs d n) (a b : ℝ), a < b → Avoid (fun i => a < (i.val:ℝ)) X → Avoid (fun i => (i.val:ℝ) < b) Y →
  ‖connected H β X Y‖ ≤ K*Real.exp (-(κ*(b-a)))*‖X‖*‖Y‖

/-- A letter that is far from all other letters of two words. -/
theorem word_isolated (hK : 0 ≤ K) (hH : Hᴴ = H) (hd : Decorrelated H β K κ) (hG : ∀ i, Letter H β l (G i)) (p q : Fin m → ℤ) (i : Fin m) {t : ℝ} (ht : 2*l < t)
    (hp : ∀ j, j ≠ i → t ≤ |((p j - p i : ℤ):ℝ)|) (hq : ∀ j, t ≤ |((q j - p i : ℤ):ℝ)|) : ‖gibbs H β ((word G p)ᴴ*word G q)‖ ≤ 2*K*Real.exp (-(κ*(t-2*l))) := by
  obtain ⟨U,V,h,hs⟩ := word_split (G:=G) p i
  let g := t-l
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hg : (l:ℝ) < g := by simp only [g]; linarith
  have h₁ (j : Fin m) (hj : j ≠ i) : Apart (p i:ℝ) g (G j (p j)) := ((hG j).near _).apart ((hG j).norm _) (by
    have := hp j hj
    push_cast at this
    simpa only [g,sub_add_cancel] using this)
  have h₂ (j : Fin m) : Apart (p i:ℝ) g (G j (q j)) := ((hG j).near _).apart ((hG j).norm _) (by
    have := hq j
    push_cast at this
    simpa only [g,sub_add_cancel] using this)
  obtain ⟨hU,hV⟩ := hs _ g (by linarith) h₁
  have hY : Apart (p i:ℝ) g (Vᴴ*(Uᴴ*word G q)) := (hV.adjoint (by linarith)).mul (by linarith) ((hU.adjoint (by linarith)).mul (by linarith) (word_apart q (by linarith) h₂))
  have hA : Near l (p i:ℝ) (G i (p i))ᴴ := ((hG i).near _).adjoint
  have hc := (hA.commute (hV.adjoint (by linarith)) hg).eq
  have he : (word G p)ᴴ*word G q = (G i (p i))ᴴ*(Vᴴ*(Uᴴ*word G q)) := by
    rw [h,conjTranspose_mul,conjTranspose_mul]
    calc _ = Vᴴ*(G i (p i))ᴴ*(Uᴴ*word G q) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hc]; simp only [Matrix.mul_assoc]
  have hz : gibbs H β (G i (p i))ᴴ = 0 := by
    rw [← Kpz.ThermalTransport.gibbs_star _ _ _ hH,(hG i).mean,map_zero]
  rw [he]
  refine (isolated β hK hH hd hl hg hA ((Matrix.l2_opNorm_conjTranspose _).trans_le ((hG i).norm _)) hz hY).trans (le_of_eq ?_)
  simp only [g]
  ring_nf

/-- The positions of a word have pairwise distance at least `S`. -/
def Spread (S : ℝ) (p : Fin m → ℤ) : Prop := ∀ i j, i ≠ j → S ≤ |((p i - p j : ℤ):ℝ)|

/-- Two words of separated letters are nearly orthogonal unless their positions match. -/
theorem word_gram (hK : 1 ≤ K) (hκ : 0 < κ) (hH : Hᴴ = H) (hd : Decorrelated H β K κ) (hG : ∀ i, Letter H β l (G i)) {S : ℝ} (hS : 8*l < S) (hm : 0 < m)
    {p q : Fin m → ℤ} (hp : Spread S p) (hq : Spread S q) :
    ‖gibbs H β ((word G p)ᴴ*word G q)‖ ≤ 2*K*(Real.exp (-(κ*(S/4-2*l)))+∑ σ : Equiv.Perm (Fin m), ∏ i, decay (κ/m) l (p i-q (σ i))) := by
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hsum : 0 ≤ ∑ σ : Equiv.Perm (Fin m), ∏ i, decay (κ/m) l (p i-q (σ i)) := sum_nonneg fun σ _ => prod_nonneg fun i _ => (decay_pos _ _ _).le
  by_cases h : ∃ i, ∀ j, S/4 ≤ |((q j-p i:ℤ):ℝ)|
  · obtain ⟨i,hi⟩ := h
    refine (word_isolated (by linarith) hH hd hG p q i (t:=S/4) (by linarith) (fun j hj => by have := hp j i hj; linarith) hi).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsum) (by linarith)
  push Not at h
  choose σ hσ using h
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h₁ := hσ i
    have h₂ := hσ j
    rw [← hij] at h₂
    have h₃ := hp i j hne
    have h₄ : ((p i-p j:ℤ):ℝ) = ((q (σ i)-p j:ℤ):ℝ)-((q (σ i)-p i:ℤ):ℝ) := by push_cast; ring
    rw [h₄] at h₃
    have := (h₃.trans (abs_sub _ _))
    linarith
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  have hb (i : Fin m) : ‖gibbs H β ((word G p)ᴴ*word G q)‖ ≤ 2*K*Real.exp (-(κ*max (|((p i-q (τ i):ℤ):ℝ)|-2*l) 0)) := by
    have hc : |((p i-q (τ i):ℤ):ℝ)| = |((q (σ i)-p i:ℤ):ℝ)| := by
      push_cast
      exact abs_sub_comm _ _
    rcases le_or_gt (|((q (σ i)-p i:ℤ):ℝ)|) (2*l) with ht | ht
    · have hn : ‖gibbs H β ((word G p)ᴴ*word G q)‖ ≤ 1 :=
        (norm_gibbs_le _ _ _ hH).trans (short ((Matrix.l2_opNorm_conjTranspose _).trans_le (word_norm hG p)) (word_norm hG q))
      rw [hc,max_eq_right (by linarith),mul_zero,neg_zero,Real.exp_zero]
      linarith
    · have hlt := hσ i
      refine (word_isolated (by linarith) hH hd hG p q i ht (fun j hj => by have := hp j i hj; linarith) fun j => ?_).trans ?_
      · by_cases hj : j = σ i
        · rw [hj]
        · have h₃ := hq j (σ i) hj
          have h₄ : ((q j-q (σ i):ℤ):ℝ) = ((q j-p i:ℤ):ℝ)-((q (σ i)-p i:ℤ):ℝ) := by push_cast; ring
          rw [h₄] at h₃
          have := h₃.trans (abs_sub _ _)
          linarith
      · rw [hc,max_eq_left (by linarith)]
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨i,-,hi⟩ := exists_max_image univ (fun i => max (|((p i-q (τ i):ℤ):ℝ)|-2*l) 0) hne
  have hprod : Real.exp (-(κ*max (|((p i-q (τ i):ℤ):ℝ)|-2*l) 0)) ≤ ∏ i, decay (κ/m) l (p i-q (τ i)) := by
    unfold decay
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    rw [sum_neg_distrib,← mul_sum]
    refine neg_le_neg ?_
    have hs := sum_le_card_nsmul univ _ _ hi
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    calc _ ≤ κ/m*(m*max (|((p i-q (τ i):ℤ):ℝ)|-2*l) 0) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp
  refine (hb i).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  refine le_add_of_nonneg_of_le (Real.exp_pos _).le (hprod.trans ?_)
  exact single_le_sum (f:=fun σ : Equiv.Perm (Fin m) => ∏ i, decay (κ/m) l (p i-q (σ i))) (fun σ _ => prod_nonneg fun i _ => (decay_pos _ _ _).le) (mem_univ τ)

omit [NeZero d] in
/-- A sum of operators is controlled by the row sums of their Gram matrix. -/
theorem gram_sum {J : Type*} (hH : Hᴴ = H) (s : Finset J) (a : J → ℂ) (O : J → Obs d n) {R : ℝ} (hR : ∀ i ∈ s, ∑ j ∈ s, ‖gibbs H β ((O i)ᴴ*O j)‖ ≤ R) :
    (gibbs H β ((∑ j ∈ s, a j•O j)ᴴ*∑ j ∈ s, a j•O j)).re ≤ R*∑ j ∈ s, ‖a j‖^2 := by
  have hsym (i j : J) : ‖gibbs H β ((O i)ᴴ*O j)‖ = ‖gibbs H β ((O j)ᴴ*O i)‖ := by
    rw [← Complex.norm_conj,Kpz.ThermalTransport.gibbs_star _ _ _ hH,conjTranspose_mul,conjTranspose_conjTranspose]
  have he : gibbs H β ((∑ j ∈ s, a j•O j)ᴴ*∑ j ∈ s, a j•O j) = ∑ i ∈ s, ∑ j ∈ s, star (a i)*a j*gibbs H β ((O i)ᴴ*O j) := by
    rw [conjTranspose_sum,sum_mul,gibbs_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,gibbs_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul,smul_mul_smul_comm,gibbs_smul]
  rw [he]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have h₁ (i : J) (hi : i ∈ s) : ‖∑ j ∈ s, star (a i)*a j*gibbs H β ((O i)ᴴ*O j)‖ ≤ ∑ j ∈ s, (‖a i‖^2/2+‖a j‖^2/2)*‖gibbs H β ((O i)ᴴ*O j)‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul,norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a i‖-‖a j‖)]) (norm_nonneg _)
  refine (sum_le_sum h₁).trans ?_
  simp only [add_mul,sum_add_distrib]
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, ‖a i‖^2/2*‖gibbs H β ((O i)ᴴ*O j)‖ ≤ ∑ i ∈ s, ‖a i‖^2/2*R := sum_le_sum fun i hi => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hR i hi) (by positivity)
  have h₃ : ∑ i ∈ s, ∑ j ∈ s, ‖a j‖^2/2*‖gibbs H β ((O i)ᴴ*O j)‖ ≤ ∑ j ∈ s, ‖a j‖^2/2*R := by
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [hsym] using hR j hj
  refine (add_le_add h₂ h₃).trans (le_of_eq ?_)
  rw [← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The sum of the matching weights over all positions of the second word. -/
theorem matching_sum {c Θ : ℝ} (hΘ : ∀ (l : ℕ) (F : Finset ℤ) (p : ℤ), ∑ x ∈ F, decay c l (p-x) ≤ Θ*(l+1)) {J : Type*} (s : Finset J) (P : J → Fin m → ℤ) (hP : Set.InjOn P s)
    (p : Fin m → ℤ) (l : ℕ) (σ : Equiv.Perm (Fin m)) : ∑ j ∈ s, ∏ i, decay c l (p i-P j (σ i)) ≤ (Θ*(l+1))^m := by
  classical
  let B : Finset ℤ := s.biUnion fun j => univ.image (P j)
  have hB (j : J) (hj : j ∈ s) (i : Fin m) : P j i ∈ B := mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ (mem_univ i)⟩
  have hinj : Set.InjOn (fun j => P j ∘ σ) s := fun a ha b hb h => hP ha hb (σ.surjective.injective_comp_right h)
  have h₁ : ∑ q ∈ s.image (fun j => P j ∘ σ), ∏ i, decay c l (p i-q i) = ∑ j ∈ s, ∏ i, decay c l (p i-P j (σ i)) :=
    sum_image (f:=fun q : Fin m → ℤ => ∏ i, decay c l (p i-q i)) hinj
  have h₂ : ∏ i, ∑ x ∈ B, decay c l (p i-x) = ∑ q ∈ Fintype.piFinset (fun _ : Fin m => B), ∏ i, decay c l (p i-q i) :=
    prod_univ_sum (fun _ : Fin m => B) fun i x => decay c l (p i-x)
  rw [← h₁]
  calc _ ≤ ∑ q ∈ Fintype.piFinset (fun _ : Fin m => B), ∏ i, decay c l (p i-q i) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => prod_nonneg fun i _ => (decay_pos _ _ _).le
        intro q hq
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
        exact Fintype.mem_piFinset.mpr fun i => hB j hj (σ i)
    _ = ∏ i, ∑ x ∈ B, decay c l (p i-x) := h₂.symm
    _ ≤ ∏ _i : Fin m, Θ*(l+1) := prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => (decay_pos _ _ _).le) fun i _ => hΘ l B (p i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

/-- The norm of a sum of words of separated letters. -/
theorem word_sum (hK : 1 ≤ K) (hκ : 0 < κ) (hH : Hᴴ = H) (hd : Decorrelated H β K κ) (hG : ∀ i, Letter H β l (G i)) {S Θ : ℝ} (hS : 8*l < S) (hm : 0 < m)
    (hΘ : ∀ (l : ℕ) (F : Finset ℤ) (p : ℤ), ∑ x ∈ F, decay (κ/m) l (p-x) ≤ Θ*(l+1)) {J : Type*} (s : Finset J) (P : J → Fin m → ℤ) (hP : Set.InjOn P s)
    (hs : ∀ j ∈ s, Spread S (P j)) (a : J → ℂ) :
    (gibbs H β ((∑ j ∈ s, a j•word G (P j))ᴴ*∑ j ∈ s, a j•word G (P j))).re ≤
      2*K*(s.card*Real.exp (-(κ*(S/4-2*l)))+m.factorial*(Θ*(l+1))^m)*∑ j ∈ s, ‖a j‖^2 := by
  refine gram_sum hH s a _ fun i hi => ?_
  refine (sum_le_sum fun j hj => word_gram hK hκ hH hd hG hS hm (hs i hi) (hs j hj)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith)
  refine (sum_le_sum fun σ _ => matching_sum hΘ s P hP (P i) l σ).trans (le_of_eq ?_)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

end Kpz.ThermalOrder
