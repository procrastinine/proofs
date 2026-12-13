module

public import Kpz.Profile.WaveSchurDifference

/-!
# Sums, products and shifts of locally bounded grid functions
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Zoom

variable {ι : Type*} {A : Zoom ι} {x y : ℝ}
  {n m : ι → ℕ} {f g : ι → ℕ → ℝ} {F G : ℝ → ℝ}


lemma Bounded.add (h : A.Bounded f) (k : A.Bounded g) :
    A.Bounded (fun i j => f i j + g i j) := by
  intro x
  obtain ⟨b,hb⟩ := h x
  obtain ⟨c,hc⟩ := k x
  refine ⟨b+c,fun n hn => ?_⟩
  filter_upwards [hb n hn,hc n hn] with i hi hj
  exact (abs_add_le _ _).trans (add_le_add hi hj)

lemma Bounded.mul (h : A.Bounded f) (k : A.Bounded g) :
    A.Bounded (fun i j => f i j * g i j) := by
  intro x
  obtain ⟨b,hb⟩ := h x
  obtain ⟨c,hc⟩ := k x
  refine ⟨b*c,fun n hn => ?_⟩
  filter_upwards [hb n hn,hc n hn] with i hi hj
  rw [abs_mul]
  exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)

lemma Bounded.next (h : A.Bounded f) : A.Bounded (fun i j => f i (j+1)) := by
  intro x
  obtain ⟨b,hb⟩ := h x
  exact ⟨b,fun _ hn => hb _ hn.next⟩

lemma Bounded.congr (h : A.Bounded f) (e : ∀ i k, f i k = g i k) : A.Bounded g :=
  (funext fun i => funext (e i) : f = g) ▸ h

lemma Shows.add (h : A.Shows f F) (k : A.Shows g G) :
    A.Shows (fun i j => f i j + g i j) (fun x => F x + G x) :=
  fun x n hn => (h x n hn).add (k x n hn)

lemma Shows.mul (h : A.Shows f F) (k : A.Shows g G) :
    A.Shows (fun i j => f i j * g i j) (fun x => F x * G x) :=
  fun x n hn => (h x n hn).mul (k x n hn)

lemma Shows.next (h : A.Shows f F) : A.Shows (fun i j => f i (j+1)) F :=
  fun _ _ hn => h _ _ hn.next

lemma Shows.congr (h : A.Shows f F) (e : ∀ i k, f i k = g i k) (eq : ∀ x, F x = G x) :
    A.Shows g G := by
  rw [← funext (fun i => funext (e i)),← funext eq]
  exact h

lemma Shows.constant {f : ι → ℝ} {c : ℝ} (h : Tendsto f A.U (𝓝 c)) :
    A.Shows (fun i _ => f i) (fun _ => c) :=
  fun _ _ _ => h

end Zoom

end Kpz.Profile.Schur

