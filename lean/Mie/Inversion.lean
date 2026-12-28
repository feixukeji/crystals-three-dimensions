import Mie.Selection
import Mie.Reduction

/-! A local obstruction to equality. An inversion centre at a particle
forces either a cubic star or a nearby bad site. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
set_option maxHeartbeats 850000
variable {F : Finset E} {X : Set E} {p : E} {m n : ℝ}

def Inversion (X : Set E) (p : E) := ∀ y ∈ X, p+(p-y) ∈ X

lemma gain_tiny (s : Steep m n) : gain n ≤ 1e-40 := by
  apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8/3)
    (show -(n/2) ≤ -((100:ℕ):ℝ) by push_cast; linarith [s.2.1]))
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8/3),Real.rpow_natCast]; norm_num

private lemma opposite (p y : E) :
    dist p (p+(p-y)) = dist p y ∧ dist y (p+(p-y)) = 2 * dist p y := by
  constructor
  · simp [dist_eq_norm_sub,norm_sub_rev y p]
  · rw [dist_eq_norm_sub,dist_eq_norm_sub,
      show y-(p+(p-y)) = (-2:ℝ) • (p-y) by module,norm_smul,Real.norm_eq_abs]
    norm_num

lemma inversion_cost (H : Ground.L12) (s : Steep m n) (hp : p ∈ F)
    (h : ∀ y ∈ first F p, p+(p-y) ∈ F) :
    1 ≤ nearbyBad n F p 15 + cubic n F p := by
  by_cases hd : Deep n F p 15
  · obtain ⟨f⟩ := (hd.restrict p (r := 3) (by norm_num)).fan H s hp
    have hf : f.h = false := by
      by_contra! he
      have ht : f.h = true := Bool.eq_true_of_not_eq_false he
      have hi := (f.radial 6).2
      obtain ⟨u,v⟩ := opposite p (f.v 6)
      have e : Edge p (p+(p-f.v 6)) :=
        ⟨dist_pos.mp (u.symm ▸ (dist_pos.mpr hi.1) : 0 < dist p (p+(p-f.v 6))),u.le.trans hi.2⟩
      obtain ⟨j,hj⟩ := f.index (h _ (f.member 6)) e
      have t := delta_bounds s
      have d := hd.restrict p (r := 5) (by norm_num)
      have b := f.compare d H s hp ⟨t.1.le,t.2⟩ d.local_error 6 j
      rw [hj,v,ht] at b
      have hh : ∀ j, D true 6 j ≤ 33 := by decide +kernel
      have hu : (D true 6 j:ℝ) ≤ 33 := by exact_mod_cast hh j
      have hm : dist (std true 6) (std true j) ≤ 1.92 := by nlinarith [Star.std_sq true 6 j]
      linarith [abs_le.mp b,abs_le.mp (f.radius 6)]
    rw [cubic,ite_eq_left (And.intro hd (show ∃ g : Star.Fan F p, g.h = false from ⟨f,hf⟩))]
    linarith [nearby_nn n F p 15]
  · linarith [shallow hd,cubic_nn n F p]

lemma inversion_budget (H : Ground.L12) (s : Steep m n) (ha : Apart 0.99 F) :
    floorValue m n * F.card + 0.99 * gain n *
      (∑ p ∈ F, (nearbyBad n F p 15 + cubic n F p)) ≤ energy m n F := by
  have hb : (∑ p ∈ F, nearbyBad n F p 15) ≤ 31000 * ∑ p ∈ F, bad n F p :=
    reorder (bad_nn n F) (fun p => by linarith only [around_bound ha p (by norm_num : (0:ℝ) ≤ 15)])
  have u := sum_nonneg (s := F) (fun p _ => bad_nn n F p)
  have v := sum_nonneg (s := F) (fun p _ => loss_nn s F p)
  rw [sum_add_distrib]
  linarith only [selection H s ha,v,u,mul_le_mul_of_nonneg_left hb (gain_pos n).le,
    mul_le_mul_of_nonneg_right (gain_tiny s) u]

lemma inversion_bound (H : Ground.L12) (s : Steep m n) (hc : Periodic X F)
    (hp : p ∈ X) (inv : Inversion X p) :
    floorValue m n + 0.99*gain n/F.card ≤ perParticle m n X F := by
  by_cases ha : Apart 0.99 X
  · have ha' : Apart 0.98 X := fun _ hu _ hv hn =>
      le_trans (by norm_num : (0.98:ℝ) ≤ 0.99) (ha hu hv hn)
    obtain ⟨t⟩ := hc.tiling
    obtain ⟨r,hr⟩ := t.contains (finite_ball ha' p (by norm_num : (0:ℝ) ≤ 1.03)) (fun _ h => h.1)
    apply t.bulk_penalty s r
    intro k hk
    apply le_trans _ (inversion_budget H s (ha.mono (t.sub k)))
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (gain_pos _).le)
    let T := (innerBox k r).image (fun i => p+t.shift i)
    have sub : T ⊆ t.cut k := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact t.translate hk hi (hr ⟨hp,by norm_num⟩)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
      add_nonneg (nearby_nn _ _ _ _) (cubic_nn _ _ _)))
    unfold T
    rw [sum_image (t.inject p).injOn,← mul_one ((innerBox k r).card : ℝ),← nsmul_eq_mul,
      ← sum_const]
    apply sum_le_sum
    intro i hi
    apply inversion_cost H s (t.translate hk hi (hr ⟨hp,by norm_num⟩))
    intro y hy
    obtain ⟨⟨_,hm⟩,hd⟩ := first_mem.mp hy
    have hv : y-t.shift i ∈ X := (t.invariant i _).mp (by simpa using t.sub k hm)
    have hb : dist p (y-t.shift i) ≤ 1.03 := by
      rw [← dist_add_right p _ (t.shift i),sub_add_cancel]; exact hd
    have ht := t.translate hk hi (hr ⟨inv _ hv,(opposite _ _).1.le.trans hb⟩)
    rw [show p+t.shift i+(p+t.shift i-y) = p+(p-(y-t.shift i))+t.shift i by abel]
    exact ht
  · have h : SeparatedBound m n (floorValue m n) := fun T ht _ => lower H s T ht
    have hf : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hc.1.1
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (by linarith [gain_tiny s]) hf.le)) (h.strict s hc ha)

theorem one_site (H : Ground.L12) (s : Steep m n) (hc : Periodic X F) (h : F.card = 1) :
    e m n 0 + 0.989*gain n ≤ perParticle m n X F := by
  obtain ⟨p,hF⟩ := card_eq_one.mp h
  have mem : p ∈ F := by simp [hF]
  have inv : Inversion X p := by
    intro y hy
    obtain ⟨t⟩ := hc.tiling
    obtain ⟨⟨z,i⟩,e⟩ := t.label.surjective ⟨y,hy⟩
    have u := t.point z i
    rw [e,show z.val = p by simpa [hF] using z.property] at u
    have eq : y = p+t.shift i := u
    simpa [eq] using (t.invariant (-i) p).mpr (hc.1.2.1 mem)
  have hh := inversion_bound H s hc (hc.1.2.1 mem) inv
  rw [floorValue,h,Nat.cast_one,div_one] at hh
  linarith [gain_pos n]
end Mie
