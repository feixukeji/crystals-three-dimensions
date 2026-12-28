import Mie.Cuts
import Mie.Crystal

noncomputable section
open scoped Classical
open Ground Finset Filter Topology
namespace Mie
variable {m n : ℝ} {X Y : Set E} {F : Finset E} {x : Shape} {p : E}

lemma P_zero (x : Shape) : 0 ∈ P x := P_mem.mpr (.inl (lat x).zero_mem)
lemma P_offset (x : Shape) : d x ∈ P x := P_mem.mpr (.inr (by simp))

lemma P_shift (x : Shape) (t) (ht : t ∈ lat x) (p : E) : p+t ∈ P x ↔ p ∈ P x := by
  have f (q) : q+t ∈ lat x ↔ q ∈ lat x :=
    ⟨fun h => by simpa using (lat x).sub_mem h ht, fun h => (lat x).add_mem h ht⟩
  rw [P_mem,P_mem,add_sub_right_comm,f,f]

theorem P_periodic (x : Shape) : Periodic (P x) {0,d x} := by
  refine ⟨⟨insert_nonempty _ _,?_,lat x,span_lat x,P_shift x,?_⟩,min (a x) (b x)/2,
    half_pos (lt_min (a_pos x) (b_pos x)),?_⟩
  · intro p hp
    rcases (show p = 0 ∨ p = d x by simpa using hp) with rfl|rfl
    · exact P_zero x
    · exact P_offset x
  · intro p hp
    rcases P_mem.mp hp with hp|hp
    · refine ⟨0,⟨by simp,by simpa⟩,?_⟩
      rintro y ⟨hy,ht⟩
      rcases (show y = 0 ∨ y = d x by simpa using hy) with rfl|rfl
      · rfl
      · exact (offset_out x (by simpa using (lat x).sub_mem hp ht)).elim
    · refine ⟨d x,⟨by simp,hp⟩,?_⟩
      rintro y ⟨hy,ht⟩
      rcases (show y = 0 ∨ y = d x by simpa using hy) with rfl|rfl
      · exact (offset_out x (by simpa using (lat x).sub_mem ht hp)).elim
      · rfl
  · intro p hp q hq hn
    exact (half_lt_self (lt_min (a_pos x) (b_pos x))).trans_le (P_dist hp hq hn)

lemma row_move (m n : ℝ) (f : E → E) (hf : Isometry f) (eq : f '' X = Y) (p : E) :
    row m n Y (f p) = row m n X p := by
  subst Y
  let g : X → (f '' X) := fun y => ⟨f y,⟨y,y.property,rfl⟩⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ h => Subtype.ext (hf.injective (congrArg Subtype.val h)),?_⟩
    rintro ⟨_,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  rw [row,← (Equiv.ofBijective g bij).tsum_eq,row]
  apply tsum_congr
  intro q
  change pair m n (f p) (f q) = _
  simp only [pair,hf.injective.eq_iff,hf.dist_eq]

lemma shift_row (m n : ℝ) (t) (ht : t ∈ lat x) (p : E) :
    row m n (P x) (p+t) = row m n (P x) p := by
  apply row_move m n (fun z => z+t) (isometry_add_right t)
  ext z
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact (P_shift _ _ ht _).mpr hy,
    fun h => ⟨z-t,(P_shift _ _ ht _).mp (by simpa),sub_add_cancel _ _⟩⟩

lemma offset_row (m n : ℝ) (x : Shape) :
    row m n (P x) (d x) = row m n (P x) 0 := by
  let f := fun y => d x - y
  have hf : Isometry f := Isometry.of_dist_eq fun p q => dist_sub_left _ _ _
  have h (p : E) (hp : p ∈ P x) : f p ∈ P x := by
    rcases P_mem.mp hp with u|u
    · exact P_mem.mpr (.inr (by simpa [f] using (lat x).neg_mem u))
    · exact P_mem.mpr (.inl (by simpa [f] using (lat x).neg_mem u))
  have eq : f '' P x = P x := by
    ext y
    exact ⟨by rintro ⟨z,hz,rfl⟩; exact h z hz,fun hy => ⟨f y,h y hy,by simp [f]⟩⟩
  simpa [f] using row_move m n _ hf eq 0

lemma P_row (m n : ℝ) (hp : p ∈ P x) : row m n (P x) p = row m n (P x) 0 := by
  rcases hp with h|⟨y,hy,rfl⟩
  · simpa using shift_row (x := x) m n p h 0
  · exact (shift_row (x := x) m n y hy (d x)).trans (offset_row _ _ _)

lemma self_congruent (x : Shape) : Congruent (P x) x := by
  exact ⟨0,LinearIsometryEquiv.refl ℝ E,by simp⟩

theorem Congruent.energy_eq (h : Congruent X x) (c : Periodic X F) (m n : ℝ) :
    perParticle m n X F = e m n x := by
  obtain ⟨t,Q,eq⟩ := h
  have hr (p) (hp : p ∈ F) : row m n X p = row m n (P x) 0 := by
    obtain ⟨y,hy,rfl⟩ := (show p ∈ (fun y => t + Q y) '' P x by rw [← eq]; exact c.1.2.1 hp)
    exact (row_move m n _ ((isometry_add_left t).comp Q.isometry) eq.symm y).trans
      (P_row m n hy)
  have hf : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr c.1.1
  rw [perParticle,sum_congr rfl hr,sum_const,nsmul_eq_mul,e,div_eq_iff hf.ne']
  ring

theorem attained (s : Steep m n) (x : Shape) : Attained m n x := by
  have h := (P_periodic x).exhaustion s
  rw [(self_congruent x).energy_eq (P_periodic x) m n] at h
  exact h

theorem FiniteBound.le_crystal {c : ℝ} (hf : FiniteBound m n c) (s : Steep m n)
    (x : Shape) : c ≤ e m n x :=
  (hf.periodic s (P_periodic x)).trans_eq ((self_congruent x).energy_eq (P_periodic x) m n)

end Mie
