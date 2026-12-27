import Ground.Loss
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

/-! Pointed limits along one free ultrafilter. Each bounded choice of points
has a limit along this same filter, regardless of how the choices are indexed. -/
abbrev uf : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
def err (n : ℕ) : ℝ := 1/((n:ℝ)+1)
lemma err_tends : Tendsto err uf (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)

structure Trial (a : Params) where
  X : ℕ → Set E
  o : ℕ → E
  mem : ∀ n, o n ∈ X n
  ok : ∀ n, Allowed (1-a.d) (X n)
  small : ∀ n, ∀ x ∈ X n, dist (o n) x ≤ n → loss a (X n) x < err n

namespace Trial
variable {a : Params} (T : Trial a) {x y : E} {f g : ℕ → E}

def Along (f : ℕ → E) (x : E) :=
  (∀ᶠ n in uf, f n ∈ T.X n) ∧ Tendsto (fun n => f n - T.o n) uf (𝓝 x)

def limit : Set E := {x | ∃ f, T.Along f x}
lemma origin : T.Along T.o 0 := ⟨Eventually.of_forall T.mem,by simp [tendsto_const_nhds]⟩

variable {T}
lemma Along.metric (hf : T.Along f x) (hg : T.Along g y) :
    Tendsto (fun n => dist (f n) (g n)) uf (𝓝 (dist x y)) := by
  simpa only [dist_sub_right] using hf.2.dist hg.2

lemma Along.bound (hf : T.Along f x) :
    ∀ᶠ n in uf, loss a (T.X n) (f n) < err n := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) uf atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  filter_upwards [hf.1, (T.origin.metric hf).eventually_lt_const (lt_add_one (dist 0 x)),
    top.eventually (eventually_ge_atTop (dist 0 x+1))] with n hm h1 h2
  exact T.small n _ hm (h1.le.trans h2)

lemma Along.good (hf : T.Along f x) (H : L12) (h : Slack a) :
    ∀ᶠ n in uf, (bonds a (T.X n) (f n)).card = 12 ∧
      ∀ y ∈ bonds a (T.X n) (f n), coeff a * (dist (f n) y - 1)^2 < err n := by
  filter_upwards [hf.1,hf.bound,err_tends.eventually_lt_const (lt_min one_pos h.sig)]
    with n hm hb he
  obtain ⟨k,u⟩ := tight H h (T.ok n) hm (hb.trans he)
  exact ⟨k,fun y hy => (u y hy).trans_lt hb⟩

lemma gap_limit (H : L12) (h : Slack a) (hx : x ∈ T.limit) (hy : y ∈ T.limit)
    (hn : x ≠ y) (hd : dist x y < rad a) : dist x y = 1 := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  have t := hf.metric hg
  have b : coeff a * (dist x y - 1)^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul ((t.sub tendsto_const_nhds).pow 2)) err_tends
    filter_upwards [hf.good H h, hg.1, t.eventually_lt_const hd,
      t.eventually_const_lt (dist_pos.mpr hn)] with n u m l p
    exact (u.2 _ ((mem_bonds h (T.ok n)).mpr ⟨m,(dist_pos.mp p).symm,l⟩)).le
  by_contra he
  exact (mul_pos h.co (sq_pos_of_ne_zero (sub_ne_zero.mpr he))).not_ge b

variable (T)
lemma pack (H : L12) (h : Slack a) : Packing T.limit := by
  intro x hx y hy hn
  by_contra! hd
  exact hd.ne (gap_limit H h hx hy hn (hd.trans h.hr.1))

private lemma select_pts {k : ℕ} (F : Finset E) (h : k ≤ F.card) :
    ∃ e : Fin k → E, Function.Injective e ∧ ∀ i, e i ∈ F := by
  obtain ⟨A,ha,he⟩ := Finset.le_card_iff_exists_subset_card.mp h
  let e := (Finset.equivFinOfCardEq he).symm
  exact ⟨fun i => e i, fun i j eq => e.injective (Subtype.ext eq),
    fun i => ha (e i).property⟩

lemma many (H : L12) (h : Slack a) (hf : T.Along f x) (R : ℝ) (k : ℕ)
    (b : ∀ᶠ n in uf, k ≤ (near (T.X n) (f n) R).card) :
    k ≤ (near T.limit x R).card := by
  let F (n : ℕ) := near (T.X n) (f n) R
  have get (n : ℕ) : ∃ e : Fin k → E, k ≤ (F n).card →
      Function.Injective e ∧ ∀ i, e i ∈ F n := by
    by_cases hk : k ≤ (F n).card
    · obtain ⟨e,u⟩ := select_pts _ hk
      exact ⟨e,fun _ => u⟩
    · exact ⟨fun _ => 0,fun z => (hk z).elim⟩
  choose e he using get
  have m (i : Fin k) : ∀ᶠ n in uf,
      e n i ∈ T.X n ∧ e n i ≠ f n ∧ dist (f n) (e n i) ≤ R := by
    filter_upwards [b] with n hn
    exact (mem_near (h.sep (T.ok n))).mp ((he n hn).2 i)
  have lim (i : Fin k) : ∃ y, T.Along (fun n => e n i) y := by
    let w := fun n => e n i - T.o n
    have mw : ∀ᶠ n in uf, w n ∈ Metric.closedBall x (R+1) := by
      filter_upwards [m i,hf.2.eventually (Metric.ball_mem_nhds x one_pos)] with n mn h1
      rw [Metric.mem_closedBall]
      apply (dist_triangle _ (f n - T.o n) _).trans
      exact add_le_add (by simpa [w,dist_comm (e n i)] using mn.2.2) (Metric.mem_ball.mp h1).le
    obtain ⟨y,_,u⟩ := (isCompact_closedBall x (R+1)).ultrafilter_le_nhds'
      (Ultrafilter.map w (Ultrafilter.of atTop)) (Ultrafilter.mem_map.mpr mw)
    rw [Ultrafilter.coe_map] at u
    exact ⟨y,(m i).mono (fun n hn => hn.1),u⟩
  choose v hv using lim
  have far (i j : Fin k) (hn : i ≠ j) : 0.98 ≤ dist (v i) (v j) := by
    apply ge_of_tendsto ((hv i).metric (hv j))
    filter_upwards [b,m i,m j] with n hh hi hj
    exact (h.sep (T.ok n) hi.1 hj.1 ((he n hh).1.ne hn)).le
  have inj : Function.Injective v := by
    intro i j eq
    by_contra hn
    have d := far i j hn
    rw [eq,dist_self] at d; norm_num at d
  rw [← Fintype.card_fin k,← Finset.card_univ,← Finset.card_image_of_injective _ inj]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  rw [mem_near (T.pack H h).sep]
  have dt := hf.metric (hv i)
  have l : 0.98 ≤ dist x (v i) := by
    apply ge_of_tendsto dt
    filter_upwards [hf.1,m i] with n hm hn
    exact (h.sep (T.ok n) hm hn.1 hn.2.1.symm).le
  exact ⟨⟨_,hv i⟩,fun he => by rw [he,dist_self] at l; norm_num at l,
    le_of_tendsto dt ((m i).mono (fun n hn => hn.2.2))⟩
end Trial

end Ground
