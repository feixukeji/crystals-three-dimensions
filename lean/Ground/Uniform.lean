import Ground.Limit
import Ground.Count
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

variable {a : Params}
open Finset
lemma Trial.twelve (T : Trial a) (H : L12) (h : Slack a) : Twelve T.limit := by
  intro x hx
  obtain ⟨f,hf⟩ := hx
  let R := (1+rad a)/2
  have lo : 1 < R := by unfold R; linarith [h.hr.1]
  have hi : R < rad a := by unfold R; linarith [h.hr.1]
  let F := near T.limit x R
  have hs := (T.pack H h).sep
  have eq : (F : Set E) = {y ∈ T.limit | dist x y = 1} := by
    ext y
    simp only [F,mem_coe,mem_near hs,Set.mem_setOf_eq]
    exact ⟨fun ⟨hy,hn,hd⟩ => ⟨hy,Trial.gap_limit H h ⟨_,hf⟩ hy hn.symm (hd.trans_lt hi)⟩,
      fun ⟨hy,d⟩ => ⟨hy,fun e => by simp [e] at d,d.le.trans lo.le⟩⟩
  refine ⟨F,le_antisymm ?_ ?_,eq⟩
  · have m (y) (hy : y ∈ F) : y ∈ T.limit ∧ dist x y = 1 := by
      rw [← mem_coe,eq] at hy; exact hy
    have w := weighted H x zero_lt_one F ((T.pack H h).mono fun y hy => (m y hy).1)
      (fun y hy => by rw [(m y hy).2]; norm_num)
    rw [sum_congr (g := fun _ => (1.26:ℝ)*1-1) rfl (fun y hy => by rw [(m y hy).2]),
        sum_const,nsmul_eq_mul] at w
    exact_mod_cast (show (F.card:ℝ) ≤ 12 by linarith)
  · apply T.many H h hf
    have b := mul_pos h.co (sq_pos_of_pos (sub_pos.mpr lo))
    filter_upwards [hf.good H h,err_tends.eventually_lt_const b] with n good hn
    refine good.1.ge.trans (card_le_card ?_)
    intro y hy
    obtain ⟨hm,ne,_⟩ := (mem_bonds h (T.ok n)).mp hy
    refine (mem_near (h.sep (T.ok n))).mpr ⟨hm,ne,?_⟩
    have v := lt_of_mul_lt_mul_left ((good.2 y hy).trans hn) h.co.le
    nlinarith

/-- A negative tail deficit forces a uniformly positive well loss nearby.
Only the upper bound on the closed support is needed at the limit. -/
lemma uniform (H : L12) (A : Layers) (h : Slack a) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ X, Allowed (1-a.d) X → ∀ x ∈ X,
      42 < (near X x 1.86).card → ∃ y ∈ X, dist x y ≤ R ∧ δ ≤ loss a X y := by
  by_contra! bad
  have cnt (n : ℕ) := bad n (err n) (by unfold err; positivity)
  choose X ok o mem fail small using cnt
  let T : Trial a := ⟨X,o,mem,ok,small⟩
  have p := T.pack H h
  have t := T.twelve H h
  obtain ⟨Q,s⟩ := plane_exists A p t (show (0:E) ∈ T.limit from ⟨_,T.origin⟩)
  have l := T.many H h T.origin 1.86 43 (Eventually.of_forall fail)
  exact (Nat.not_succ_le_self 42) (l.trans (local_count s p t).1)

end Ground
