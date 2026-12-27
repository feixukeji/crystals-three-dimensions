from pathlib import Path

ids = range(25)
text = (
    "\n".join(f"import Ground.Check{i:02}" for i in ids)
    + """
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 2000000

theorem grid : Grid := by
  intro w hw
  rcases window_cases w hw with
    """
    + " | ".join(["rfl"] * 25)
    + "\n"
    + "\n".join(f"  · exact W{i:02}.checked" for i in ids)
    + """

end Ground.Star

/-- Every gapped twelve-point star is an orthogonal image of FCC or HCP. -/
theorem Ground.stars : Ground.Stars :=
  Ground.Star.stars_of_grid Ground.Star.grid
"""
)
Path("Ground/Complete.lean").write_text(text)
