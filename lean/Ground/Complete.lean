import Ground.Check00
import Ground.Check01
import Ground.Check02
import Ground.Check03
import Ground.Check04
import Ground.Check05
import Ground.Check06
import Ground.Check07
import Ground.Check08
import Ground.Check09
import Ground.Check10
import Ground.Check11
import Ground.Check12
import Ground.Check13
import Ground.Check14
import Ground.Check15
import Ground.Check16
import Ground.Check17
import Ground.Check18
import Ground.Check19
import Ground.Check20
import Ground.Check21
import Ground.Check22
import Ground.Check23
import Ground.Check24
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 2000000

theorem grid : Grid := by
  intro w hw
  rcases window_cases w hw with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W00.checked
  · exact W01.checked
  · exact W02.checked
  · exact W03.checked
  · exact W04.checked
  · exact W05.checked
  · exact W06.checked
  · exact W07.checked
  · exact W08.checked
  · exact W09.checked
  · exact W10.checked
  · exact W11.checked
  · exact W12.checked
  · exact W13.checked
  · exact W14.checked
  · exact W15.checked
  · exact W16.checked
  · exact W17.checked
  · exact W18.checked
  · exact W19.checked
  · exact W20.checked
  · exact W21.checked
  · exact W22.checked
  · exact W23.checked
  · exact W24.checked

end Ground.Star

/-- Every gapped twelve-point star is an orthogonal image of FCC or HCP. -/
theorem Ground.stars : Ground.Stars :=
  Ground.Star.stars_of_grid Ground.Star.grid
