-- trureturing-ref: b89bb4cfce96ac716857dc8d6ff588befbf65ffd
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal

open D5.S3.Combinatorics.EdgeLabeling

theorem wishpool_solution : wishpool_target_prop := by
  intro s hs V _ G g hG hg hn
  have fixedBase := (DDMOGSquareDiagonal.square_ornaments_and_diagonal s hs).2 G g hG hg
  refine ⟨?_, ?_⟩
  · exact ⟨by decide, (fixedBase.1 s).mpr ⟨le_rfl, hn⟩⟩
  · intro L hL
    exact fixedBase.2 L hL
