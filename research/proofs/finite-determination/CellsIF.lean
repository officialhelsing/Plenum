import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node8_140 : children 8 ([I,J,I,J,I,J,D,J],[I,O,O,J,O,O,D,O]) = [] := by decide +kernel
theorem node8_141 : children 8 ([I,J,I,J,I,J,I,O],[I,O,O,J,O,O,I,O]) = [] := by decide +kernel
#print axioms node8_140
end Atlas
