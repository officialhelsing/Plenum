import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node3_0 : children 3 ([I,J,I],[I,O,O]) = [([I,J,I,O],[I,O,O,O]),([I,J,I,B],[I,O,O,A]),([I,J,I,B],[I,O,O,B]),([I,J,I,B],[I,O,O,C]),([I,J,I,B],[I,O,O,D]),([I,J,I,C],[I,O,O,A]),([I,J,I,C],[I,O,O,B]),([I,J,I,C],[I,O,O,C]),([I,J,I,C],[I,O,O,D]),([I,J,I,J],[I,O,O,I]),([I,J,I,J],[I,O,O,J])] := by decide +kernel
#print axioms node3_0
end Atlas
