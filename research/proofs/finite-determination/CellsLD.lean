import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node11_54 : children 11 ([I,J,I,C,D,C,D,O,D,O,D],[I,O,O,C,B,O,O,C,O,O,B]) = [([I,J,I,C,D,C,D,O,D,O,D,O],[I,O,O,C,B,O,O,C,O,O,B,O]),([I,J,I,C,D,C,D,O,D,O,D,A],[I,O,O,C,B,O,O,C,O,O,B,C]),([I,J,I,C,D,C,D,O,D,O,D,B],[I,O,O,C,B,O,O,C,O,O,B,C]),([I,J,I,C,D,C,D,O,D,O,D,C],[I,O,O,C,B,O,O,C,O,O,B,C])] := by decide +kernel
theorem node11_55 : children 11 ([I,J,I,C,D,C,D,O,D,A,O],[I,O,O,C,B,O,O,C,O,B,O]) = [([I,J,I,C,D,C,D,O,D,A,O,O],[I,O,O,C,B,O,O,C,O,B,O,C])] := by decide +kernel
#print axioms node11_54
end Atlas
