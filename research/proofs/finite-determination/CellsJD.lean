import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node9_84 : children 9 ([I,J,I,C,D,B,A,O,D],[I,O,O,C,B,O,O,D,O]) = [([I,J,I,C,D,B,A,O,D,O],[I,O,O,C,B,O,O,D,O,O]),([I,J,I,C,D,B,A,O,D,C],[I,O,O,C,B,O,O,D,O,A])] := by decide +kernel
theorem node9_85 : children 9 ([I,J,I,C,D,C,A,O,O],[I,O,O,C,B,O,O,A,D]) = [] := by decide +kernel
theorem node9_86 : children 9 ([I,J,I,C,D,C,A,O,D],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,C,D,C,A,O,D,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,C,D,C,A,O,D,B],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_87 : children 9 ([I,J,I,C,D,C,A,O,O],[I,O,O,C,B,O,O,D,A]) = [] := by decide +kernel
theorem node9_88 : children 9 ([I,J,I,C,D,C,D,O,O],[I,O,O,C,B,O,O,A,D]) = [] := by decide +kernel
theorem node9_89 : children 9 ([I,J,I,C,D,C,D,O,A],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,C,D,C,D,O,A,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,C,D,C,D,O,A,B],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_90 : children 9 ([I,J,I,C,D,C,D,O,D],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,C,D,C,D,O,D,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,C,D,C,D,O,D,A],[I,O,O,C,B,O,O,C,O,B]),([I,J,I,C,D,C,D,O,D,B],[I,O,O,C,B,O,O,C,O,B]),([I,J,I,C,D,C,D,O,D,C],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_91 : children 9 ([I,J,I,C,D,C,D,O,O],[I,O,O,C,B,O,O,D,A]) = [] := by decide +kernel
#print axioms node9_84
end Atlas
