import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node10_90 : children 10 ([I,J,I,C,D,B,A,O,D,O],[I,O,O,C,B,O,O,D,O,O]) = [] := by decide +kernel
theorem node10_91 : children 10 ([I,J,I,C,D,B,A,O,D,C],[I,O,O,C,B,O,O,D,O,A]) = [] := by decide +kernel
theorem node10_92 : children 10 ([I,J,I,C,D,C,A,O,D,O],[I,O,O,C,B,O,O,C,O,O]) = [] := by decide +kernel
theorem node10_93 : children 10 ([I,J,I,C,D,C,A,O,D,B],[I,O,O,C,B,O,O,C,O,B]) = [([I,J,I,C,D,C,A,O,D,B,O],[I,O,O,C,B,O,O,C,O,B,O])] := by decide +kernel
theorem node10_94 : children 10 ([I,J,I,C,D,C,D,O,A,O],[I,O,O,C,B,O,O,C,O,O]) = [([I,J,I,C,D,C,D,O,A,O,O],[I,O,O,C,B,O,O,C,O,O,O]),([I,J,I,C,D,C,D,O,A,O,D],[I,O,O,C,B,O,O,C,O,O,B])] := by decide +kernel
theorem node10_95 : children 10 ([I,J,I,C,D,C,D,O,A,B],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_96 : children 10 ([I,J,I,C,D,C,D,O,D,O],[I,O,O,C,B,O,O,C,O,O]) = [([I,J,I,C,D,C,D,O,D,O,O],[I,O,O,C,B,O,O,C,O,O,O]),([I,J,I,C,D,C,D,O,D,O,A],[I,O,O,C,B,O,O,C,O,O,B]),([I,J,I,C,D,C,D,O,D,O,D],[I,O,O,C,B,O,O,C,O,O,B])] := by decide +kernel
theorem node10_97 : children 10 ([I,J,I,C,D,C,D,O,D,A],[I,O,O,C,B,O,O,C,O,B]) = [([I,J,I,C,D,C,D,O,D,A,O],[I,O,O,C,B,O,O,C,O,B,O])] := by decide +kernel
theorem node10_98 : children 10 ([I,J,I,C,D,C,D,O,D,B],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_99 : children 10 ([I,J,I,C,D,C,D,O,D,C],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
#print axioms node10_90
end Atlas
