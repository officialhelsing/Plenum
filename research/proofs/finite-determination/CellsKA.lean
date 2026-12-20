import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node10_0 : children 10 ([I,J,I,B,O,C,I,O,O,C],[I,O,O,B,O,O,O,O,J,O]) = [] := by decide +kernel
theorem node10_1 : children 10 ([I,J,I,B,A,B,A,O,A,O],[I,O,O,B,C,O,O,B,O,O]) = [([I,J,I,B,A,B,A,O,A,O,O],[I,O,O,B,C,O,O,B,O,O,O]),([I,J,I,B,A,B,A,O,A,O,A],[I,O,O,B,C,O,O,B,O,O,C]),([I,J,I,B,A,B,A,O,A,O,D],[I,O,O,B,C,O,O,B,O,O,C])] := by decide +kernel
theorem node10_2 : children 10 ([I,J,I,B,A,B,A,O,A,B],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_3 : children 10 ([I,J,I,B,A,B,A,O,A,C],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_4 : children 10 ([I,J,I,B,A,B,A,O,A,D],[I,O,O,B,C,O,O,B,O,C]) = [([I,J,I,B,A,B,A,O,A,D,O],[I,O,O,B,C,O,O,B,O,C,O])] := by decide +kernel
theorem node10_5 : children 10 ([I,J,I,B,A,B,A,O,D,O],[I,O,O,B,C,O,O,B,O,O]) = [([I,J,I,B,A,B,A,O,D,O,O],[I,O,O,B,C,O,O,B,O,O,O]),([I,J,I,B,A,B,A,O,D,O,A],[I,O,O,B,C,O,O,B,O,O,C])] := by decide +kernel
theorem node10_6 : children 10 ([I,J,I,B,A,B,A,O,D,C],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_7 : children 10 ([I,J,I,B,A,B,D,O,A,O],[I,O,O,B,C,O,O,B,O,O]) = [] := by decide +kernel
theorem node10_8 : children 10 ([I,J,I,B,A,B,D,O,A,C],[I,O,O,B,C,O,O,B,O,C]) = [([I,J,I,B,A,B,D,O,A,C,O],[I,O,O,B,C,O,O,B,O,C,O])] := by decide +kernel
theorem node10_9 : children 10 ([I,J,I,B,A,C,D,O,A,O],[I,O,O,B,C,O,O,A,O,O]) = [] := by decide +kernel
theorem node10_10 : children 10 ([I,J,I,B,A,C,D,O,A,B],[I,O,O,B,C,O,O,A,O,D]) = [] := by decide +kernel
theorem node10_11 : children 10 ([I,J,I,B,A,C,D,O,A,O],[I,O,O,B,C,O,O,D,O,O]) = [] := by decide +kernel
theorem node10_12 : children 10 ([I,J,I,B,A,C,D,O,A,B],[I,O,O,B,C,O,O,D,O,A]) = [] := by decide +kernel
theorem node10_13 : children 10 ([I,J,I,B,D,B,A,O,D,O],[I,O,O,B,C,O,O,B,O,O]) = [] := by decide +kernel
theorem node10_14 : children 10 ([I,J,I,B,D,B,A,O,D,C],[I,O,O,B,C,O,O,B,O,C]) = [([I,J,I,B,D,B,A,O,D,C,O],[I,O,O,B,C,O,O,B,O,C,O])] := by decide +kernel
theorem node10_15 : children 10 ([I,J,I,B,D,B,D,O,A,O],[I,O,O,B,C,O,O,B,O,O]) = [([I,J,I,B,D,B,D,O,A,O,O],[I,O,O,B,C,O,O,B,O,O,O]),([I,J,I,B,D,B,D,O,A,O,D],[I,O,O,B,C,O,O,B,O,O,C])] := by decide +kernel
theorem node10_16 : children 10 ([I,J,I,B,D,B,D,O,A,C],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_17 : children 10 ([I,J,I,B,D,B,D,O,D,O],[I,O,O,B,C,O,O,B,O,O]) = [([I,J,I,B,D,B,D,O,D,O,O],[I,O,O,B,C,O,O,B,O,O,O]),([I,J,I,B,D,B,D,O,D,O,A],[I,O,O,B,C,O,O,B,O,O,C]),([I,J,I,B,D,B,D,O,D,O,D],[I,O,O,B,C,O,O,B,O,O,C])] := by decide +kernel
#print axioms node10_0
end Atlas
