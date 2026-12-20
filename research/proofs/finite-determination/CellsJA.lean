import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node9_0 : children 9 ([I,J,I,B,O,B,I,C,O],[I,O,O,B,O,O,O,B,I]) = [] := by decide +kernel
theorem node9_1 : children 9 ([I,J,I,B,O,C,I,O,O],[I,O,O,B,O,O,O,O,I]) = [] := by decide +kernel
theorem node9_2 : children 9 ([I,J,I,B,O,C,I,O,O],[I,O,O,B,O,O,O,O,J]) = [([I,J,I,B,O,C,I,O,O,C],[I,O,O,B,O,O,O,O,J,O])] := by decide +kernel
theorem node9_3 : children 9 ([I,J,I,B,O,C,I,B,O],[I,O,O,B,O,O,O,B,O]) = [] := by decide +kernel
theorem node9_4 : children 9 ([I,J,I,B,O,C,I,B,O],[I,O,O,B,O,O,O,C,O]) = [] := by decide +kernel
theorem node9_5 : children 9 ([I,J,I,B,A,B,A,O,O],[I,O,O,B,C,O,O,A,D]) = [] := by decide +kernel
theorem node9_6 : children 9 ([I,J,I,B,A,B,A,O,A],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,B,A,B,A,O,A,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,B,A,B,A,O,A,B],[I,O,O,B,C,O,O,B,O,C]),([I,J,I,B,A,B,A,O,A,C],[I,O,O,B,C,O,O,B,O,C]),([I,J,I,B,A,B,A,O,A,D],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_7 : children 9 ([I,J,I,B,A,B,A,O,D],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,B,A,B,A,O,D,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,B,A,B,A,O,D,C],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_8 : children 9 ([I,J,I,B,A,B,A,O,O],[I,O,O,B,C,O,O,D,A]) = [] := by decide +kernel
theorem node9_9 : children 9 ([I,J,I,B,A,B,D,O,O],[I,O,O,B,C,O,O,A,D]) = [] := by decide +kernel
theorem node9_10 : children 9 ([I,J,I,B,A,B,D,O,A],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,B,A,B,D,O,A,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,B,A,B,D,O,A,C],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_11 : children 9 ([I,J,I,B,A,B,D,O,O],[I,O,O,B,C,O,O,D,A]) = [] := by decide +kernel
theorem node9_12 : children 9 ([I,J,I,B,A,C,D,O,A],[I,O,O,B,C,O,O,A,O]) = [([I,J,I,B,A,C,D,O,A,O],[I,O,O,B,C,O,O,A,O,O]),([I,J,I,B,A,C,D,O,A,B],[I,O,O,B,C,O,O,A,O,D])] := by decide +kernel
theorem node9_13 : children 9 ([I,J,I,B,A,C,D,O,A],[I,O,O,B,C,O,O,D,O]) = [([I,J,I,B,A,C,D,O,A,O],[I,O,O,B,C,O,O,D,O,O]),([I,J,I,B,A,C,D,O,A,B],[I,O,O,B,C,O,O,D,O,A])] := by decide +kernel
theorem node9_14 : children 9 ([I,J,I,B,D,B,A,O,O],[I,O,O,B,C,O,O,A,D]) = [] := by decide +kernel
theorem node9_15 : children 9 ([I,J,I,B,D,B,A,O,D],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,B,D,B,A,O,D,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,B,D,B,A,O,D,C],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_16 : children 9 ([I,J,I,B,D,B,A,O,O],[I,O,O,B,C,O,O,D,A]) = [] := by decide +kernel
theorem node9_17 : children 9 ([I,J,I,B,D,B,D,O,O],[I,O,O,B,C,O,O,A,D]) = [] := by decide +kernel
theorem node9_18 : children 9 ([I,J,I,B,D,B,D,O,A],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,B,D,B,D,O,A,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,B,D,B,D,O,A,C],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_19 : children 9 ([I,J,I,B,D,B,D,O,D],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,B,D,B,D,O,D,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,B,D,B,D,O,D,A],[I,O,O,B,C,O,O,B,O,C]),([I,J,I,B,D,B,D,O,D,B],[I,O,O,B,C,O,O,B,O,C]),([I,J,I,B,D,B,D,O,D,C],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_20 : children 9 ([I,J,I,B,D,B,D,O,O],[I,O,O,B,C,O,O,D,A]) = [] := by decide +kernel
theorem node9_21 : children 9 ([I,J,I,B,D,C,A,O,D],[I,O,O,B,C,O,O,A,O]) = [([I,J,I,B,D,C,A,O,D,O],[I,O,O,B,C,O,O,A,O,O]),([I,J,I,B,D,C,A,O,D,B],[I,O,O,B,C,O,O,A,O,D])] := by decide +kernel
theorem node9_22 : children 9 ([I,J,I,B,D,C,A,O,D],[I,O,O,B,C,O,O,D,O]) = [([I,J,I,B,D,C,A,O,D,O],[I,O,O,B,C,O,O,D,O,O]),([I,J,I,B,D,C,A,O,D,B],[I,O,O,B,C,O,O,D,O,A])] := by decide +kernel
theorem node9_23 : children 9 ([I,J,I,B,O,B,I,C,O],[I,O,O,C,O,O,O,C,I]) = [] := by decide +kernel
theorem node9_24 : children 9 ([I,J,I,B,O,C,I,O,O],[I,O,O,C,O,O,O,O,I]) = [] := by decide +kernel
theorem node9_25 : children 9 ([I,J,I,B,O,C,I,O,O],[I,O,O,C,O,O,O,O,J]) = [([I,J,I,B,O,C,I,O,O,C],[I,O,O,C,O,O,O,O,J,O])] := by decide +kernel
theorem node9_26 : children 9 ([I,J,I,B,O,C,I,B,O],[I,O,O,C,O,O,O,B,O]) = [] := by decide +kernel
theorem node9_27 : children 9 ([I,J,I,B,O,C,I,B,O],[I,O,O,C,O,O,O,C,O]) = [] := by decide +kernel
#print axioms node9_0
end Atlas
