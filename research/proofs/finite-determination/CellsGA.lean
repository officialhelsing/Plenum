import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node6_0 : children 6 ([I,J,I,O,O,O],[I,O,O,O,J,O]) = [([I,J,I,O,O,O,I],[I,O,O,O,J,O,O]),([I,J,I,O,O,O,J],[I,O,O,O,J,O,O])] := by decide +kernel
theorem node6_1 : children 6 ([I,J,I,B,O,B],[I,O,O,A,J,O]) = [] := by decide +kernel
theorem node6_2 : children 6 ([I,J,I,B,O,C],[I,O,O,A,J,O]) = [] := by decide +kernel
theorem node6_3 : children 6 ([I,J,I,B,O,J],[I,O,O,A,J,D]) = [] := by decide +kernel
theorem node6_4 : children 6 ([I,J,I,B,O,B],[I,O,O,B,O,O]) = [([I,J,I,B,O,B,I],[I,O,O,B,O,O,O])] := by decide +kernel
theorem node6_5 : children 6 ([I,J,I,B,O,C],[I,O,O,B,O,O]) = [([I,J,I,B,O,C,I],[I,O,O,B,O,O,O])] := by decide +kernel
theorem node6_6 : children 6 ([I,J,I,B,O,J],[I,O,O,B,O,A]) = [] := by decide +kernel
theorem node6_7 : children 6 ([I,J,I,B,O,J],[I,O,O,B,O,C]) = [] := by decide +kernel
theorem node6_8 : children 6 ([I,J,I,B,O,J],[I,O,O,B,O,D]) = [] := by decide +kernel
theorem node6_9 : children 6 ([I,J,I,B,A,O],[I,O,O,B,A,C]) = [] := by decide +kernel
theorem node6_10 : children 6 ([I,J,I,B,A,O],[I,O,O,B,A,D]) = [] := by decide +kernel
theorem node6_11 : children 6 ([I,J,I,B,A,B],[I,O,O,B,C,O]) = [([I,J,I,B,A,B,A],[I,O,O,B,C,O,O]),([I,J,I,B,A,B,D],[I,O,O,B,C,O,O])] := by decide +kernel
theorem node6_12 : children 6 ([I,J,I,B,A,C],[I,O,O,B,C,O]) = [([I,J,I,B,A,C,D],[I,O,O,B,C,O,O])] := by decide +kernel
theorem node6_13 : children 6 ([I,J,I,B,A,O],[I,O,O,B,D,A]) = [] := by decide +kernel
theorem node6_14 : children 6 ([I,J,I,B,A,O],[I,O,O,B,D,C]) = [] := by decide +kernel
theorem node6_15 : children 6 ([I,J,I,B,D,O],[I,O,O,B,A,C]) = [] := by decide +kernel
theorem node6_16 : children 6 ([I,J,I,B,D,O],[I,O,O,B,A,D]) = [] := by decide +kernel
theorem node6_17 : children 6 ([I,J,I,B,D,B],[I,O,O,B,C,O]) = [([I,J,I,B,D,B,A],[I,O,O,B,C,O,O]),([I,J,I,B,D,B,D],[I,O,O,B,C,O,O])] := by decide +kernel
theorem node6_18 : children 6 ([I,J,I,B,D,C],[I,O,O,B,C,O]) = [([I,J,I,B,D,C,A],[I,O,O,B,C,O,O])] := by decide +kernel
theorem node6_19 : children 6 ([I,J,I,B,D,O],[I,O,O,B,D,A]) = [] := by decide +kernel
theorem node6_20 : children 6 ([I,J,I,B,D,O],[I,O,O,B,D,C]) = [] := by decide +kernel
theorem node6_21 : children 6 ([I,J,I,B,O,B],[I,O,O,C,O,O]) = [([I,J,I,B,O,B,I],[I,O,O,C,O,O,O])] := by decide +kernel
theorem node6_22 : children 6 ([I,J,I,B,O,C],[I,O,O,C,O,O]) = [([I,J,I,B,O,C,I],[I,O,O,C,O,O,O])] := by decide +kernel
theorem node6_23 : children 6 ([I,J,I,B,O,J],[I,O,O,C,O,A]) = [] := by decide +kernel
theorem node6_24 : children 6 ([I,J,I,B,O,J],[I,O,O,C,O,B]) = [] := by decide +kernel
theorem node6_25 : children 6 ([I,J,I,B,O,J],[I,O,O,C,O,D]) = [] := by decide +kernel
theorem node6_26 : children 6 ([I,J,I,B,A,O],[I,O,O,C,A,B]) = [] := by decide +kernel
theorem node6_27 : children 6 ([I,J,I,B,A,O],[I,O,O,C,A,D]) = [] := by decide +kernel
#print axioms node6_0
end Atlas
