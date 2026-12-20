import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node5_0 : children 5 ([I,J,I,O,O],[I,O,O,O,I]) = [] := by decide +kernel
theorem node5_1 : children 5 ([I,J,I,O,O],[I,O,O,O,J]) = [([I,J,I,O,O,O],[I,O,O,O,J,O])] := by decide +kernel
theorem node5_2 : children 5 ([I,J,I,B,O],[I,O,O,A,J]) = [([I,J,I,B,O,B],[I,O,O,A,J,O]),([I,J,I,B,O,C],[I,O,O,A,J,O]),([I,J,I,B,O,J],[I,O,O,A,J,D])] := by decide +kernel
theorem node5_3 : children 5 ([I,J,I,B,O],[I,O,O,B,O]) = [([I,J,I,B,O,B],[I,O,O,B,O,O]),([I,J,I,B,O,C],[I,O,O,B,O,O]),([I,J,I,B,O,J],[I,O,O,B,O,A]),([I,J,I,B,O,J],[I,O,O,B,O,C]),([I,J,I,B,O,J],[I,O,O,B,O,D])] := by decide +kernel
theorem node5_4 : children 5 ([I,J,I,B,A],[I,O,O,B,A]) = [([I,J,I,B,A,O],[I,O,O,B,A,C]),([I,J,I,B,A,O],[I,O,O,B,A,D])] := by decide +kernel
theorem node5_5 : children 5 ([I,J,I,B,A],[I,O,O,B,C]) = [([I,J,I,B,A,B],[I,O,O,B,C,O]),([I,J,I,B,A,C],[I,O,O,B,C,O])] := by decide +kernel
theorem node5_6 : children 5 ([I,J,I,B,A],[I,O,O,B,D]) = [([I,J,I,B,A,O],[I,O,O,B,D,A]),([I,J,I,B,A,O],[I,O,O,B,D,C])] := by decide +kernel
theorem node5_7 : children 5 ([I,J,I,B,D],[I,O,O,B,A]) = [([I,J,I,B,D,O],[I,O,O,B,A,C]),([I,J,I,B,D,O],[I,O,O,B,A,D])] := by decide +kernel
theorem node5_8 : children 5 ([I,J,I,B,D],[I,O,O,B,C]) = [([I,J,I,B,D,B],[I,O,O,B,C,O]),([I,J,I,B,D,C],[I,O,O,B,C,O])] := by decide +kernel
theorem node5_9 : children 5 ([I,J,I,B,D],[I,O,O,B,D]) = [([I,J,I,B,D,O],[I,O,O,B,D,A]),([I,J,I,B,D,O],[I,O,O,B,D,C])] := by decide +kernel
theorem node5_10 : children 5 ([I,J,I,B,I],[I,O,O,B,I]) = [] := by decide +kernel
theorem node5_11 : children 5 ([I,J,I,B,O],[I,O,O,C,O]) = [([I,J,I,B,O,B],[I,O,O,C,O,O]),([I,J,I,B,O,C],[I,O,O,C,O,O]),([I,J,I,B,O,J],[I,O,O,C,O,A]),([I,J,I,B,O,J],[I,O,O,C,O,B]),([I,J,I,B,O,J],[I,O,O,C,O,D])] := by decide +kernel
theorem node5_12 : children 5 ([I,J,I,B,A],[I,O,O,C,A]) = [([I,J,I,B,A,O],[I,O,O,C,A,B]),([I,J,I,B,A,O],[I,O,O,C,A,D])] := by decide +kernel
theorem node5_13 : children 5 ([I,J,I,B,A],[I,O,O,C,B]) = [([I,J,I,B,A,B],[I,O,O,C,B,O]),([I,J,I,B,A,C],[I,O,O,C,B,O])] := by decide +kernel
theorem node5_14 : children 5 ([I,J,I,B,A],[I,O,O,C,D]) = [([I,J,I,B,A,O],[I,O,O,C,D,A]),([I,J,I,B,A,O],[I,O,O,C,D,B])] := by decide +kernel
theorem node5_15 : children 5 ([I,J,I,B,D],[I,O,O,C,A]) = [([I,J,I,B,D,O],[I,O,O,C,A,B]),([I,J,I,B,D,O],[I,O,O,C,A,D])] := by decide +kernel
theorem node5_16 : children 5 ([I,J,I,B,D],[I,O,O,C,B]) = [([I,J,I,B,D,B],[I,O,O,C,B,O]),([I,J,I,B,D,C],[I,O,O,C,B,O])] := by decide +kernel
theorem node5_17 : children 5 ([I,J,I,B,D],[I,O,O,C,D]) = [([I,J,I,B,D,O],[I,O,O,C,D,A]),([I,J,I,B,D,O],[I,O,O,C,D,B])] := by decide +kernel
theorem node5_18 : children 5 ([I,J,I,B,I],[I,O,O,C,I]) = [] := by decide +kernel
theorem node5_19 : children 5 ([I,J,I,B,O],[I,O,O,D,J]) = [([I,J,I,B,O,B],[I,O,O,D,J,O]),([I,J,I,B,O,C],[I,O,O,D,J,O]),([I,J,I,B,O,J],[I,O,O,D,J,A])] := by decide +kernel
theorem node5_20 : children 5 ([I,J,I,C,O],[I,O,O,A,J]) = [([I,J,I,C,O,B],[I,O,O,A,J,O]),([I,J,I,C,O,C],[I,O,O,A,J,O]),([I,J,I,C,O,J],[I,O,O,A,J,D])] := by decide +kernel
theorem node5_21 : children 5 ([I,J,I,C,O],[I,O,O,B,O]) = [([I,J,I,C,O,B],[I,O,O,B,O,O]),([I,J,I,C,O,C],[I,O,O,B,O,O]),([I,J,I,C,O,J],[I,O,O,B,O,A]),([I,J,I,C,O,J],[I,O,O,B,O,C]),([I,J,I,C,O,J],[I,O,O,B,O,D])] := by decide +kernel
theorem node5_22 : children 5 ([I,J,I,C,A],[I,O,O,B,A]) = [([I,J,I,C,A,O],[I,O,O,B,A,C]),([I,J,I,C,A,O],[I,O,O,B,A,D])] := by decide +kernel
theorem node5_23 : children 5 ([I,J,I,C,A],[I,O,O,B,C]) = [([I,J,I,C,A,B],[I,O,O,B,C,O]),([I,J,I,C,A,C],[I,O,O,B,C,O])] := by decide +kernel
theorem node5_24 : children 5 ([I,J,I,C,A],[I,O,O,B,D]) = [([I,J,I,C,A,O],[I,O,O,B,D,A]),([I,J,I,C,A,O],[I,O,O,B,D,C])] := by decide +kernel
theorem node5_25 : children 5 ([I,J,I,C,D],[I,O,O,B,A]) = [([I,J,I,C,D,O],[I,O,O,B,A,C]),([I,J,I,C,D,O],[I,O,O,B,A,D])] := by decide +kernel
theorem node5_26 : children 5 ([I,J,I,C,D],[I,O,O,B,C]) = [([I,J,I,C,D,B],[I,O,O,B,C,O]),([I,J,I,C,D,C],[I,O,O,B,C,O])] := by decide +kernel
theorem node5_27 : children 5 ([I,J,I,C,D],[I,O,O,B,D]) = [([I,J,I,C,D,O],[I,O,O,B,D,A]),([I,J,I,C,D,O],[I,O,O,B,D,C])] := by decide +kernel
#print axioms node5_0
end Atlas
