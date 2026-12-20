import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node7_0 : children 7 ([I,J,I,O,O,O,I],[I,O,O,O,J,O,O]) = [([I,J,I,O,O,O,I,O],[I,O,O,O,J,O,O,O])] := by decide +kernel
theorem node7_1 : children 7 ([I,J,I,O,O,O,J],[I,O,O,O,J,O,O]) = [] := by decide +kernel
theorem node7_2 : children 7 ([I,J,I,B,O,B,I],[I,O,O,B,O,O,O]) = [([I,J,I,B,O,B,I,O],[I,O,O,B,O,O,O,O]),([I,J,I,B,O,B,I,C],[I,O,O,B,O,O,O,A]),([I,J,I,B,O,B,I,C],[I,O,O,B,O,O,O,B]),([I,J,I,B,O,B,I,C],[I,O,O,B,O,O,O,C]),([I,J,I,B,O,B,I,C],[I,O,O,B,O,O,O,D])] := by decide +kernel
theorem node7_3 : children 7 ([I,J,I,B,O,C,I],[I,O,O,B,O,O,O]) = [([I,J,I,B,O,C,I,O],[I,O,O,B,O,O,O,O]),([I,J,I,B,O,C,I,B],[I,O,O,B,O,O,O,A]),([I,J,I,B,O,C,I,B],[I,O,O,B,O,O,O,B]),([I,J,I,B,O,C,I,B],[I,O,O,B,O,O,O,C]),([I,J,I,B,O,C,I,B],[I,O,O,B,O,O,O,D])] := by decide +kernel
theorem node7_4 : children 7 ([I,J,I,B,A,B,A],[I,O,O,B,C,O,O]) = [([I,J,I,B,A,B,A,O],[I,O,O,B,C,O,O,A]),([I,J,I,B,A,B,A,O],[I,O,O,B,C,O,O,B]),([I,J,I,B,A,B,A,O],[I,O,O,B,C,O,O,D]),([I,J,I,B,A,B,A,B],[I,O,O,B,C,O,O,I]),([I,J,I,B,A,B,A,C],[I,O,O,B,C,O,O,I])] := by decide +kernel
theorem node7_5 : children 7 ([I,J,I,B,A,B,D],[I,O,O,B,C,O,O]) = [([I,J,I,B,A,B,D,O],[I,O,O,B,C,O,O,A]),([I,J,I,B,A,B,D,O],[I,O,O,B,C,O,O,B]),([I,J,I,B,A,B,D,O],[I,O,O,B,C,O,O,D]),([I,J,I,B,A,B,D,C],[I,O,O,B,C,O,O,I])] := by decide +kernel
theorem node7_6 : children 7 ([I,J,I,B,A,C,D],[I,O,O,B,C,O,O]) = [([I,J,I,B,A,C,D,O],[I,O,O,B,C,O,O,A]),([I,J,I,B,A,C,D,O],[I,O,O,B,C,O,O,B]),([I,J,I,B,A,C,D,O],[I,O,O,B,C,O,O,D])] := by decide +kernel
theorem node7_7 : children 7 ([I,J,I,B,D,B,A],[I,O,O,B,C,O,O]) = [([I,J,I,B,D,B,A,O],[I,O,O,B,C,O,O,A]),([I,J,I,B,D,B,A,O],[I,O,O,B,C,O,O,B]),([I,J,I,B,D,B,A,O],[I,O,O,B,C,O,O,D]),([I,J,I,B,D,B,A,C],[I,O,O,B,C,O,O,I])] := by decide +kernel
theorem node7_8 : children 7 ([I,J,I,B,D,B,D],[I,O,O,B,C,O,O]) = [([I,J,I,B,D,B,D,O],[I,O,O,B,C,O,O,A]),([I,J,I,B,D,B,D,O],[I,O,O,B,C,O,O,B]),([I,J,I,B,D,B,D,O],[I,O,O,B,C,O,O,D]),([I,J,I,B,D,B,D,B],[I,O,O,B,C,O,O,I]),([I,J,I,B,D,B,D,C],[I,O,O,B,C,O,O,I])] := by decide +kernel
theorem node7_9 : children 7 ([I,J,I,B,D,C,A],[I,O,O,B,C,O,O]) = [([I,J,I,B,D,C,A,O],[I,O,O,B,C,O,O,A]),([I,J,I,B,D,C,A,O],[I,O,O,B,C,O,O,B]),([I,J,I,B,D,C,A,O],[I,O,O,B,C,O,O,D])] := by decide +kernel
theorem node7_10 : children 7 ([I,J,I,B,O,B,I],[I,O,O,C,O,O,O]) = [([I,J,I,B,O,B,I,O],[I,O,O,C,O,O,O,O]),([I,J,I,B,O,B,I,C],[I,O,O,C,O,O,O,A]),([I,J,I,B,O,B,I,C],[I,O,O,C,O,O,O,B]),([I,J,I,B,O,B,I,C],[I,O,O,C,O,O,O,C]),([I,J,I,B,O,B,I,C],[I,O,O,C,O,O,O,D])] := by decide +kernel
theorem node7_11 : children 7 ([I,J,I,B,O,C,I],[I,O,O,C,O,O,O]) = [([I,J,I,B,O,C,I,O],[I,O,O,C,O,O,O,O]),([I,J,I,B,O,C,I,B],[I,O,O,C,O,O,O,A]),([I,J,I,B,O,C,I,B],[I,O,O,C,O,O,O,B]),([I,J,I,B,O,C,I,B],[I,O,O,C,O,O,O,C]),([I,J,I,B,O,C,I,B],[I,O,O,C,O,O,O,D])] := by decide +kernel
theorem node7_12 : children 7 ([I,J,I,B,A,B,A],[I,O,O,C,B,O,O]) = [([I,J,I,B,A,B,A,O],[I,O,O,C,B,O,O,A]),([I,J,I,B,A,B,A,O],[I,O,O,C,B,O,O,C]),([I,J,I,B,A,B,A,O],[I,O,O,C,B,O,O,D]),([I,J,I,B,A,B,A,B],[I,O,O,C,B,O,O,I]),([I,J,I,B,A,B,A,C],[I,O,O,C,B,O,O,I])] := by decide +kernel
theorem node7_13 : children 7 ([I,J,I,B,A,B,D],[I,O,O,C,B,O,O]) = [([I,J,I,B,A,B,D,O],[I,O,O,C,B,O,O,A]),([I,J,I,B,A,B,D,O],[I,O,O,C,B,O,O,C]),([I,J,I,B,A,B,D,O],[I,O,O,C,B,O,O,D]),([I,J,I,B,A,B,D,C],[I,O,O,C,B,O,O,I])] := by decide +kernel
theorem node7_14 : children 7 ([I,J,I,B,A,C,D],[I,O,O,C,B,O,O]) = [([I,J,I,B,A,C,D,O],[I,O,O,C,B,O,O,A]),([I,J,I,B,A,C,D,O],[I,O,O,C,B,O,O,C]),([I,J,I,B,A,C,D,O],[I,O,O,C,B,O,O,D])] := by decide +kernel
theorem node7_15 : children 7 ([I,J,I,B,D,B,A],[I,O,O,C,B,O,O]) = [([I,J,I,B,D,B,A,O],[I,O,O,C,B,O,O,A]),([I,J,I,B,D,B,A,O],[I,O,O,C,B,O,O,C]),([I,J,I,B,D,B,A,O],[I,O,O,C,B,O,O,D]),([I,J,I,B,D,B,A,C],[I,O,O,C,B,O,O,I])] := by decide +kernel
theorem node7_16 : children 7 ([I,J,I,B,D,B,D],[I,O,O,C,B,O,O]) = [([I,J,I,B,D,B,D,O],[I,O,O,C,B,O,O,A]),([I,J,I,B,D,B,D,O],[I,O,O,C,B,O,O,C]),([I,J,I,B,D,B,D,O],[I,O,O,C,B,O,O,D]),([I,J,I,B,D,B,D,B],[I,O,O,C,B,O,O,I]),([I,J,I,B,D,B,D,C],[I,O,O,C,B,O,O,I])] := by decide +kernel
theorem node7_17 : children 7 ([I,J,I,B,D,C,A],[I,O,O,C,B,O,O]) = [([I,J,I,B,D,C,A,O],[I,O,O,C,B,O,O,A]),([I,J,I,B,D,C,A,O],[I,O,O,C,B,O,O,C]),([I,J,I,B,D,C,A,O],[I,O,O,C,B,O,O,D])] := by decide +kernel
theorem node7_18 : children 7 ([I,J,I,C,O,B,I],[I,O,O,B,O,O,O]) = [([I,J,I,C,O,B,I,O],[I,O,O,B,O,O,O,O]),([I,J,I,C,O,B,I,C],[I,O,O,B,O,O,O,A]),([I,J,I,C,O,B,I,C],[I,O,O,B,O,O,O,B]),([I,J,I,C,O,B,I,C],[I,O,O,B,O,O,O,C]),([I,J,I,C,O,B,I,C],[I,O,O,B,O,O,O,D])] := by decide +kernel
theorem node7_19 : children 7 ([I,J,I,C,O,C,I],[I,O,O,B,O,O,O]) = [([I,J,I,C,O,C,I,O],[I,O,O,B,O,O,O,O]),([I,J,I,C,O,C,I,B],[I,O,O,B,O,O,O,A]),([I,J,I,C,O,C,I,B],[I,O,O,B,O,O,O,B]),([I,J,I,C,O,C,I,B],[I,O,O,B,O,O,O,C]),([I,J,I,C,O,C,I,B],[I,O,O,B,O,O,O,D])] := by decide +kernel
theorem node7_20 : children 7 ([I,J,I,C,A,B,D],[I,O,O,B,C,O,O]) = [([I,J,I,C,A,B,D,O],[I,O,O,B,C,O,O,A]),([I,J,I,C,A,B,D,O],[I,O,O,B,C,O,O,B]),([I,J,I,C,A,B,D,O],[I,O,O,B,C,O,O,D])] := by decide +kernel
theorem node7_21 : children 7 ([I,J,I,C,A,C,A],[I,O,O,B,C,O,O]) = [([I,J,I,C,A,C,A,O],[I,O,O,B,C,O,O,A]),([I,J,I,C,A,C,A,O],[I,O,O,B,C,O,O,B]),([I,J,I,C,A,C,A,O],[I,O,O,B,C,O,O,D]),([I,J,I,C,A,C,A,B],[I,O,O,B,C,O,O,I]),([I,J,I,C,A,C,A,C],[I,O,O,B,C,O,O,I])] := by decide +kernel
theorem node7_22 : children 7 ([I,J,I,C,A,C,D],[I,O,O,B,C,O,O]) = [([I,J,I,C,A,C,D,O],[I,O,O,B,C,O,O,A]),([I,J,I,C,A,C,D,O],[I,O,O,B,C,O,O,B]),([I,J,I,C,A,C,D,O],[I,O,O,B,C,O,O,D]),([I,J,I,C,A,C,D,B],[I,O,O,B,C,O,O,I])] := by decide +kernel
theorem node7_23 : children 7 ([I,J,I,C,D,B,A],[I,O,O,B,C,O,O]) = [([I,J,I,C,D,B,A,O],[I,O,O,B,C,O,O,A]),([I,J,I,C,D,B,A,O],[I,O,O,B,C,O,O,B]),([I,J,I,C,D,B,A,O],[I,O,O,B,C,O,O,D])] := by decide +kernel
theorem node7_24 : children 7 ([I,J,I,C,D,C,A],[I,O,O,B,C,O,O]) = [([I,J,I,C,D,C,A,O],[I,O,O,B,C,O,O,A]),([I,J,I,C,D,C,A,O],[I,O,O,B,C,O,O,B]),([I,J,I,C,D,C,A,O],[I,O,O,B,C,O,O,D]),([I,J,I,C,D,C,A,B],[I,O,O,B,C,O,O,I])] := by decide +kernel
theorem node7_25 : children 7 ([I,J,I,C,D,C,D],[I,O,O,B,C,O,O]) = [([I,J,I,C,D,C,D,O],[I,O,O,B,C,O,O,A]),([I,J,I,C,D,C,D,O],[I,O,O,B,C,O,O,B]),([I,J,I,C,D,C,D,O],[I,O,O,B,C,O,O,D]),([I,J,I,C,D,C,D,B],[I,O,O,B,C,O,O,I]),([I,J,I,C,D,C,D,C],[I,O,O,B,C,O,O,I])] := by decide +kernel
theorem node7_26 : children 7 ([I,J,I,C,O,B,I],[I,O,O,C,O,O,O]) = [([I,J,I,C,O,B,I,O],[I,O,O,C,O,O,O,O]),([I,J,I,C,O,B,I,C],[I,O,O,C,O,O,O,A]),([I,J,I,C,O,B,I,C],[I,O,O,C,O,O,O,B]),([I,J,I,C,O,B,I,C],[I,O,O,C,O,O,O,C]),([I,J,I,C,O,B,I,C],[I,O,O,C,O,O,O,D])] := by decide +kernel
theorem node7_27 : children 7 ([I,J,I,C,O,C,I],[I,O,O,C,O,O,O]) = [([I,J,I,C,O,C,I,O],[I,O,O,C,O,O,O,O]),([I,J,I,C,O,C,I,B],[I,O,O,C,O,O,O,A]),([I,J,I,C,O,C,I,B],[I,O,O,C,O,O,O,B]),([I,J,I,C,O,C,I,B],[I,O,O,C,O,O,O,C]),([I,J,I,C,O,C,I,B],[I,O,O,C,O,O,O,D])] := by decide +kernel
#print axioms node7_0
end Atlas
