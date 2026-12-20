import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node7_28 : children 7 ([I,J,I,C,A,B,D],[I,O,O,C,B,O,O]) = [([I,J,I,C,A,B,D,O],[I,O,O,C,B,O,O,A]),([I,J,I,C,A,B,D,O],[I,O,O,C,B,O,O,C]),([I,J,I,C,A,B,D,O],[I,O,O,C,B,O,O,D])] := by decide +kernel
theorem node7_29 : children 7 ([I,J,I,C,A,C,A],[I,O,O,C,B,O,O]) = [([I,J,I,C,A,C,A,O],[I,O,O,C,B,O,O,A]),([I,J,I,C,A,C,A,O],[I,O,O,C,B,O,O,C]),([I,J,I,C,A,C,A,O],[I,O,O,C,B,O,O,D]),([I,J,I,C,A,C,A,B],[I,O,O,C,B,O,O,I]),([I,J,I,C,A,C,A,C],[I,O,O,C,B,O,O,I])] := by decide +kernel
theorem node7_30 : children 7 ([I,J,I,C,A,C,D],[I,O,O,C,B,O,O]) = [([I,J,I,C,A,C,D,O],[I,O,O,C,B,O,O,A]),([I,J,I,C,A,C,D,O],[I,O,O,C,B,O,O,C]),([I,J,I,C,A,C,D,O],[I,O,O,C,B,O,O,D]),([I,J,I,C,A,C,D,B],[I,O,O,C,B,O,O,I])] := by decide +kernel
theorem node7_31 : children 7 ([I,J,I,C,D,B,A],[I,O,O,C,B,O,O]) = [([I,J,I,C,D,B,A,O],[I,O,O,C,B,O,O,A]),([I,J,I,C,D,B,A,O],[I,O,O,C,B,O,O,C]),([I,J,I,C,D,B,A,O],[I,O,O,C,B,O,O,D])] := by decide +kernel
theorem node7_32 : children 7 ([I,J,I,C,D,C,A],[I,O,O,C,B,O,O]) = [([I,J,I,C,D,C,A,O],[I,O,O,C,B,O,O,A]),([I,J,I,C,D,C,A,O],[I,O,O,C,B,O,O,C]),([I,J,I,C,D,C,A,O],[I,O,O,C,B,O,O,D]),([I,J,I,C,D,C,A,B],[I,O,O,C,B,O,O,I])] := by decide +kernel
theorem node7_33 : children 7 ([I,J,I,C,D,C,D],[I,O,O,C,B,O,O]) = [([I,J,I,C,D,C,D,O],[I,O,O,C,B,O,O,A]),([I,J,I,C,D,C,D,O],[I,O,O,C,B,O,O,C]),([I,J,I,C,D,C,D,O],[I,O,O,C,B,O,O,D]),([I,J,I,C,D,C,D,B],[I,O,O,C,B,O,O,I]),([I,J,I,C,D,C,D,C],[I,O,O,C,B,O,O,I])] := by decide +kernel
theorem node7_34 : children 7 ([I,J,I,J,I,J,O],[I,O,O,J,O,O,O]) = [] := by decide +kernel
theorem node7_35 : children 7 ([I,J,I,J,I,J,A],[I,O,O,J,O,O,A]) = [([I,J,I,J,I,J,A,J],[I,O,O,J,O,O,A,O])] := by decide +kernel
theorem node7_36 : children 7 ([I,J,I,J,I,J,A],[I,O,O,J,O,O,D]) = [([I,J,I,J,I,J,A,J],[I,O,O,J,O,O,D,O])] := by decide +kernel
theorem node7_37 : children 7 ([I,J,I,J,I,J,D],[I,O,O,J,O,O,A]) = [([I,J,I,J,I,J,D,J],[I,O,O,J,O,O,A,O])] := by decide +kernel
theorem node7_38 : children 7 ([I,J,I,J,I,J,D],[I,O,O,J,O,O,D]) = [([I,J,I,J,I,J,D,J],[I,O,O,J,O,O,D,O])] := by decide +kernel
theorem node7_39 : children 7 ([I,J,I,J,I,J,I],[I,O,O,J,O,O,I]) = [([I,J,I,J,I,J,I,O],[I,O,O,J,O,O,I,O])] := by decide +kernel
#print axioms node7_28
end Atlas
