import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node4_0 : children 4 ([I,J,I,O],[I,O,O,O]) = [([I,J,I,O,O],[I,O,O,O,I]),([I,J,I,O,O],[I,O,O,O,J])] := by decide +kernel
theorem node4_1 : children 4 ([I,J,I,B],[I,O,O,A]) = [([I,J,I,B,O],[I,O,O,A,J])] := by decide +kernel
theorem node4_2 : children 4 ([I,J,I,B],[I,O,O,B]) = [([I,J,I,B,O],[I,O,O,B,O]),([I,J,I,B,A],[I,O,O,B,A]),([I,J,I,B,A],[I,O,O,B,C]),([I,J,I,B,A],[I,O,O,B,D]),([I,J,I,B,D],[I,O,O,B,A]),([I,J,I,B,D],[I,O,O,B,C]),([I,J,I,B,D],[I,O,O,B,D]),([I,J,I,B,I],[I,O,O,B,I])] := by decide +kernel
theorem node4_3 : children 4 ([I,J,I,B],[I,O,O,C]) = [([I,J,I,B,O],[I,O,O,C,O]),([I,J,I,B,A],[I,O,O,C,A]),([I,J,I,B,A],[I,O,O,C,B]),([I,J,I,B,A],[I,O,O,C,D]),([I,J,I,B,D],[I,O,O,C,A]),([I,J,I,B,D],[I,O,O,C,B]),([I,J,I,B,D],[I,O,O,C,D]),([I,J,I,B,I],[I,O,O,C,I])] := by decide +kernel
theorem node4_4 : children 4 ([I,J,I,B],[I,O,O,D]) = [([I,J,I,B,O],[I,O,O,D,J])] := by decide +kernel
theorem node4_5 : children 4 ([I,J,I,C],[I,O,O,A]) = [([I,J,I,C,O],[I,O,O,A,J])] := by decide +kernel
theorem node4_6 : children 4 ([I,J,I,C],[I,O,O,B]) = [([I,J,I,C,O],[I,O,O,B,O]),([I,J,I,C,A],[I,O,O,B,A]),([I,J,I,C,A],[I,O,O,B,C]),([I,J,I,C,A],[I,O,O,B,D]),([I,J,I,C,D],[I,O,O,B,A]),([I,J,I,C,D],[I,O,O,B,C]),([I,J,I,C,D],[I,O,O,B,D]),([I,J,I,C,I],[I,O,O,B,I])] := by decide +kernel
theorem node4_7 : children 4 ([I,J,I,C],[I,O,O,C]) = [([I,J,I,C,O],[I,O,O,C,O]),([I,J,I,C,A],[I,O,O,C,A]),([I,J,I,C,A],[I,O,O,C,B]),([I,J,I,C,A],[I,O,O,C,D]),([I,J,I,C,D],[I,O,O,C,A]),([I,J,I,C,D],[I,O,O,C,B]),([I,J,I,C,D],[I,O,O,C,D]),([I,J,I,C,I],[I,O,O,C,I])] := by decide +kernel
theorem node4_8 : children 4 ([I,J,I,C],[I,O,O,D]) = [([I,J,I,C,O],[I,O,O,D,J])] := by decide +kernel
theorem node4_9 : children 4 ([I,J,I,J],[I,O,O,I]) = [] := by decide +kernel
theorem node4_10 : children 4 ([I,J,I,J],[I,O,O,J]) = [([I,J,I,J,I],[I,O,O,J,O])] := by decide +kernel
#print axioms node4_0
end Atlas
