import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node10_72 : children 10 ([I,J,I,C,D,C,D,O,D,A],[I,O,O,B,C,O,O,B,O,C]) = [([I,J,I,C,D,C,D,O,D,A,O],[I,O,O,B,C,O,O,B,O,C,O])] := by decide +kernel
theorem node10_73 : children 10 ([I,J,I,C,D,C,D,O,D,B],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_74 : children 10 ([I,J,I,C,D,C,D,O,D,C],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_75 : children 10 ([I,J,I,C,O,B,I,O,O,B],[I,O,O,C,O,O,O,O,J,O]) = [] := by decide +kernel
theorem node10_76 : children 10 ([I,J,I,C,A,B,D,O,A,O],[I,O,O,C,B,O,O,A,O,O]) = [] := by decide +kernel
theorem node10_77 : children 10 ([I,J,I,C,A,B,D,O,A,C],[I,O,O,C,B,O,O,A,O,D]) = [] := by decide +kernel
theorem node10_78 : children 10 ([I,J,I,C,A,B,D,O,A,O],[I,O,O,C,B,O,O,D,O,O]) = [] := by decide +kernel
theorem node10_79 : children 10 ([I,J,I,C,A,B,D,O,A,C],[I,O,O,C,B,O,O,D,O,A]) = [] := by decide +kernel
theorem node10_80 : children 10 ([I,J,I,C,A,C,A,O,A,O],[I,O,O,C,B,O,O,C,O,O]) = [([I,J,I,C,A,C,A,O,A,O,O],[I,O,O,C,B,O,O,C,O,O,O]),([I,J,I,C,A,C,A,O,A,O,A],[I,O,O,C,B,O,O,C,O,O,B]),([I,J,I,C,A,C,A,O,A,O,D],[I,O,O,C,B,O,O,C,O,O,B])] := by decide +kernel
theorem node10_81 : children 10 ([I,J,I,C,A,C,A,O,A,B],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_82 : children 10 ([I,J,I,C,A,C,A,O,A,C],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_83 : children 10 ([I,J,I,C,A,C,A,O,A,D],[I,O,O,C,B,O,O,C,O,B]) = [([I,J,I,C,A,C,A,O,A,D,O],[I,O,O,C,B,O,O,C,O,B,O])] := by decide +kernel
theorem node10_84 : children 10 ([I,J,I,C,A,C,A,O,D,O],[I,O,O,C,B,O,O,C,O,O]) = [([I,J,I,C,A,C,A,O,D,O,O],[I,O,O,C,B,O,O,C,O,O,O]),([I,J,I,C,A,C,A,O,D,O,A],[I,O,O,C,B,O,O,C,O,O,B])] := by decide +kernel
theorem node10_85 : children 10 ([I,J,I,C,A,C,A,O,D,B],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_86 : children 10 ([I,J,I,C,A,C,D,O,A,O],[I,O,O,C,B,O,O,C,O,O]) = [] := by decide +kernel
theorem node10_87 : children 10 ([I,J,I,C,A,C,D,O,A,B],[I,O,O,C,B,O,O,C,O,B]) = [([I,J,I,C,A,C,D,O,A,B,O],[I,O,O,C,B,O,O,C,O,B,O])] := by decide +kernel
theorem node10_88 : children 10 ([I,J,I,C,D,B,A,O,D,O],[I,O,O,C,B,O,O,A,O,O]) = [] := by decide +kernel
theorem node10_89 : children 10 ([I,J,I,C,D,B,A,O,D,C],[I,O,O,C,B,O,O,A,O,D]) = [] := by decide +kernel
#print axioms node10_72
end Atlas
