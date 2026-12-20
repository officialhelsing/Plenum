import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node10_18 : children 10 ([I,J,I,B,D,B,D,O,D,A],[I,O,O,B,C,O,O,B,O,C]) = [([I,J,I,B,D,B,D,O,D,A,O],[I,O,O,B,C,O,O,B,O,C,O])] := by decide +kernel
theorem node10_19 : children 10 ([I,J,I,B,D,B,D,O,D,B],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_20 : children 10 ([I,J,I,B,D,B,D,O,D,C],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_21 : children 10 ([I,J,I,B,D,C,A,O,D,O],[I,O,O,B,C,O,O,A,O,O]) = [] := by decide +kernel
theorem node10_22 : children 10 ([I,J,I,B,D,C,A,O,D,B],[I,O,O,B,C,O,O,A,O,D]) = [] := by decide +kernel
theorem node10_23 : children 10 ([I,J,I,B,D,C,A,O,D,O],[I,O,O,B,C,O,O,D,O,O]) = [] := by decide +kernel
theorem node10_24 : children 10 ([I,J,I,B,D,C,A,O,D,B],[I,O,O,B,C,O,O,D,O,A]) = [] := by decide +kernel
theorem node10_25 : children 10 ([I,J,I,B,O,C,I,O,O,C],[I,O,O,C,O,O,O,O,J,O]) = [] := by decide +kernel
theorem node10_26 : children 10 ([I,J,I,B,A,B,A,O,A,O],[I,O,O,C,B,O,O,C,O,O]) = [([I,J,I,B,A,B,A,O,A,O,O],[I,O,O,C,B,O,O,C,O,O,O]),([I,J,I,B,A,B,A,O,A,O,A],[I,O,O,C,B,O,O,C,O,O,B]),([I,J,I,B,A,B,A,O,A,O,D],[I,O,O,C,B,O,O,C,O,O,B])] := by decide +kernel
theorem node10_27 : children 10 ([I,J,I,B,A,B,A,O,A,B],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_28 : children 10 ([I,J,I,B,A,B,A,O,A,C],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_29 : children 10 ([I,J,I,B,A,B,A,O,A,D],[I,O,O,C,B,O,O,C,O,B]) = [([I,J,I,B,A,B,A,O,A,D,O],[I,O,O,C,B,O,O,C,O,B,O])] := by decide +kernel
theorem node10_30 : children 10 ([I,J,I,B,A,B,A,O,D,O],[I,O,O,C,B,O,O,C,O,O]) = [([I,J,I,B,A,B,A,O,D,O,O],[I,O,O,C,B,O,O,C,O,O,O]),([I,J,I,B,A,B,A,O,D,O,A],[I,O,O,C,B,O,O,C,O,O,B])] := by decide +kernel
theorem node10_31 : children 10 ([I,J,I,B,A,B,A,O,D,C],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_32 : children 10 ([I,J,I,B,A,B,D,O,A,O],[I,O,O,C,B,O,O,C,O,O]) = [] := by decide +kernel
theorem node10_33 : children 10 ([I,J,I,B,A,B,D,O,A,C],[I,O,O,C,B,O,O,C,O,B]) = [([I,J,I,B,A,B,D,O,A,C,O],[I,O,O,C,B,O,O,C,O,B,O])] := by decide +kernel
theorem node10_34 : children 10 ([I,J,I,B,A,C,D,O,A,O],[I,O,O,C,B,O,O,A,O,O]) = [] := by decide +kernel
theorem node10_35 : children 10 ([I,J,I,B,A,C,D,O,A,B],[I,O,O,C,B,O,O,A,O,D]) = [] := by decide +kernel
#print axioms node10_18
end Atlas
