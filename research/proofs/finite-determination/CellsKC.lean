import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node10_36 : children 10 ([I,J,I,B,A,C,D,O,A,O],[I,O,O,C,B,O,O,D,O,O]) = [] := by decide +kernel
theorem node10_37 : children 10 ([I,J,I,B,A,C,D,O,A,B],[I,O,O,C,B,O,O,D,O,A]) = [] := by decide +kernel
theorem node10_38 : children 10 ([I,J,I,B,D,B,A,O,D,O],[I,O,O,C,B,O,O,C,O,O]) = [] := by decide +kernel
theorem node10_39 : children 10 ([I,J,I,B,D,B,A,O,D,C],[I,O,O,C,B,O,O,C,O,B]) = [([I,J,I,B,D,B,A,O,D,C,O],[I,O,O,C,B,O,O,C,O,B,O])] := by decide +kernel
theorem node10_40 : children 10 ([I,J,I,B,D,B,D,O,A,O],[I,O,O,C,B,O,O,C,O,O]) = [([I,J,I,B,D,B,D,O,A,O,O],[I,O,O,C,B,O,O,C,O,O,O]),([I,J,I,B,D,B,D,O,A,O,D],[I,O,O,C,B,O,O,C,O,O,B])] := by decide +kernel
theorem node10_41 : children 10 ([I,J,I,B,D,B,D,O,A,C],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_42 : children 10 ([I,J,I,B,D,B,D,O,D,O],[I,O,O,C,B,O,O,C,O,O]) = [([I,J,I,B,D,B,D,O,D,O,O],[I,O,O,C,B,O,O,C,O,O,O]),([I,J,I,B,D,B,D,O,D,O,A],[I,O,O,C,B,O,O,C,O,O,B]),([I,J,I,B,D,B,D,O,D,O,D],[I,O,O,C,B,O,O,C,O,O,B])] := by decide +kernel
theorem node10_43 : children 10 ([I,J,I,B,D,B,D,O,D,A],[I,O,O,C,B,O,O,C,O,B]) = [([I,J,I,B,D,B,D,O,D,A,O],[I,O,O,C,B,O,O,C,O,B,O])] := by decide +kernel
theorem node10_44 : children 10 ([I,J,I,B,D,B,D,O,D,B],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_45 : children 10 ([I,J,I,B,D,B,D,O,D,C],[I,O,O,C,B,O,O,C,O,B]) = [] := by decide +kernel
theorem node10_46 : children 10 ([I,J,I,B,D,C,A,O,D,O],[I,O,O,C,B,O,O,A,O,O]) = [] := by decide +kernel
theorem node10_47 : children 10 ([I,J,I,B,D,C,A,O,D,B],[I,O,O,C,B,O,O,A,O,D]) = [] := by decide +kernel
theorem node10_48 : children 10 ([I,J,I,B,D,C,A,O,D,O],[I,O,O,C,B,O,O,D,O,O]) = [] := by decide +kernel
theorem node10_49 : children 10 ([I,J,I,B,D,C,A,O,D,B],[I,O,O,C,B,O,O,D,O,A]) = [] := by decide +kernel
theorem node10_50 : children 10 ([I,J,I,C,O,B,I,O,O,B],[I,O,O,B,O,O,O,O,J,O]) = [] := by decide +kernel
theorem node10_51 : children 10 ([I,J,I,C,A,B,D,O,A,O],[I,O,O,B,C,O,O,A,O,O]) = [] := by decide +kernel
theorem node10_52 : children 10 ([I,J,I,C,A,B,D,O,A,C],[I,O,O,B,C,O,O,A,O,D]) = [] := by decide +kernel
theorem node10_53 : children 10 ([I,J,I,C,A,B,D,O,A,O],[I,O,O,B,C,O,O,D,O,O]) = [] := by decide +kernel
#print axioms node10_36
end Atlas
