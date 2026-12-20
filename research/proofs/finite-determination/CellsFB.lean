import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node5_28 : children 5 ([I,J,I,C,I],[I,O,O,B,I]) = [] := by decide +kernel
theorem node5_29 : children 5 ([I,J,I,C,O],[I,O,O,C,O]) = [([I,J,I,C,O,B],[I,O,O,C,O,O]),([I,J,I,C,O,C],[I,O,O,C,O,O]),([I,J,I,C,O,J],[I,O,O,C,O,A]),([I,J,I,C,O,J],[I,O,O,C,O,B]),([I,J,I,C,O,J],[I,O,O,C,O,D])] := by decide +kernel
theorem node5_30 : children 5 ([I,J,I,C,A],[I,O,O,C,A]) = [([I,J,I,C,A,O],[I,O,O,C,A,B]),([I,J,I,C,A,O],[I,O,O,C,A,D])] := by decide +kernel
theorem node5_31 : children 5 ([I,J,I,C,A],[I,O,O,C,B]) = [([I,J,I,C,A,B],[I,O,O,C,B,O]),([I,J,I,C,A,C],[I,O,O,C,B,O])] := by decide +kernel
theorem node5_32 : children 5 ([I,J,I,C,A],[I,O,O,C,D]) = [([I,J,I,C,A,O],[I,O,O,C,D,A]),([I,J,I,C,A,O],[I,O,O,C,D,B])] := by decide +kernel
theorem node5_33 : children 5 ([I,J,I,C,D],[I,O,O,C,A]) = [([I,J,I,C,D,O],[I,O,O,C,A,B]),([I,J,I,C,D,O],[I,O,O,C,A,D])] := by decide +kernel
theorem node5_34 : children 5 ([I,J,I,C,D],[I,O,O,C,B]) = [([I,J,I,C,D,B],[I,O,O,C,B,O]),([I,J,I,C,D,C],[I,O,O,C,B,O])] := by decide +kernel
theorem node5_35 : children 5 ([I,J,I,C,D],[I,O,O,C,D]) = [([I,J,I,C,D,O],[I,O,O,C,D,A]),([I,J,I,C,D,O],[I,O,O,C,D,B])] := by decide +kernel
theorem node5_36 : children 5 ([I,J,I,C,I],[I,O,O,C,I]) = [] := by decide +kernel
theorem node5_37 : children 5 ([I,J,I,C,O],[I,O,O,D,J]) = [([I,J,I,C,O,B],[I,O,O,D,J,O]),([I,J,I,C,O,C],[I,O,O,D,J,O]),([I,J,I,C,O,J],[I,O,O,D,J,A])] := by decide +kernel
theorem node5_38 : children 5 ([I,J,I,J,I],[I,O,O,J,O]) = [([I,J,I,J,I,J],[I,O,O,J,O,O])] := by decide +kernel
#print axioms node5_28
end Atlas
