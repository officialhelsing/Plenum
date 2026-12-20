import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node9_28 : children 9 ([I,J,I,B,A,B,A,O,O],[I,O,O,C,B,O,O,A,D]) = [] := by decide +kernel
theorem node9_29 : children 9 ([I,J,I,B,A,B,A,O,A],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,B,A,B,A,O,A,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,B,A,B,A,O,A,B],[I,O,O,C,B,O,O,C,O,B]),([I,J,I,B,A,B,A,O,A,C],[I,O,O,C,B,O,O,C,O,B]),([I,J,I,B,A,B,A,O,A,D],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_30 : children 9 ([I,J,I,B,A,B,A,O,D],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,B,A,B,A,O,D,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,B,A,B,A,O,D,C],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_31 : children 9 ([I,J,I,B,A,B,A,O,O],[I,O,O,C,B,O,O,D,A]) = [] := by decide +kernel
theorem node9_32 : children 9 ([I,J,I,B,A,B,D,O,O],[I,O,O,C,B,O,O,A,D]) = [] := by decide +kernel
theorem node9_33 : children 9 ([I,J,I,B,A,B,D,O,A],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,B,A,B,D,O,A,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,B,A,B,D,O,A,C],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_34 : children 9 ([I,J,I,B,A,B,D,O,O],[I,O,O,C,B,O,O,D,A]) = [] := by decide +kernel
theorem node9_35 : children 9 ([I,J,I,B,A,C,D,O,A],[I,O,O,C,B,O,O,A,O]) = [([I,J,I,B,A,C,D,O,A,O],[I,O,O,C,B,O,O,A,O,O]),([I,J,I,B,A,C,D,O,A,B],[I,O,O,C,B,O,O,A,O,D])] := by decide +kernel
theorem node9_36 : children 9 ([I,J,I,B,A,C,D,O,A],[I,O,O,C,B,O,O,D,O]) = [([I,J,I,B,A,C,D,O,A,O],[I,O,O,C,B,O,O,D,O,O]),([I,J,I,B,A,C,D,O,A,B],[I,O,O,C,B,O,O,D,O,A])] := by decide +kernel
theorem node9_37 : children 9 ([I,J,I,B,D,B,A,O,O],[I,O,O,C,B,O,O,A,D]) = [] := by decide +kernel
theorem node9_38 : children 9 ([I,J,I,B,D,B,A,O,D],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,B,D,B,A,O,D,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,B,D,B,A,O,D,C],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_39 : children 9 ([I,J,I,B,D,B,A,O,O],[I,O,O,C,B,O,O,D,A]) = [] := by decide +kernel
theorem node9_40 : children 9 ([I,J,I,B,D,B,D,O,O],[I,O,O,C,B,O,O,A,D]) = [] := by decide +kernel
theorem node9_41 : children 9 ([I,J,I,B,D,B,D,O,A],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,B,D,B,D,O,A,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,B,D,B,D,O,A,C],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_42 : children 9 ([I,J,I,B,D,B,D,O,D],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,B,D,B,D,O,D,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,B,D,B,D,O,D,A],[I,O,O,C,B,O,O,C,O,B]),([I,J,I,B,D,B,D,O,D,B],[I,O,O,C,B,O,O,C,O,B]),([I,J,I,B,D,B,D,O,D,C],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_43 : children 9 ([I,J,I,B,D,B,D,O,O],[I,O,O,C,B,O,O,D,A]) = [] := by decide +kernel
theorem node9_44 : children 9 ([I,J,I,B,D,C,A,O,D],[I,O,O,C,B,O,O,A,O]) = [([I,J,I,B,D,C,A,O,D,O],[I,O,O,C,B,O,O,A,O,O]),([I,J,I,B,D,C,A,O,D,B],[I,O,O,C,B,O,O,A,O,D])] := by decide +kernel
theorem node9_45 : children 9 ([I,J,I,B,D,C,A,O,D],[I,O,O,C,B,O,O,D,O]) = [([I,J,I,B,D,C,A,O,D,O],[I,O,O,C,B,O,O,D,O,O]),([I,J,I,B,D,C,A,O,D,B],[I,O,O,C,B,O,O,D,O,A])] := by decide +kernel
theorem node9_46 : children 9 ([I,J,I,C,O,B,I,O,O],[I,O,O,B,O,O,O,O,I]) = [] := by decide +kernel
theorem node9_47 : children 9 ([I,J,I,C,O,B,I,O,O],[I,O,O,B,O,O,O,O,J]) = [([I,J,I,C,O,B,I,O,O,B],[I,O,O,B,O,O,O,O,J,O])] := by decide +kernel
theorem node9_48 : children 9 ([I,J,I,C,O,B,I,C,O],[I,O,O,B,O,O,O,B,O]) = [] := by decide +kernel
theorem node9_49 : children 9 ([I,J,I,C,O,B,I,C,O],[I,O,O,B,O,O,O,C,O]) = [] := by decide +kernel
theorem node9_50 : children 9 ([I,J,I,C,O,C,I,B,O],[I,O,O,B,O,O,O,B,I]) = [] := by decide +kernel
theorem node9_51 : children 9 ([I,J,I,C,A,B,D,O,A],[I,O,O,B,C,O,O,A,O]) = [([I,J,I,C,A,B,D,O,A,O],[I,O,O,B,C,O,O,A,O,O]),([I,J,I,C,A,B,D,O,A,C],[I,O,O,B,C,O,O,A,O,D])] := by decide +kernel
theorem node9_52 : children 9 ([I,J,I,C,A,B,D,O,A],[I,O,O,B,C,O,O,D,O]) = [([I,J,I,C,A,B,D,O,A,O],[I,O,O,B,C,O,O,D,O,O]),([I,J,I,C,A,B,D,O,A,C],[I,O,O,B,C,O,O,D,O,A])] := by decide +kernel
theorem node9_53 : children 9 ([I,J,I,C,A,C,A,O,O],[I,O,O,B,C,O,O,A,D]) = [] := by decide +kernel
theorem node9_54 : children 9 ([I,J,I,C,A,C,A,O,A],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,C,A,C,A,O,A,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,C,A,C,A,O,A,B],[I,O,O,B,C,O,O,B,O,C]),([I,J,I,C,A,C,A,O,A,C],[I,O,O,B,C,O,O,B,O,C]),([I,J,I,C,A,C,A,O,A,D],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_55 : children 9 ([I,J,I,C,A,C,A,O,D],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,C,A,C,A,O,D,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,C,A,C,A,O,D,B],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
#print axioms node9_28
end Atlas
