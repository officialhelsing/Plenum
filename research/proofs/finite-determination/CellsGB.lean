import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node6_28 : children 6 ([I,J,I,B,A,B],[I,O,O,C,B,O]) = [([I,J,I,B,A,B,A],[I,O,O,C,B,O,O]),([I,J,I,B,A,B,D],[I,O,O,C,B,O,O])] := by decide +kernel
theorem node6_29 : children 6 ([I,J,I,B,A,C],[I,O,O,C,B,O]) = [([I,J,I,B,A,C,D],[I,O,O,C,B,O,O])] := by decide +kernel
theorem node6_30 : children 6 ([I,J,I,B,A,O],[I,O,O,C,D,A]) = [] := by decide +kernel
theorem node6_31 : children 6 ([I,J,I,B,A,O],[I,O,O,C,D,B]) = [] := by decide +kernel
theorem node6_32 : children 6 ([I,J,I,B,D,O],[I,O,O,C,A,B]) = [] := by decide +kernel
theorem node6_33 : children 6 ([I,J,I,B,D,O],[I,O,O,C,A,D]) = [] := by decide +kernel
theorem node6_34 : children 6 ([I,J,I,B,D,B],[I,O,O,C,B,O]) = [([I,J,I,B,D,B,A],[I,O,O,C,B,O,O]),([I,J,I,B,D,B,D],[I,O,O,C,B,O,O])] := by decide +kernel
theorem node6_35 : children 6 ([I,J,I,B,D,C],[I,O,O,C,B,O]) = [([I,J,I,B,D,C,A],[I,O,O,C,B,O,O])] := by decide +kernel
theorem node6_36 : children 6 ([I,J,I,B,D,O],[I,O,O,C,D,A]) = [] := by decide +kernel
theorem node6_37 : children 6 ([I,J,I,B,D,O],[I,O,O,C,D,B]) = [] := by decide +kernel
theorem node6_38 : children 6 ([I,J,I,B,O,B],[I,O,O,D,J,O]) = [] := by decide +kernel
theorem node6_39 : children 6 ([I,J,I,B,O,C],[I,O,O,D,J,O]) = [] := by decide +kernel
theorem node6_40 : children 6 ([I,J,I,B,O,J],[I,O,O,D,J,A]) = [] := by decide +kernel
theorem node6_41 : children 6 ([I,J,I,C,O,B],[I,O,O,A,J,O]) = [] := by decide +kernel
theorem node6_42 : children 6 ([I,J,I,C,O,C],[I,O,O,A,J,O]) = [] := by decide +kernel
theorem node6_43 : children 6 ([I,J,I,C,O,J],[I,O,O,A,J,D]) = [] := by decide +kernel
theorem node6_44 : children 6 ([I,J,I,C,O,B],[I,O,O,B,O,O]) = [([I,J,I,C,O,B,I],[I,O,O,B,O,O,O])] := by decide +kernel
theorem node6_45 : children 6 ([I,J,I,C,O,C],[I,O,O,B,O,O]) = [([I,J,I,C,O,C,I],[I,O,O,B,O,O,O])] := by decide +kernel
theorem node6_46 : children 6 ([I,J,I,C,O,J],[I,O,O,B,O,A]) = [] := by decide +kernel
theorem node6_47 : children 6 ([I,J,I,C,O,J],[I,O,O,B,O,C]) = [] := by decide +kernel
theorem node6_48 : children 6 ([I,J,I,C,O,J],[I,O,O,B,O,D]) = [] := by decide +kernel
theorem node6_49 : children 6 ([I,J,I,C,A,O],[I,O,O,B,A,C]) = [] := by decide +kernel
theorem node6_50 : children 6 ([I,J,I,C,A,O],[I,O,O,B,A,D]) = [] := by decide +kernel
theorem node6_51 : children 6 ([I,J,I,C,A,B],[I,O,O,B,C,O]) = [([I,J,I,C,A,B,D],[I,O,O,B,C,O,O])] := by decide +kernel
theorem node6_52 : children 6 ([I,J,I,C,A,C],[I,O,O,B,C,O]) = [([I,J,I,C,A,C,A],[I,O,O,B,C,O,O]),([I,J,I,C,A,C,D],[I,O,O,B,C,O,O])] := by decide +kernel
theorem node6_53 : children 6 ([I,J,I,C,A,O],[I,O,O,B,D,A]) = [] := by decide +kernel
theorem node6_54 : children 6 ([I,J,I,C,A,O],[I,O,O,B,D,C]) = [] := by decide +kernel
theorem node6_55 : children 6 ([I,J,I,C,D,O],[I,O,O,B,A,C]) = [] := by decide +kernel
#print axioms node6_28
end Atlas
