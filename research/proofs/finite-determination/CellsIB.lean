import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node8_28 : children 8 ([I,J,I,B,D,B,D,O],[I,O,O,B,C,O,O,B]) = [([I,J,I,B,D,B,D,O,A],[I,O,O,B,C,O,O,B,O]),([I,J,I,B,D,B,D,O,D],[I,O,O,B,C,O,O,B,O])] := by decide +kernel
theorem node8_29 : children 8 ([I,J,I,B,D,B,D,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,B,D,B,D,O,O],[I,O,O,B,C,O,O,D,A])] := by decide +kernel
theorem node8_30 : children 8 ([I,J,I,B,D,B,D,B],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_31 : children 8 ([I,J,I,B,D,B,D,C],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_32 : children 8 ([I,J,I,B,D,C,A,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,B,D,C,A,O,D],[I,O,O,B,C,O,O,A,O])] := by decide +kernel
theorem node8_33 : children 8 ([I,J,I,B,D,C,A,O],[I,O,O,B,C,O,O,B]) = [] := by decide +kernel
theorem node8_34 : children 8 ([I,J,I,B,D,C,A,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,B,D,C,A,O,D],[I,O,O,B,C,O,O,D,O])] := by decide +kernel
theorem node8_35 : children 8 ([I,J,I,B,O,B,I,O],[I,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node8_36 : children 8 ([I,J,I,B,O,B,I,C],[I,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node8_37 : children 8 ([I,J,I,B,O,B,I,C],[I,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node8_38 : children 8 ([I,J,I,B,O,B,I,C],[I,O,O,C,O,O,O,C]) = [([I,J,I,B,O,B,I,C,O],[I,O,O,C,O,O,O,C,I])] := by decide +kernel
theorem node8_39 : children 8 ([I,J,I,B,O,B,I,C],[I,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node8_40 : children 8 ([I,J,I,B,O,C,I,O],[I,O,O,C,O,O,O,O]) = [([I,J,I,B,O,C,I,O,O],[I,O,O,C,O,O,O,O,I]),([I,J,I,B,O,C,I,O,O],[I,O,O,C,O,O,O,O,J])] := by decide +kernel
theorem node8_41 : children 8 ([I,J,I,B,O,C,I,B],[I,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node8_42 : children 8 ([I,J,I,B,O,C,I,B],[I,O,O,C,O,O,O,B]) = [([I,J,I,B,O,C,I,B,O],[I,O,O,C,O,O,O,B,O])] := by decide +kernel
theorem node8_43 : children 8 ([I,J,I,B,O,C,I,B],[I,O,O,C,O,O,O,C]) = [([I,J,I,B,O,C,I,B,O],[I,O,O,C,O,O,O,C,O])] := by decide +kernel
theorem node8_44 : children 8 ([I,J,I,B,O,C,I,B],[I,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node8_45 : children 8 ([I,J,I,B,A,B,A,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,B,A,B,A,O,O],[I,O,O,C,B,O,O,A,D])] := by decide +kernel
theorem node8_46 : children 8 ([I,J,I,B,A,B,A,O],[I,O,O,C,B,O,O,C]) = [([I,J,I,B,A,B,A,O,A],[I,O,O,C,B,O,O,C,O]),([I,J,I,B,A,B,A,O,D],[I,O,O,C,B,O,O,C,O])] := by decide +kernel
theorem node8_47 : children 8 ([I,J,I,B,A,B,A,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,B,A,B,A,O,O],[I,O,O,C,B,O,O,D,A])] := by decide +kernel
theorem node8_48 : children 8 ([I,J,I,B,A,B,A,B],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_49 : children 8 ([I,J,I,B,A,B,A,C],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_50 : children 8 ([I,J,I,B,A,B,D,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,B,A,B,D,O,O],[I,O,O,C,B,O,O,A,D])] := by decide +kernel
theorem node8_51 : children 8 ([I,J,I,B,A,B,D,O],[I,O,O,C,B,O,O,C]) = [([I,J,I,B,A,B,D,O,A],[I,O,O,C,B,O,O,C,O])] := by decide +kernel
theorem node8_52 : children 8 ([I,J,I,B,A,B,D,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,B,A,B,D,O,O],[I,O,O,C,B,O,O,D,A])] := by decide +kernel
theorem node8_53 : children 8 ([I,J,I,B,A,B,D,C],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_54 : children 8 ([I,J,I,B,A,C,D,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,B,A,C,D,O,A],[I,O,O,C,B,O,O,A,O])] := by decide +kernel
theorem node8_55 : children 8 ([I,J,I,B,A,C,D,O],[I,O,O,C,B,O,O,C]) = [] := by decide +kernel
#print axioms node8_28
end Atlas
