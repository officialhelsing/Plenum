import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node8_0 : children 8 ([I,J,I,O,O,O,I,O],[I,O,O,O,J,O,O,O]) = [] := by decide +kernel
theorem node8_1 : children 8 ([I,J,I,B,O,B,I,O],[I,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node8_2 : children 8 ([I,J,I,B,O,B,I,C],[I,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node8_3 : children 8 ([I,J,I,B,O,B,I,C],[I,O,O,B,O,O,O,B]) = [([I,J,I,B,O,B,I,C,O],[I,O,O,B,O,O,O,B,I])] := by decide +kernel
theorem node8_4 : children 8 ([I,J,I,B,O,B,I,C],[I,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node8_5 : children 8 ([I,J,I,B,O,B,I,C],[I,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node8_6 : children 8 ([I,J,I,B,O,C,I,O],[I,O,O,B,O,O,O,O]) = [([I,J,I,B,O,C,I,O,O],[I,O,O,B,O,O,O,O,I]),([I,J,I,B,O,C,I,O,O],[I,O,O,B,O,O,O,O,J])] := by decide +kernel
theorem node8_7 : children 8 ([I,J,I,B,O,C,I,B],[I,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node8_8 : children 8 ([I,J,I,B,O,C,I,B],[I,O,O,B,O,O,O,B]) = [([I,J,I,B,O,C,I,B,O],[I,O,O,B,O,O,O,B,O])] := by decide +kernel
theorem node8_9 : children 8 ([I,J,I,B,O,C,I,B],[I,O,O,B,O,O,O,C]) = [([I,J,I,B,O,C,I,B,O],[I,O,O,B,O,O,O,C,O])] := by decide +kernel
theorem node8_10 : children 8 ([I,J,I,B,O,C,I,B],[I,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node8_11 : children 8 ([I,J,I,B,A,B,A,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,B,A,B,A,O,O],[I,O,O,B,C,O,O,A,D])] := by decide +kernel
theorem node8_12 : children 8 ([I,J,I,B,A,B,A,O],[I,O,O,B,C,O,O,B]) = [([I,J,I,B,A,B,A,O,A],[I,O,O,B,C,O,O,B,O]),([I,J,I,B,A,B,A,O,D],[I,O,O,B,C,O,O,B,O])] := by decide +kernel
theorem node8_13 : children 8 ([I,J,I,B,A,B,A,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,B,A,B,A,O,O],[I,O,O,B,C,O,O,D,A])] := by decide +kernel
theorem node8_14 : children 8 ([I,J,I,B,A,B,A,B],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_15 : children 8 ([I,J,I,B,A,B,A,C],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_16 : children 8 ([I,J,I,B,A,B,D,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,B,A,B,D,O,O],[I,O,O,B,C,O,O,A,D])] := by decide +kernel
theorem node8_17 : children 8 ([I,J,I,B,A,B,D,O],[I,O,O,B,C,O,O,B]) = [([I,J,I,B,A,B,D,O,A],[I,O,O,B,C,O,O,B,O])] := by decide +kernel
theorem node8_18 : children 8 ([I,J,I,B,A,B,D,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,B,A,B,D,O,O],[I,O,O,B,C,O,O,D,A])] := by decide +kernel
theorem node8_19 : children 8 ([I,J,I,B,A,B,D,C],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_20 : children 8 ([I,J,I,B,A,C,D,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,B,A,C,D,O,A],[I,O,O,B,C,O,O,A,O])] := by decide +kernel
theorem node8_21 : children 8 ([I,J,I,B,A,C,D,O],[I,O,O,B,C,O,O,B]) = [] := by decide +kernel
theorem node8_22 : children 8 ([I,J,I,B,A,C,D,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,B,A,C,D,O,A],[I,O,O,B,C,O,O,D,O])] := by decide +kernel
theorem node8_23 : children 8 ([I,J,I,B,D,B,A,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,B,D,B,A,O,O],[I,O,O,B,C,O,O,A,D])] := by decide +kernel
theorem node8_24 : children 8 ([I,J,I,B,D,B,A,O],[I,O,O,B,C,O,O,B]) = [([I,J,I,B,D,B,A,O,D],[I,O,O,B,C,O,O,B,O])] := by decide +kernel
theorem node8_25 : children 8 ([I,J,I,B,D,B,A,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,B,D,B,A,O,O],[I,O,O,B,C,O,O,D,A])] := by decide +kernel
theorem node8_26 : children 8 ([I,J,I,B,D,B,A,C],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_27 : children 8 ([I,J,I,B,D,B,D,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,B,D,B,D,O,O],[I,O,O,B,C,O,O,A,D])] := by decide +kernel
#print axioms node8_0
end Atlas
