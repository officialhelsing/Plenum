import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_18 : children 12 ([I,J,I,B,A,B,A,O,A,O,A,D],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_19 : children 12 ([I,J,I,B,A,B,A,O,A,O,D,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_20 : children 12 ([I,J,I,B,A,B,A,O,A,D,O,O],[I,O,O,B,C,O,O,B,O,C,O,B]) = [] := by decide +kernel
theorem node12_21 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,O],[I,O,O,B,C,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node12_22 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_23 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_24 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_25 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_26 : children 12 ([I,J,I,B,A,B,A,O,D,O,A,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_27 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,O],[I,O,O,B,C,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node12_28 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_29 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_30 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_31 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_32 : children 12 ([I,J,I,B,D,B,D,O,A,O,D,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_33 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,O],[I,O,O,B,C,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node12_34 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,A],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_35 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,A],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
#print axioms node12_18
end Atlas
