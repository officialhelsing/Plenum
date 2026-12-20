import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_0 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,O],[I,O,O,B,C,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node12_1 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_2 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_3 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_4 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_5 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_6 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_7 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_8 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_9 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,D],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_10 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,D],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_11 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,D],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_12 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,D],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_13 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,J],[I,O,O,B,C,O,O,B,O,O,O,I]) = [] := by decide +kernel
theorem node12_14 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,J],[I,O,O,B,C,O,O,B,O,O,O,J]) = [] := by decide +kernel
theorem node12_15 : children 12 ([I,J,I,B,A,B,A,O,A,O,A,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_16 : children 12 ([I,J,I,B,A,B,A,O,A,O,A,B],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_17 : children 12 ([I,J,I,B,A,B,A,O,A,O,A,C],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
#print axioms node12_0
end Atlas
