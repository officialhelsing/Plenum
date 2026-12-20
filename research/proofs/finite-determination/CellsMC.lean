import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_36 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,A],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_37 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,A],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_38 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_39 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_40 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_41 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_42 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_43 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_44 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_45 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_46 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,J],[I,O,O,B,C,O,O,B,O,O,O,I]) = [] := by decide +kernel
theorem node12_47 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,J],[I,O,O,B,C,O,O,B,O,O,O,J]) = [] := by decide +kernel
theorem node12_48 : children 12 ([I,J,I,B,D,B,D,O,D,O,A,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_49 : children 12 ([I,J,I,B,D,B,D,O,D,O,D,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_50 : children 12 ([I,J,I,B,D,B,D,O,D,O,D,A],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_51 : children 12 ([I,J,I,B,D,B,D,O,D,O,D,B],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_52 : children 12 ([I,J,I,B,D,B,D,O,D,O,D,C],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_53 : children 12 ([I,J,I,B,D,B,D,O,D,A,O,O],[I,O,O,B,C,O,O,B,O,C,O,B]) = [] := by decide +kernel
#print axioms node12_36
end Atlas
