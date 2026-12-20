import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_54 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,O],[I,O,O,C,B,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node12_55 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_56 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_57 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_58 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_59 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_60 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_61 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_62 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_63 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,D],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_64 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,D],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_65 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,D],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_66 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,D],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_67 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,J],[I,O,O,C,B,O,O,C,O,O,O,I]) = [] := by decide +kernel
theorem node12_68 : children 12 ([I,J,I,B,A,B,A,O,A,O,O,J],[I,O,O,C,B,O,O,C,O,O,O,J]) = [] := by decide +kernel
theorem node12_69 : children 12 ([I,J,I,B,A,B,A,O,A,O,A,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_70 : children 12 ([I,J,I,B,A,B,A,O,A,O,A,B],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_71 : children 12 ([I,J,I,B,A,B,A,O,A,O,A,C],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
#print axioms node12_54
end Atlas
