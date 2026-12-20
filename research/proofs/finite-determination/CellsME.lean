import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_72 : children 12 ([I,J,I,B,A,B,A,O,A,O,A,D],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_73 : children 12 ([I,J,I,B,A,B,A,O,A,O,D,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_74 : children 12 ([I,J,I,B,A,B,A,O,A,D,O,O],[I,O,O,C,B,O,O,C,O,B,O,C]) = [] := by decide +kernel
theorem node12_75 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,O],[I,O,O,C,B,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node12_76 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_77 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_78 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_79 : children 12 ([I,J,I,B,A,B,A,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_80 : children 12 ([I,J,I,B,A,B,A,O,D,O,A,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_81 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,O],[I,O,O,C,B,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node12_82 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_83 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_84 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_85 : children 12 ([I,J,I,B,D,B,D,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_86 : children 12 ([I,J,I,B,D,B,D,O,A,O,D,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_87 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,O],[I,O,O,C,B,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node12_88 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,A],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_89 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,A],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
#print axioms node12_72
end Atlas
