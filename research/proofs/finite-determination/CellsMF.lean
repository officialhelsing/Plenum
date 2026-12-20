import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_90 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,A],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_91 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,A],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_92 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_93 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_94 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_95 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_96 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_97 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_98 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_99 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_100 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,J],[I,O,O,C,B,O,O,C,O,O,O,I]) = [] := by decide +kernel
theorem node12_101 : children 12 ([I,J,I,B,D,B,D,O,D,O,O,J],[I,O,O,C,B,O,O,C,O,O,O,J]) = [] := by decide +kernel
theorem node12_102 : children 12 ([I,J,I,B,D,B,D,O,D,O,A,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_103 : children 12 ([I,J,I,B,D,B,D,O,D,O,D,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_104 : children 12 ([I,J,I,B,D,B,D,O,D,O,D,A],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_105 : children 12 ([I,J,I,B,D,B,D,O,D,O,D,B],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_106 : children 12 ([I,J,I,B,D,B,D,O,D,O,D,C],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_107 : children 12 ([I,J,I,B,D,B,D,O,D,A,O,O],[I,O,O,C,B,O,O,C,O,B,O,C]) = [] := by decide +kernel
#print axioms node12_90
end Atlas
