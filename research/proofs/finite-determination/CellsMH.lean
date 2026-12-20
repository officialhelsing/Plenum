import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_126 : children 12 ([I,J,I,C,A,C,A,O,A,O,A,D],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_127 : children 12 ([I,J,I,C,A,C,A,O,A,O,D,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_128 : children 12 ([I,J,I,C,A,C,A,O,A,D,O,O],[I,O,O,B,C,O,O,B,O,C,O,B]) = [] := by decide +kernel
theorem node12_129 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,O],[I,O,O,B,C,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node12_130 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_131 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_132 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_133 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_134 : children 12 ([I,J,I,C,A,C,A,O,D,O,A,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_135 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,O],[I,O,O,B,C,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node12_136 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_137 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_138 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_139 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_140 : children 12 ([I,J,I,C,D,C,D,O,A,O,D,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_141 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,O],[I,O,O,B,C,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node12_142 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,A],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_143 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,A],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
#print axioms node12_126
end Atlas
