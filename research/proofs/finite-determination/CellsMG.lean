import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_108 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,O],[I,O,O,B,C,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node12_109 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_110 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_111 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_112 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_113 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_114 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_115 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_116 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_117 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,D],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_118 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,D],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_119 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,D],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_120 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,D],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_121 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,J],[I,O,O,B,C,O,O,B,O,O,O,I]) = [] := by decide +kernel
theorem node12_122 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,J],[I,O,O,B,C,O,O,B,O,O,O,J]) = [] := by decide +kernel
theorem node12_123 : children 12 ([I,J,I,C,A,C,A,O,A,O,A,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_124 : children 12 ([I,J,I,C,A,C,A,O,A,O,A,B],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_125 : children 12 ([I,J,I,C,A,C,A,O,A,O,A,C],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
#print axioms node12_108
end Atlas
