import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_144 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,A],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_145 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,A],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_146 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_147 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_148 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_149 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,B],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_150 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node12_151 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,B]) = [] := by decide +kernel
theorem node12_152 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node12_153 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,C],[I,O,O,B,C,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node12_154 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,J],[I,O,O,B,C,O,O,B,O,O,O,I]) = [] := by decide +kernel
theorem node12_155 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,J],[I,O,O,B,C,O,O,B,O,O,O,J]) = [] := by decide +kernel
theorem node12_156 : children 12 ([I,J,I,C,D,C,D,O,D,O,A,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_157 : children 12 ([I,J,I,C,D,C,D,O,D,O,D,O],[I,O,O,B,C,O,O,B,O,O,C,O]) = [] := by decide +kernel
theorem node12_158 : children 12 ([I,J,I,C,D,C,D,O,D,O,D,A],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_159 : children 12 ([I,J,I,C,D,C,D,O,D,O,D,B],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_160 : children 12 ([I,J,I,C,D,C,D,O,D,O,D,C],[I,O,O,B,C,O,O,B,O,O,C,B]) = [] := by decide +kernel
theorem node12_161 : children 12 ([I,J,I,C,D,C,D,O,D,A,O,O],[I,O,O,B,C,O,O,B,O,C,O,B]) = [] := by decide +kernel
#print axioms node12_144
end Atlas
