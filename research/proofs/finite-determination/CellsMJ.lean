import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_162 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,O],[I,O,O,C,B,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node12_163 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_164 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_165 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_166 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_167 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_168 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_169 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_170 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_171 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,D],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_172 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,D],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_173 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,D],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_174 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,D],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_175 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,J],[I,O,O,C,B,O,O,C,O,O,O,I]) = [] := by decide +kernel
theorem node12_176 : children 12 ([I,J,I,C,A,C,A,O,A,O,O,J],[I,O,O,C,B,O,O,C,O,O,O,J]) = [] := by decide +kernel
theorem node12_177 : children 12 ([I,J,I,C,A,C,A,O,A,O,A,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_178 : children 12 ([I,J,I,C,A,C,A,O,A,O,A,B],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_179 : children 12 ([I,J,I,C,A,C,A,O,A,O,A,C],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
#print axioms node12_162
end Atlas
