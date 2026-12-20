import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_180 : children 12 ([I,J,I,C,A,C,A,O,A,O,A,D],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_181 : children 12 ([I,J,I,C,A,C,A,O,A,O,D,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_182 : children 12 ([I,J,I,C,A,C,A,O,A,D,O,O],[I,O,O,C,B,O,O,C,O,B,O,C]) = [] := by decide +kernel
theorem node12_183 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,O],[I,O,O,C,B,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node12_184 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_185 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_186 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_187 : children 12 ([I,J,I,C,A,C,A,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_188 : children 12 ([I,J,I,C,A,C,A,O,D,O,A,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_189 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,O],[I,O,O,C,B,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node12_190 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_191 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_192 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_193 : children 12 ([I,J,I,C,D,C,D,O,A,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_194 : children 12 ([I,J,I,C,D,C,D,O,A,O,D,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_195 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,O],[I,O,O,C,B,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node12_196 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,A],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_197 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,A],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
#print axioms node12_180
end Atlas
