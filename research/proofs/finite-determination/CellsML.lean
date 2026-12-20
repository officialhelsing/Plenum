import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node12_198 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,A],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_199 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,A],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_200 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_201 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_202 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_203 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,B],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_204 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node12_205 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node12_206 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,C]) = [] := by decide +kernel
theorem node12_207 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,C],[I,O,O,C,B,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node12_208 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,J],[I,O,O,C,B,O,O,C,O,O,O,I]) = [] := by decide +kernel
theorem node12_209 : children 12 ([I,J,I,C,D,C,D,O,D,O,O,J],[I,O,O,C,B,O,O,C,O,O,O,J]) = [] := by decide +kernel
theorem node12_210 : children 12 ([I,J,I,C,D,C,D,O,D,O,A,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_211 : children 12 ([I,J,I,C,D,C,D,O,D,O,D,O],[I,O,O,C,B,O,O,C,O,O,B,O]) = [] := by decide +kernel
theorem node12_212 : children 12 ([I,J,I,C,D,C,D,O,D,O,D,A],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_213 : children 12 ([I,J,I,C,D,C,D,O,D,O,D,B],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_214 : children 12 ([I,J,I,C,D,C,D,O,D,O,D,C],[I,O,O,C,B,O,O,C,O,O,B,C]) = [] := by decide +kernel
theorem node12_215 : children 12 ([I,J,I,C,D,C,D,O,D,A,O,O],[I,O,O,C,B,O,O,C,O,B,O,C]) = [] := by decide +kernel
#print axioms node12_198
end Atlas
