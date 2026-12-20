import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node8_112 : children 8 ([I,J,I,C,O,C,I,B],[I,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node8_113 : children 8 ([I,J,I,C,A,B,D,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,C,A,B,D,O,A],[I,O,O,C,B,O,O,A,O])] := by decide +kernel
theorem node8_114 : children 8 ([I,J,I,C,A,B,D,O],[I,O,O,C,B,O,O,C]) = [] := by decide +kernel
theorem node8_115 : children 8 ([I,J,I,C,A,B,D,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,C,A,B,D,O,A],[I,O,O,C,B,O,O,D,O])] := by decide +kernel
theorem node8_116 : children 8 ([I,J,I,C,A,C,A,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,C,A,C,A,O,O],[I,O,O,C,B,O,O,A,D])] := by decide +kernel
theorem node8_117 : children 8 ([I,J,I,C,A,C,A,O],[I,O,O,C,B,O,O,C]) = [([I,J,I,C,A,C,A,O,A],[I,O,O,C,B,O,O,C,O]),([I,J,I,C,A,C,A,O,D],[I,O,O,C,B,O,O,C,O])] := by decide +kernel
theorem node8_118 : children 8 ([I,J,I,C,A,C,A,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,C,A,C,A,O,O],[I,O,O,C,B,O,O,D,A])] := by decide +kernel
theorem node8_119 : children 8 ([I,J,I,C,A,C,A,B],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_120 : children 8 ([I,J,I,C,A,C,A,C],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_121 : children 8 ([I,J,I,C,A,C,D,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,C,A,C,D,O,O],[I,O,O,C,B,O,O,A,D])] := by decide +kernel
theorem node8_122 : children 8 ([I,J,I,C,A,C,D,O],[I,O,O,C,B,O,O,C]) = [([I,J,I,C,A,C,D,O,A],[I,O,O,C,B,O,O,C,O])] := by decide +kernel
theorem node8_123 : children 8 ([I,J,I,C,A,C,D,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,C,A,C,D,O,O],[I,O,O,C,B,O,O,D,A])] := by decide +kernel
theorem node8_124 : children 8 ([I,J,I,C,A,C,D,B],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_125 : children 8 ([I,J,I,C,D,B,A,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,C,D,B,A,O,D],[I,O,O,C,B,O,O,A,O])] := by decide +kernel
theorem node8_126 : children 8 ([I,J,I,C,D,B,A,O],[I,O,O,C,B,O,O,C]) = [] := by decide +kernel
theorem node8_127 : children 8 ([I,J,I,C,D,B,A,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,C,D,B,A,O,D],[I,O,O,C,B,O,O,D,O])] := by decide +kernel
theorem node8_128 : children 8 ([I,J,I,C,D,C,A,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,C,D,C,A,O,O],[I,O,O,C,B,O,O,A,D])] := by decide +kernel
theorem node8_129 : children 8 ([I,J,I,C,D,C,A,O],[I,O,O,C,B,O,O,C]) = [([I,J,I,C,D,C,A,O,D],[I,O,O,C,B,O,O,C,O])] := by decide +kernel
theorem node8_130 : children 8 ([I,J,I,C,D,C,A,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,C,D,C,A,O,O],[I,O,O,C,B,O,O,D,A])] := by decide +kernel
theorem node8_131 : children 8 ([I,J,I,C,D,C,A,B],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_132 : children 8 ([I,J,I,C,D,C,D,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,C,D,C,D,O,O],[I,O,O,C,B,O,O,A,D])] := by decide +kernel
theorem node8_133 : children 8 ([I,J,I,C,D,C,D,O],[I,O,O,C,B,O,O,C]) = [([I,J,I,C,D,C,D,O,A],[I,O,O,C,B,O,O,C,O]),([I,J,I,C,D,C,D,O,D],[I,O,O,C,B,O,O,C,O])] := by decide +kernel
theorem node8_134 : children 8 ([I,J,I,C,D,C,D,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,C,D,C,D,O,O],[I,O,O,C,B,O,O,D,A])] := by decide +kernel
theorem node8_135 : children 8 ([I,J,I,C,D,C,D,B],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_136 : children 8 ([I,J,I,C,D,C,D,C],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_137 : children 8 ([I,J,I,J,I,J,A,J],[I,O,O,J,O,O,A,O]) = [] := by decide +kernel
theorem node8_138 : children 8 ([I,J,I,J,I,J,A,J],[I,O,O,J,O,O,D,O]) = [] := by decide +kernel
theorem node8_139 : children 8 ([I,J,I,J,I,J,D,J],[I,O,O,J,O,O,A,O]) = [] := by decide +kernel
#print axioms node8_112
end Atlas
