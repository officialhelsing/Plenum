import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node8_84 : children 8 ([I,J,I,C,A,C,A,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,C,A,C,A,O,O],[I,O,O,B,C,O,O,D,A])] := by decide +kernel
theorem node8_85 : children 8 ([I,J,I,C,A,C,A,B],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_86 : children 8 ([I,J,I,C,A,C,A,C],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_87 : children 8 ([I,J,I,C,A,C,D,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,C,A,C,D,O,O],[I,O,O,B,C,O,O,A,D])] := by decide +kernel
theorem node8_88 : children 8 ([I,J,I,C,A,C,D,O],[I,O,O,B,C,O,O,B]) = [([I,J,I,C,A,C,D,O,A],[I,O,O,B,C,O,O,B,O])] := by decide +kernel
theorem node8_89 : children 8 ([I,J,I,C,A,C,D,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,C,A,C,D,O,O],[I,O,O,B,C,O,O,D,A])] := by decide +kernel
theorem node8_90 : children 8 ([I,J,I,C,A,C,D,B],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_91 : children 8 ([I,J,I,C,D,B,A,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,C,D,B,A,O,D],[I,O,O,B,C,O,O,A,O])] := by decide +kernel
theorem node8_92 : children 8 ([I,J,I,C,D,B,A,O],[I,O,O,B,C,O,O,B]) = [] := by decide +kernel
theorem node8_93 : children 8 ([I,J,I,C,D,B,A,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,C,D,B,A,O,D],[I,O,O,B,C,O,O,D,O])] := by decide +kernel
theorem node8_94 : children 8 ([I,J,I,C,D,C,A,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,C,D,C,A,O,O],[I,O,O,B,C,O,O,A,D])] := by decide +kernel
theorem node8_95 : children 8 ([I,J,I,C,D,C,A,O],[I,O,O,B,C,O,O,B]) = [([I,J,I,C,D,C,A,O,D],[I,O,O,B,C,O,O,B,O])] := by decide +kernel
theorem node8_96 : children 8 ([I,J,I,C,D,C,A,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,C,D,C,A,O,O],[I,O,O,B,C,O,O,D,A])] := by decide +kernel
theorem node8_97 : children 8 ([I,J,I,C,D,C,A,B],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_98 : children 8 ([I,J,I,C,D,C,D,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,C,D,C,D,O,O],[I,O,O,B,C,O,O,A,D])] := by decide +kernel
theorem node8_99 : children 8 ([I,J,I,C,D,C,D,O],[I,O,O,B,C,O,O,B]) = [([I,J,I,C,D,C,D,O,A],[I,O,O,B,C,O,O,B,O]),([I,J,I,C,D,C,D,O,D],[I,O,O,B,C,O,O,B,O])] := by decide +kernel
theorem node8_100 : children 8 ([I,J,I,C,D,C,D,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,C,D,C,D,O,O],[I,O,O,B,C,O,O,D,A])] := by decide +kernel
theorem node8_101 : children 8 ([I,J,I,C,D,C,D,B],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_102 : children 8 ([I,J,I,C,D,C,D,C],[I,O,O,B,C,O,O,I]) = [] := by decide +kernel
theorem node8_103 : children 8 ([I,J,I,C,O,B,I,O],[I,O,O,C,O,O,O,O]) = [([I,J,I,C,O,B,I,O,O],[I,O,O,C,O,O,O,O,I]),([I,J,I,C,O,B,I,O,O],[I,O,O,C,O,O,O,O,J])] := by decide +kernel
theorem node8_104 : children 8 ([I,J,I,C,O,B,I,C],[I,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node8_105 : children 8 ([I,J,I,C,O,B,I,C],[I,O,O,C,O,O,O,B]) = [([I,J,I,C,O,B,I,C,O],[I,O,O,C,O,O,O,B,O])] := by decide +kernel
theorem node8_106 : children 8 ([I,J,I,C,O,B,I,C],[I,O,O,C,O,O,O,C]) = [([I,J,I,C,O,B,I,C,O],[I,O,O,C,O,O,O,C,O])] := by decide +kernel
theorem node8_107 : children 8 ([I,J,I,C,O,B,I,C],[I,O,O,C,O,O,O,D]) = [] := by decide +kernel
theorem node8_108 : children 8 ([I,J,I,C,O,C,I,O],[I,O,O,C,O,O,O,O]) = [] := by decide +kernel
theorem node8_109 : children 8 ([I,J,I,C,O,C,I,B],[I,O,O,C,O,O,O,A]) = [] := by decide +kernel
theorem node8_110 : children 8 ([I,J,I,C,O,C,I,B],[I,O,O,C,O,O,O,B]) = [] := by decide +kernel
theorem node8_111 : children 8 ([I,J,I,C,O,C,I,B],[I,O,O,C,O,O,O,C]) = [([I,J,I,C,O,C,I,B,O],[I,O,O,C,O,O,O,C,I])] := by decide +kernel
#print axioms node8_84
end Atlas
