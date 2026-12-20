import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node8_56 : children 8 ([I,J,I,B,A,C,D,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,B,A,C,D,O,A],[I,O,O,C,B,O,O,D,O])] := by decide +kernel
theorem node8_57 : children 8 ([I,J,I,B,D,B,A,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,B,D,B,A,O,O],[I,O,O,C,B,O,O,A,D])] := by decide +kernel
theorem node8_58 : children 8 ([I,J,I,B,D,B,A,O],[I,O,O,C,B,O,O,C]) = [([I,J,I,B,D,B,A,O,D],[I,O,O,C,B,O,O,C,O])] := by decide +kernel
theorem node8_59 : children 8 ([I,J,I,B,D,B,A,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,B,D,B,A,O,O],[I,O,O,C,B,O,O,D,A])] := by decide +kernel
theorem node8_60 : children 8 ([I,J,I,B,D,B,A,C],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_61 : children 8 ([I,J,I,B,D,B,D,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,B,D,B,D,O,O],[I,O,O,C,B,O,O,A,D])] := by decide +kernel
theorem node8_62 : children 8 ([I,J,I,B,D,B,D,O],[I,O,O,C,B,O,O,C]) = [([I,J,I,B,D,B,D,O,A],[I,O,O,C,B,O,O,C,O]),([I,J,I,B,D,B,D,O,D],[I,O,O,C,B,O,O,C,O])] := by decide +kernel
theorem node8_63 : children 8 ([I,J,I,B,D,B,D,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,B,D,B,D,O,O],[I,O,O,C,B,O,O,D,A])] := by decide +kernel
theorem node8_64 : children 8 ([I,J,I,B,D,B,D,B],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_65 : children 8 ([I,J,I,B,D,B,D,C],[I,O,O,C,B,O,O,I]) = [] := by decide +kernel
theorem node8_66 : children 8 ([I,J,I,B,D,C,A,O],[I,O,O,C,B,O,O,A]) = [([I,J,I,B,D,C,A,O,D],[I,O,O,C,B,O,O,A,O])] := by decide +kernel
theorem node8_67 : children 8 ([I,J,I,B,D,C,A,O],[I,O,O,C,B,O,O,C]) = [] := by decide +kernel
theorem node8_68 : children 8 ([I,J,I,B,D,C,A,O],[I,O,O,C,B,O,O,D]) = [([I,J,I,B,D,C,A,O,D],[I,O,O,C,B,O,O,D,O])] := by decide +kernel
theorem node8_69 : children 8 ([I,J,I,C,O,B,I,O],[I,O,O,B,O,O,O,O]) = [([I,J,I,C,O,B,I,O,O],[I,O,O,B,O,O,O,O,I]),([I,J,I,C,O,B,I,O,O],[I,O,O,B,O,O,O,O,J])] := by decide +kernel
theorem node8_70 : children 8 ([I,J,I,C,O,B,I,C],[I,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node8_71 : children 8 ([I,J,I,C,O,B,I,C],[I,O,O,B,O,O,O,B]) = [([I,J,I,C,O,B,I,C,O],[I,O,O,B,O,O,O,B,O])] := by decide +kernel
theorem node8_72 : children 8 ([I,J,I,C,O,B,I,C],[I,O,O,B,O,O,O,C]) = [([I,J,I,C,O,B,I,C,O],[I,O,O,B,O,O,O,C,O])] := by decide +kernel
theorem node8_73 : children 8 ([I,J,I,C,O,B,I,C],[I,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node8_74 : children 8 ([I,J,I,C,O,C,I,O],[I,O,O,B,O,O,O,O]) = [] := by decide +kernel
theorem node8_75 : children 8 ([I,J,I,C,O,C,I,B],[I,O,O,B,O,O,O,A]) = [] := by decide +kernel
theorem node8_76 : children 8 ([I,J,I,C,O,C,I,B],[I,O,O,B,O,O,O,B]) = [([I,J,I,C,O,C,I,B,O],[I,O,O,B,O,O,O,B,I])] := by decide +kernel
theorem node8_77 : children 8 ([I,J,I,C,O,C,I,B],[I,O,O,B,O,O,O,C]) = [] := by decide +kernel
theorem node8_78 : children 8 ([I,J,I,C,O,C,I,B],[I,O,O,B,O,O,O,D]) = [] := by decide +kernel
theorem node8_79 : children 8 ([I,J,I,C,A,B,D,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,C,A,B,D,O,A],[I,O,O,B,C,O,O,A,O])] := by decide +kernel
theorem node8_80 : children 8 ([I,J,I,C,A,B,D,O],[I,O,O,B,C,O,O,B]) = [] := by decide +kernel
theorem node8_81 : children 8 ([I,J,I,C,A,B,D,O],[I,O,O,B,C,O,O,D]) = [([I,J,I,C,A,B,D,O,A],[I,O,O,B,C,O,O,D,O])] := by decide +kernel
theorem node8_82 : children 8 ([I,J,I,C,A,C,A,O],[I,O,O,B,C,O,O,A]) = [([I,J,I,C,A,C,A,O,O],[I,O,O,B,C,O,O,A,D])] := by decide +kernel
theorem node8_83 : children 8 ([I,J,I,C,A,C,A,O],[I,O,O,B,C,O,O,B]) = [([I,J,I,C,A,C,A,O,A],[I,O,O,B,C,O,O,B,O]),([I,J,I,C,A,C,A,O,D],[I,O,O,B,C,O,O,B,O])] := by decide +kernel
#print axioms node8_56
end Atlas
