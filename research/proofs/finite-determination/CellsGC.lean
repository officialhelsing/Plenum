import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node6_56 : children 6 ([I,J,I,C,D,O],[I,O,O,B,A,D]) = [] := by decide +kernel
theorem node6_57 : children 6 ([I,J,I,C,D,B],[I,O,O,B,C,O]) = [([I,J,I,C,D,B,A],[I,O,O,B,C,O,O])] := by decide +kernel
theorem node6_58 : children 6 ([I,J,I,C,D,C],[I,O,O,B,C,O]) = [([I,J,I,C,D,C,A],[I,O,O,B,C,O,O]),([I,J,I,C,D,C,D],[I,O,O,B,C,O,O])] := by decide +kernel
theorem node6_59 : children 6 ([I,J,I,C,D,O],[I,O,O,B,D,A]) = [] := by decide +kernel
theorem node6_60 : children 6 ([I,J,I,C,D,O],[I,O,O,B,D,C]) = [] := by decide +kernel
theorem node6_61 : children 6 ([I,J,I,C,O,B],[I,O,O,C,O,O]) = [([I,J,I,C,O,B,I],[I,O,O,C,O,O,O])] := by decide +kernel
theorem node6_62 : children 6 ([I,J,I,C,O,C],[I,O,O,C,O,O]) = [([I,J,I,C,O,C,I],[I,O,O,C,O,O,O])] := by decide +kernel
theorem node6_63 : children 6 ([I,J,I,C,O,J],[I,O,O,C,O,A]) = [] := by decide +kernel
theorem node6_64 : children 6 ([I,J,I,C,O,J],[I,O,O,C,O,B]) = [] := by decide +kernel
theorem node6_65 : children 6 ([I,J,I,C,O,J],[I,O,O,C,O,D]) = [] := by decide +kernel
theorem node6_66 : children 6 ([I,J,I,C,A,O],[I,O,O,C,A,B]) = [] := by decide +kernel
theorem node6_67 : children 6 ([I,J,I,C,A,O],[I,O,O,C,A,D]) = [] := by decide +kernel
theorem node6_68 : children 6 ([I,J,I,C,A,B],[I,O,O,C,B,O]) = [([I,J,I,C,A,B,D],[I,O,O,C,B,O,O])] := by decide +kernel
theorem node6_69 : children 6 ([I,J,I,C,A,C],[I,O,O,C,B,O]) = [([I,J,I,C,A,C,A],[I,O,O,C,B,O,O]),([I,J,I,C,A,C,D],[I,O,O,C,B,O,O])] := by decide +kernel
theorem node6_70 : children 6 ([I,J,I,C,A,O],[I,O,O,C,D,A]) = [] := by decide +kernel
theorem node6_71 : children 6 ([I,J,I,C,A,O],[I,O,O,C,D,B]) = [] := by decide +kernel
theorem node6_72 : children 6 ([I,J,I,C,D,O],[I,O,O,C,A,B]) = [] := by decide +kernel
theorem node6_73 : children 6 ([I,J,I,C,D,O],[I,O,O,C,A,D]) = [] := by decide +kernel
theorem node6_74 : children 6 ([I,J,I,C,D,B],[I,O,O,C,B,O]) = [([I,J,I,C,D,B,A],[I,O,O,C,B,O,O])] := by decide +kernel
theorem node6_75 : children 6 ([I,J,I,C,D,C],[I,O,O,C,B,O]) = [([I,J,I,C,D,C,A],[I,O,O,C,B,O,O]),([I,J,I,C,D,C,D],[I,O,O,C,B,O,O])] := by decide +kernel
theorem node6_76 : children 6 ([I,J,I,C,D,O],[I,O,O,C,D,A]) = [] := by decide +kernel
theorem node6_77 : children 6 ([I,J,I,C,D,O],[I,O,O,C,D,B]) = [] := by decide +kernel
theorem node6_78 : children 6 ([I,J,I,C,O,B],[I,O,O,D,J,O]) = [] := by decide +kernel
theorem node6_79 : children 6 ([I,J,I,C,O,C],[I,O,O,D,J,O]) = [] := by decide +kernel
theorem node6_80 : children 6 ([I,J,I,C,O,J],[I,O,O,D,J,A]) = [] := by decide +kernel
theorem node6_81 : children 6 ([I,J,I,J,I,J],[I,O,O,J,O,O]) = [([I,J,I,J,I,J,O],[I,O,O,J,O,O,O]),([I,J,I,J,I,J,A],[I,O,O,J,O,O,A]),([I,J,I,J,I,J,A],[I,O,O,J,O,O,D]),([I,J,I,J,I,J,D],[I,O,O,J,O,O,A]),([I,J,I,J,I,J,D],[I,O,O,J,O,O,D]),([I,J,I,J,I,J,I],[I,O,O,J,O,O,I])] := by decide +kernel
#print axioms node6_56
end Atlas
