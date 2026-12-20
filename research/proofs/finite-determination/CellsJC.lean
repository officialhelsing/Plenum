import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node9_56 : children 9 ([I,J,I,C,A,C,A,O,O],[I,O,O,B,C,O,O,D,A]) = [] := by decide +kernel
theorem node9_57 : children 9 ([I,J,I,C,A,C,D,O,O],[I,O,O,B,C,O,O,A,D]) = [] := by decide +kernel
theorem node9_58 : children 9 ([I,J,I,C,A,C,D,O,A],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,C,A,C,D,O,A,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,C,A,C,D,O,A,B],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_59 : children 9 ([I,J,I,C,A,C,D,O,O],[I,O,O,B,C,O,O,D,A]) = [] := by decide +kernel
theorem node9_60 : children 9 ([I,J,I,C,D,B,A,O,D],[I,O,O,B,C,O,O,A,O]) = [([I,J,I,C,D,B,A,O,D,O],[I,O,O,B,C,O,O,A,O,O]),([I,J,I,C,D,B,A,O,D,C],[I,O,O,B,C,O,O,A,O,D])] := by decide +kernel
theorem node9_61 : children 9 ([I,J,I,C,D,B,A,O,D],[I,O,O,B,C,O,O,D,O]) = [([I,J,I,C,D,B,A,O,D,O],[I,O,O,B,C,O,O,D,O,O]),([I,J,I,C,D,B,A,O,D,C],[I,O,O,B,C,O,O,D,O,A])] := by decide +kernel
theorem node9_62 : children 9 ([I,J,I,C,D,C,A,O,O],[I,O,O,B,C,O,O,A,D]) = [] := by decide +kernel
theorem node9_63 : children 9 ([I,J,I,C,D,C,A,O,D],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,C,D,C,A,O,D,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,C,D,C,A,O,D,B],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_64 : children 9 ([I,J,I,C,D,C,A,O,O],[I,O,O,B,C,O,O,D,A]) = [] := by decide +kernel
theorem node9_65 : children 9 ([I,J,I,C,D,C,D,O,O],[I,O,O,B,C,O,O,A,D]) = [] := by decide +kernel
theorem node9_66 : children 9 ([I,J,I,C,D,C,D,O,A],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,C,D,C,D,O,A,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,C,D,C,D,O,A,B],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_67 : children 9 ([I,J,I,C,D,C,D,O,D],[I,O,O,B,C,O,O,B,O]) = [([I,J,I,C,D,C,D,O,D,O],[I,O,O,B,C,O,O,B,O,O]),([I,J,I,C,D,C,D,O,D,A],[I,O,O,B,C,O,O,B,O,C]),([I,J,I,C,D,C,D,O,D,B],[I,O,O,B,C,O,O,B,O,C]),([I,J,I,C,D,C,D,O,D,C],[I,O,O,B,C,O,O,B,O,C])] := by decide +kernel
theorem node9_68 : children 9 ([I,J,I,C,D,C,D,O,O],[I,O,O,B,C,O,O,D,A]) = [] := by decide +kernel
theorem node9_69 : children 9 ([I,J,I,C,O,B,I,O,O],[I,O,O,C,O,O,O,O,I]) = [] := by decide +kernel
theorem node9_70 : children 9 ([I,J,I,C,O,B,I,O,O],[I,O,O,C,O,O,O,O,J]) = [([I,J,I,C,O,B,I,O,O,B],[I,O,O,C,O,O,O,O,J,O])] := by decide +kernel
theorem node9_71 : children 9 ([I,J,I,C,O,B,I,C,O],[I,O,O,C,O,O,O,B,O]) = [] := by decide +kernel
theorem node9_72 : children 9 ([I,J,I,C,O,B,I,C,O],[I,O,O,C,O,O,O,C,O]) = [] := by decide +kernel
theorem node9_73 : children 9 ([I,J,I,C,O,C,I,B,O],[I,O,O,C,O,O,O,C,I]) = [] := by decide +kernel
theorem node9_74 : children 9 ([I,J,I,C,A,B,D,O,A],[I,O,O,C,B,O,O,A,O]) = [([I,J,I,C,A,B,D,O,A,O],[I,O,O,C,B,O,O,A,O,O]),([I,J,I,C,A,B,D,O,A,C],[I,O,O,C,B,O,O,A,O,D])] := by decide +kernel
theorem node9_75 : children 9 ([I,J,I,C,A,B,D,O,A],[I,O,O,C,B,O,O,D,O]) = [([I,J,I,C,A,B,D,O,A,O],[I,O,O,C,B,O,O,D,O,O]),([I,J,I,C,A,B,D,O,A,C],[I,O,O,C,B,O,O,D,O,A])] := by decide +kernel
theorem node9_76 : children 9 ([I,J,I,C,A,C,A,O,O],[I,O,O,C,B,O,O,A,D]) = [] := by decide +kernel
theorem node9_77 : children 9 ([I,J,I,C,A,C,A,O,A],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,C,A,C,A,O,A,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,C,A,C,A,O,A,B],[I,O,O,C,B,O,O,C,O,B]),([I,J,I,C,A,C,A,O,A,C],[I,O,O,C,B,O,O,C,O,B]),([I,J,I,C,A,C,A,O,A,D],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_78 : children 9 ([I,J,I,C,A,C,A,O,D],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,C,A,C,A,O,D,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,C,A,C,A,O,D,B],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_79 : children 9 ([I,J,I,C,A,C,A,O,O],[I,O,O,C,B,O,O,D,A]) = [] := by decide +kernel
theorem node9_80 : children 9 ([I,J,I,C,A,C,D,O,O],[I,O,O,C,B,O,O,A,D]) = [] := by decide +kernel
theorem node9_81 : children 9 ([I,J,I,C,A,C,D,O,A],[I,O,O,C,B,O,O,C,O]) = [([I,J,I,C,A,C,D,O,A,O],[I,O,O,C,B,O,O,C,O,O]),([I,J,I,C,A,C,D,O,A,B],[I,O,O,C,B,O,O,C,O,B])] := by decide +kernel
theorem node9_82 : children 9 ([I,J,I,C,A,C,D,O,O],[I,O,O,C,B,O,O,D,A]) = [] := by decide +kernel
theorem node9_83 : children 9 ([I,J,I,C,D,B,A,O,D],[I,O,O,C,B,O,O,A,O]) = [([I,J,I,C,D,B,A,O,D,O],[I,O,O,C,B,O,O,A,O,O]),([I,J,I,C,D,B,A,O,D,C],[I,O,O,C,B,O,O,A,O,D])] := by decide +kernel
#print axioms node9_56
end Atlas
