import Atlas
namespace Atlas
open Tile
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem node10_54 : children 10 ([I,J,I,C,A,B,D,O,A,C],[I,O,O,B,C,O,O,D,O,A]) = [] := by decide +kernel
theorem node10_55 : children 10 ([I,J,I,C,A,C,A,O,A,O],[I,O,O,B,C,O,O,B,O,O]) = [([I,J,I,C,A,C,A,O,A,O,O],[I,O,O,B,C,O,O,B,O,O,O]),([I,J,I,C,A,C,A,O,A,O,A],[I,O,O,B,C,O,O,B,O,O,C]),([I,J,I,C,A,C,A,O,A,O,D],[I,O,O,B,C,O,O,B,O,O,C])] := by decide +kernel
theorem node10_56 : children 10 ([I,J,I,C,A,C,A,O,A,B],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_57 : children 10 ([I,J,I,C,A,C,A,O,A,C],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_58 : children 10 ([I,J,I,C,A,C,A,O,A,D],[I,O,O,B,C,O,O,B,O,C]) = [([I,J,I,C,A,C,A,O,A,D,O],[I,O,O,B,C,O,O,B,O,C,O])] := by decide +kernel
theorem node10_59 : children 10 ([I,J,I,C,A,C,A,O,D,O],[I,O,O,B,C,O,O,B,O,O]) = [([I,J,I,C,A,C,A,O,D,O,O],[I,O,O,B,C,O,O,B,O,O,O]),([I,J,I,C,A,C,A,O,D,O,A],[I,O,O,B,C,O,O,B,O,O,C])] := by decide +kernel
theorem node10_60 : children 10 ([I,J,I,C,A,C,A,O,D,B],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_61 : children 10 ([I,J,I,C,A,C,D,O,A,O],[I,O,O,B,C,O,O,B,O,O]) = [] := by decide +kernel
theorem node10_62 : children 10 ([I,J,I,C,A,C,D,O,A,B],[I,O,O,B,C,O,O,B,O,C]) = [([I,J,I,C,A,C,D,O,A,B,O],[I,O,O,B,C,O,O,B,O,C,O])] := by decide +kernel
theorem node10_63 : children 10 ([I,J,I,C,D,B,A,O,D,O],[I,O,O,B,C,O,O,A,O,O]) = [] := by decide +kernel
theorem node10_64 : children 10 ([I,J,I,C,D,B,A,O,D,C],[I,O,O,B,C,O,O,A,O,D]) = [] := by decide +kernel
theorem node10_65 : children 10 ([I,J,I,C,D,B,A,O,D,O],[I,O,O,B,C,O,O,D,O,O]) = [] := by decide +kernel
theorem node10_66 : children 10 ([I,J,I,C,D,B,A,O,D,C],[I,O,O,B,C,O,O,D,O,A]) = [] := by decide +kernel
theorem node10_67 : children 10 ([I,J,I,C,D,C,A,O,D,O],[I,O,O,B,C,O,O,B,O,O]) = [] := by decide +kernel
theorem node10_68 : children 10 ([I,J,I,C,D,C,A,O,D,B],[I,O,O,B,C,O,O,B,O,C]) = [([I,J,I,C,D,C,A,O,D,B,O],[I,O,O,B,C,O,O,B,O,C,O])] := by decide +kernel
theorem node10_69 : children 10 ([I,J,I,C,D,C,D,O,A,O],[I,O,O,B,C,O,O,B,O,O]) = [([I,J,I,C,D,C,D,O,A,O,O],[I,O,O,B,C,O,O,B,O,O,O]),([I,J,I,C,D,C,D,O,A,O,D],[I,O,O,B,C,O,O,B,O,O,C])] := by decide +kernel
theorem node10_70 : children 10 ([I,J,I,C,D,C,D,O,A,B],[I,O,O,B,C,O,O,B,O,C]) = [] := by decide +kernel
theorem node10_71 : children 10 ([I,J,I,C,D,C,D,O,D,O],[I,O,O,B,C,O,O,B,O,O]) = [([I,J,I,C,D,C,D,O,D,O,O],[I,O,O,B,C,O,O,B,O,O,O]),([I,J,I,C,D,C,D,O,D,O,A],[I,O,O,B,C,O,O,B,O,O,C]),([I,J,I,C,D,C,D,O,D,O,D],[I,O,O,B,C,O,O,B,O,O,C])] := by decide +kernel
#print axioms node10_54
end Atlas
