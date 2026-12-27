import DirectedDecomposition.Main
import DirectedDecomposition.Undirected
-- the results and the axioms they use
#check @Decomp.netdecomp
#check @Decomp.netdecomp_sharp
#check @Decomp.girth_upper
#check @Decomp.girth_lower
#print axioms Decomp.netdecomp
#print axioms Decomp.netdecomp_sharp
#print axioms Decomp.girth_upper
#print axioms Decomp.girth_lower
#check @Decomp.undirected
#check @Decomp.undirected_local
#print axioms Decomp.undirected
