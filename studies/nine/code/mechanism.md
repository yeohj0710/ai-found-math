# A flexible optimum with 26 fixed tangencies

Label disks from zero as in proof.md. We now know the mirror symmetry across y=x. There are only two free inputs before the last contact is imposed. Let a be radius 2 and b radius 3. Put

    k = 1+√2
    p = a(√(1+k)−1)²
    q = (√(1−√2 a)−√a)²
    x = q+2√(qb)
    r = (√(1−x+b)−√b)²
    v = 1−(1+1/√2)r.

The wall disks have the following centers and radii, completed by reflection for disks 4,7,8.

    0   (p,p)         p
    1   (q,1−q)       q
    2   (a,ka)        a
    3   (x,1−b)       b
    6   (1−r,1−r)     r

Disks 2 and 4 touch on the diagonal. Two disks of radii s,t tangent to the same wall touch each other when the separation along that wall is 2√(st). Applying this to the four consecutive pairs 0,2 then 2,1 then 1,3 then 3,6 gives the expressions above. The positive square roots are selected by the proved center order. For the continuous path, all radicands and radii remain positive, and the order along the wall follows from the formulas (in particular √(1−√2 a)>√a over the range used).

Disk 5, of radius c, touches disk 6 and lies on the diagonal. Hence its two center coordinates are both l=v−c/√2. When imposing tangency to a disk (X,Y,R), the c² terms cancel exactly. Solving gives

    C(X,Y,R) = ((v−X)²+(v−Y)²−R²)/(√2(2v−X−Y)+2R).

Set c=C(a,ka,a). Only one scalar equation remains,

    F(a,b) = c−C(x,1−b,b) = 0.

The product is P=p q² a² b² c r. The optimum lies in the interior of the interval considered below. Its two parameters satisfy F=0 and F_b P_a−F_a P_b=0. reconstruct.py starts from .20 and .15 and solves these two equations numerically. All 28 outputs agree to 210 decimal places with the independently certified coordinates, radii and product. This numerical coincidence is a cross-check. The certified precision comes from the exact residual bound in check.py.

## The entire motion, including points between samples

flex.py verifies the range .190≤a≤.212 with outward-rounded fixed-point intervals at scale 10¹⁷. Each entry of intervals.txt stores the endpoints of an a interval and a certified b bracket as integers on that scale. The algorithm bisects until checks succeed for the entire rectangle, with no discarded parameter intervals. The brackets need not locate all roots of F elsewhere.

On each accepted rectangle, the lower and upper b endpoints have strictly opposite signs of F for every a, and F_b>0 throughout. Thus each a has one solution within its bracket. At each shared endpoint the intersection of the two b brackets has both signs, so adjacent branches join. The implicit function theorem makes the path smooth. The interval containing the independently certified optimum contains its b coordinate strictly inside the bracket. All denominators exclude zero, radii stay positive, and all inequalities outside the 26 specified contacts stay strict. The formulas above enforce the remaining equalities. There are no contact changes.

Write G=log P. The six-component arithmetic in flex.py propagates the value, both first derivatives and the three distinct second derivatives. For log only the derivative components are needed, so its unused value is set to zero. With s=−F_a/F_b and D(H)=H_aa+2sH_ab+s²H_bb, along the path

    d²G/da² = D(G) − G_b D(F)/F_b < −48.

The last bound is checked over all 2,048 rectangles. It is a global statement along this specific continuous motion. In particular, with a* the optimum on this path,

    P(a)/P(a*) ≤ exp(−24(a−a*)²).

This follows by integrating twice from the interior optimum. The path is a strict example of why a complete contact diagram, even with symmetry imposed, does not pin down the optimal radii. It also lets the interactive page move all nine disks while preserving every contact instead of interpolating the coordinates of a few snapshots.
