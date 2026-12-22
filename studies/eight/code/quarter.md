# III. The sharp nine-disk bound under quarter-turn symmetry

For nine disks invariant as a set under rotation by 90 degrees, a disk at the center is forced. Every other orbit has four members. Let c denote the central radius, r and s the two orbital radii. Use the square center as origin. Represent the two orbits by points in the sector of angles from −45° to 45°. Without loss for an upper bound, take them on opposite sides of the horizontal axis, say (x,y) and (u,−v), where 0≤y≤x and 0≤v≤u. Indeed if the two unsigned angles are A,B, the smallest angular separation between orbits is |A−B| for equal signs. Opposite signs give min(A+B,90°−A−B)≥|A−B|. Reflection of one orbit to achieve the latter preserves the wall, center and within-orbit constraints, and cannot decrease the minimum cross-orbit distance. For the equality case below one angle is zero.

Use the following necessary inequalities, with h=1/2.

    r≤h−x,    √2 r≤√(x²+y²),    r+c≤√(x²+y²),
    s≤h−u,    √2 s≤√(u²+v²),    s+c≤√(u²+v²),
    r+s≤√((x−u)²+(y+v)²),    r+s≤√((x−v)²+(y−u)²).

### Exact finite reduction

quarter.py subdivides the closed five-dimensional box [0,h]⁵ for x,y,u,v,c. Except for display, operations are on integers at scale 2²⁶. It orders x≥u by exchanging orbits and reflecting about the horizontal if necessary. All upper square roots are rounded upward by adding one to the floor. An interval difference has its largest absolute value at an endpoint. Write R,S for the resulting individual upper radius bounds, L for the upper bound on their sum, and C for the upper endpoint of c. With b=min(2R,2S,L), we have

    4rs ≤ min(4RS, b(2L−b)) = M.

Indeed the smaller radius is at most b/2≤L/2, and z(L−z) increases up to L/2. Discard only if M⁴ C < 4⁴/6⁹ or constraints exclude every positive packing. A second independent implementation nine.js does not order the orbits. It uses scale 2³⁴, a different split order, weaker inequalities, and 4rs≤min(4RS,L²).

For all boxes not excluded, exchange orbit labels if needed so the near-diagonal orbit is first. Both programs ensure that a product ≥6⁻⁹ forces

    .324≤x,y,u≤.343,   0≤v≤.010,   c≤53/300,
    .157<r,s≤.176.

For the last lower bounds they check that even replacing just one radius by .157 and maximizing the other factors from the box would be insufficient. The upper bounds follow from the walls. No unsplit cases remain. The two implementations visit 12,981 and 54,633 nodes respectively.

### Local bound

Put p=r−1/6, q=s−1/6, t=c−1/6. Let X=h−r−x, Y=h−r−y, U=h−s−u. They are nonnegative and at most .019. Use √(a²+b²)≤a+1.7b² for a≥.314, by squaring. The three choices of a are x−v, y+v and u. The cross-orbit inequalities and the second center inequality imply

    2p+q ≤ −X−v+1.7(q−p+U−Y)²
    2p+q ≤ −Y+v+1.7(q−p+U−X)²
    2q+t ≤ −U+1.7v².

Multiply these by 1.5, .5 and 1, respectively, and add. Since (q−p+U−Z)²≤2.5(p²+q²)+5(U²+Z²) for Z=X or Y, this gives

    4p+4q+t ≤ 8.5(p²+q²) −1.5X−.5Y−U−v +17(X²+Y²+U²)+1.7v².

The last seven terms have strictly negative sum unless X=Y=U=v=0. All radii lie in (0,.18]. Taylor's theorem for log about 1/6 gives

    log(6⁹r⁴s⁴c)/6 ≤ 4p+4q+t − (4p²+4q²+t²)/(12×.18²).

As 4/(12×.18²)>8.5 this is nonpositive and can vanish only for the regular grid. The grid attains equality, and the sign reduction introduces no further cases because v=0.

### Unrestricted example

nine.txt uses coordinates relative to the lower left of the unit square, with radius in the third column. Each is an exact rational decimal. Both programs check all walls, all 36 pairwise squared distances and the product using integers or fractions. Its product exceeds 1.008918×10⁻⁷ and is more than 1.0167 times the grid value. This proves the symmetry change without needing the unrestricted nine-disk maximum. The example came from a local numerical search and the radii were reduced before exact checking. It is consistent with the short numerical entry on the Math Magic page.
