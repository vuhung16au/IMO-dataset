\begin{asy}
/*
    Converted from GeoGebra by User:Azjps using Evan's magic cleaner
    https://github.com/vEnhance/dotfiles/blob/main/py-scripts/export-ggb-clean-asy.py
*/
pair C = (0.5,0.);
pair B = (-4.5,0.);
pair A = (-3.54989,4.84867);
pair M = (-2.,-1.19129);
pair S = (-2.,5.24638);
pair X = (-3.07373,2.99308);
pair E = (-3.54989,-0.79358);
pair D = (-3.54989,1.99384);
pair L = (-6.88710,1.99384);
pair P = (-4.96929,3.27021);
pair Q = (1.20076,2.36814);
pair F = (-0.45010,-0.79358);

size(9cm);
pen qqffff = rgb(0.,1.,1.);
pen yqqqqq = rgb(0.50196,0.,0.);
pen zzttqq = rgb(0.6,0.2,0.);
pen ffxfqq = rgb(1.,0.49803,0.);
pen qqwuqq = rgb(0.,0.39215,0.);
draw(A--B--C--cycle, linewidth(0.6) + zzttqq);
draw(A--M, linewidth(0.6) + qqffff);
draw(B--S, linewidth(0.6) + qqffff);
draw(circle((-2.,2.02754), 3.21884), linewidth(0.6) + yqqqqq);
draw(A--B, linewidth(0.6) + zzttqq);
draw(B--C, linewidth(0.6) + zzttqq);
draw(C--A, linewidth(0.6) + zzttqq);
draw(circle((-5.21849,1.56567), 1.72266), linewidth(0.6) + ffxfqq);
draw(A--E, linewidth(0.6) + yqqqqq);
draw(D--L, linewidth(0.6) + qqwuqq);
draw(P--Q, linewidth(0.6) + ffxfqq);
draw(L--E, linewidth(0.6) + ffxfqq);
draw(E--Q, linewidth(0.6) + qqwuqq);
draw(E--F, linewidth(0.6) + yqqqqq);
draw(S--M, linewidth(0.6) + yqqqqq);
draw(A--F, linewidth(0.6));
draw(P--F, dashed);
draw(S--L, dashed);

dot("$C$", C, dir((2.343, -22.443)));
dot("$B$", B, dir((-19.721, -25.483)));
dot("$A$", A, dir((-11.383, 10.955)));
dot("$M$", M, dir((-8.308, -21.862)));
dot("$S$", S, dir((3.090, 6.140)));
dot("$X$", X, dir((3.315, 5.773)));
dot("$E$", E, dir((-12.903, -21.357)));
dot("$D$", D, dir(20));
dot("$L$", L, dir((-24.946, -1.451)));
dot("$P$", P, dir((-12.308, 13.017)));
dot("$Q$", Q, dir(20));
dot("$F$", F, dir((1.604, -19.837)));
\end{asy}
