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
  pair P = (-4.96929,3.27021);
  pair Q = (1.20076,2.36814);
  pair K = (10.67519,1.99384);
  pair F = (-0.45010,-0.79358);
  pair Y = (-2.59758,1.13749);

  import graph;
  size(9cm);
  pen qqffff = rgb(0.,1.,1.);
  pen yqqqqq = rgb(0.50196,0.,0.);
  pen zzttqq = rgb(0.6,0.2,0.);
  pen ffxfqq = rgb(1.,0.49803,0.);
  pen qqwuqq = rgb(0.,0.39215,0.);
  pen ffqqff = rgb(1.,0.,1.);
  draw(circle((-2.,2.02754), 3.21884), linewidth(0.6) + yqqqqq);
  draw(A--E, linewidth(0.6) + yqqqqq);
  draw(E--F, linewidth(0.6) + yqqqqq);
  draw(S--M, linewidth(0.6) + yqqqqq);
  draw(A--F, linewidth(0.6));

  draw(A--M, blue);
  draw(S--D, blue);
  draw(D--F, red);
  draw(D--P, gray+dotted);
  draw(P--Q, gray+dotted);

  /*
  draw(A--M, linewidth(0.6) + qqffff);
  draw(B--S, linewidth(0.6) + qqffff);
  draw(P--F, linewidth(0.6) + ffqqff);
  draw(P--Q, linewidth(0.6) + ffxfqq);
  */

  dot("$A$", A, dir((-10.485, 9.780)));
  dot("$M$", M, dir((-7.272, -19.720)));
  dot("$S$", S, dir((3.090, 5.242)));
  dot("$X$", X, dir(310));
  dot("$E$", E, dir((-11.866, -19.423)));
  dot("$D$", D, dir(20));
  dot("$P$", P, dir((-16.384, -0.247)));
  dot("$F$", F, dir((1.466, -18.041)));
  dot("$Y$", Y, dir((2.746, 5.774)));
  dot(extension(A,F,B,S));
  \end{asy}
