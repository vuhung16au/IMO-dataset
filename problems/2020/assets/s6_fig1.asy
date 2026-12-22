\begin{asy}
size(10cm);
pair A = (-2,0);
pair B = (5,0);

pen auxpen = brown+linetype("4 2");
pair X = (0, 24^0.5);
pair Y = (0, -24^0.5);

pair[] S = {
  (-1.3, 2.7),
  (-0.57, -2.61),
  (-0.21, 1.07),
  (0.33,-1.06),
  (0.83, 3.71),
  (1.57, -3.18),
  (2.14, 1.66),
  (2.72, 3.32),
  (3.37, -1.17),
  (3.97, 1.34),
  (4.37, -2.35),
};

fill(Y..A..X--cycle, paleyellow);
for (int i=0; i<S.length; ++i) {
  draw(S[i]--(S[i].x,0), gray);
  dot(S[i], blue);
}
draw(A--B, blue+1.3);
draw(arc(B,abs(B-A), 110, 250), auxpen);
draw(arc(A,abs(B-A), -70, 70), auxpen);
draw(B--X--Y--cycle, auxpen);

dot("$A$", A, dir(180), blue);
dot("$B$", B, dir(0), blue);
dot("$X$", X, dir(90), auxpen);
dot("$Y$", Y, dir(270), auxpen);

draw((-1.9,-0.1)--(-1.9,-0.2)--(-0.1,-0.2)--(-0.1, -0.1));
label("$\frac12$", (-1, -0.2), dir(-90));

draw((2.14,-0.1)--(2.14,-0.2)--(2.72,-0.2)--(2.72,-0.1));
label("$< \delta$", (2.43, -0.2), dir(-90), fontsize(9pt));

label("$\mathcal T$", (-0.7,3), fontsize(14pt));
\end{asy}
