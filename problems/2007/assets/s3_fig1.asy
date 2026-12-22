\begin{asy}
size(10cm);
pair K1 = 2*dir(45);
pair K2 = 2*dir(135);
pair K3 = 2*dir(225);
pair K4 = 2*dir(315);

label("$A$", (0,2), dir(90), red);
label("$\alpha(A) = k$", (0,-2.5), dir(90), red);
label("$k$ red vertices", (0,-2.5), dir(-90), red);

pair K5 = (6,1);
pair K6 = (6,-1);

draw(K1--K5, palered);
draw(K2--K5, palered);
draw(K3--K5, palered);
draw(K4--K5, palered);

draw(K1--K6, palered);
draw(K2--K6, palered);
draw(K3--K6, palered);
draw(K4--K6, palered);

pair B1 = (4.8,1.3);
pair B2 = (3.7,0);
pair B3 = (4.8,-1.3);

pair C1 = (7.2,1.3);
pair C2 = (8.3,0);
pair C3 = (7.2,-1.3);

draw(K5--B1--K6, paleblue);
draw(K5--B2--K6, paleblue);
draw(K5--B3--K6, paleblue);
draw(B1--B2--B3--cycle, paleblue);
draw(K5--C1--K6, paleblue);
draw(K5--C2--K6, paleblue);
draw(K5--C3--K6, paleblue);
draw(C1--C2--C3--cycle, paleblue);

draw(K1--K2--K3--K4--cycle, red+1);
draw(K1--K3, red+1);
draw(K2--K4, red+1);
draw(K5--K6, red+1);

dot(K1, red);
dot(K2, red);
dot(K3, red);
dot(K4, red);
dot(K5, red);
dot(K6, red);
dot(B1, deepgreen);
dot(B2, deepgreen);
dot(B3, blue);
dot(C1, deepgreen);
dot(C2, deepgreen);
dot(C3, blue);
draw(circle(B3, 0.15), blue);
draw(circle(C3, 0.15), blue);

label("$B$", (6,2), dir(90), deepgreen);
label("$\alpha(B) = k+1$", (6,-2.5), dir(90), deepgreen);
label("$2r-k$ red vertices", (6,-2.5), dir(-90), deepgreen);

draw((3,2.8)--(3,-2.8), black+1.5);
\end{asy}
