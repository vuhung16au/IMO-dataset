\begin{asy}
usepackage("amssymb");
unitsize(0.65cm);
pen gr = gray+linetype("4 2");
int n = 6;
dotfactor *= 2;

picture pic1, pic2, pic3;
picture[] pics = {pic1, pic2, pic3};

for (int j=0; j<3; ++j) {
  for (int i=0; i<=n-1; ++i) {
    draw(pics[j], (0,i)--(n,i), gr);
  }
  for (int i=0; i<=n; ++i) {
    draw(pics[j], (i,0)--(i,n-1), gr);
  }
  draw(pics[j], box((0,-1), (n,0)), black);
  draw(pics[j], box((0,n-1), (n,n)), black);
  draw(pics[j], box((0,-1), (n,n)), black);
  label(pics[j], "Starting row", (n/2,n-0.5));
  label(pics[j], "Goal row", (n/2,-0.5));
}

label(pic1, "$M_1$", (0.5,4.5), red);
dot(pic1, (1.5,4.5), deepgreen);
draw(pic1, (1.5,4.5)--(2.5,4.5)--(2.5,3.5)--(3.5,3.5)--(3.5,2.5)
  --(4.5,2.5)--(4.5,1.5)--(5.5,1.5)--(5.5,0.2), deepgreen+1.2, EndArrow(TeXHead));

label(pic2, "$M_1$", (0.5,4.5), red);
label(pic2, "$M_2$", (4.5,2.5), red);
dot(pic2, (1.5,4.5), deepgreen);
draw(pic2, (3.5,2.5)--(4.5,2.5)--(4.5,1.5)--(5.5,1.5)--(5.5,0.2), deepgreen+dashed);
draw(pic2, (1.5,4.5)--(2.5,4.5)--(2.5,3.5)--(3.5,3.5)--(3.5,2.5)--(0.5,2.5)--(0.5,0.2),
  purple+1.5, EndArrow(TeXHead));

label(pic3, "$M_1$", (0.5,4.5), red);
label(pic3, "$M_2$", (4.5,1.5), red);
dot(pic3, (1.5,4.5), deepgreen);
draw(pic3, (3.5,2.5)--(4.5,2.5)--(4.5,1.5)--(5.5,1.5)--(5.5,0.2), deepgreen+dashed);
draw(pic3, (1.5,4.5)--(2.5,4.5)--(2.5,3.5)--(3.5,3.5)--(3.5,1.5)--(0.5,1.5)--(0.5,0.2),
  purple+1.5, EndArrow(TeXHead));

add(pic1);
add(shift(7,0)*pic2);
add(shift(14,0)*pic3);
\end{asy}
