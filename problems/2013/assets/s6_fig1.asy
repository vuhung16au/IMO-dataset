\begin{asy}
size(9cm);

pair g(int n) { return dir(90 + 60*n); }

picture ring(int a, int b, int c, int d, int e, real r) {
  picture pic = new picture;
  draw(pic, unitcircle);
  draw(pic, dir(90)--dir(r), dotted+blue);
  draw(pic, g(a)--g(e), dotted+blue);
  draw(pic, g(b)--g(d), dotted+blue);
  dot(pic, "$0$", dir(90), dir(90));
  dot(pic, "$1$", g(a), g(a));
  dot(pic, "$2$", g(b), g(b));
  dot(pic, "$3$", g(c), g(c));
  dot(pic, "$4$", g(d), g(d));
  dot(pic, "$5$", g(e), g(e));
  dot(pic, "$6$", dir(r), dir(r), red);
  return pic;
}

add(shift(3,6)*ring(2,4,5,1,3,0));
add(shift(0,6)*ring(3,1,4,2,5,240));
add(shift(3,3)*ring(4,2,5,3,1,0));
add(shift(0,3)*ring(2,3,4,5,1,240));
add(shift(3,0)*ring(1,2,3,4,5,50));
add(shift(0,0)*ring(1,2,3,4,5,130));
\end{asy}
