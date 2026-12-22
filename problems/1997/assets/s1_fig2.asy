\begin{asy}
  size(8cm);
  fill( (0,4)--(5,0)--(5,4)--cycle, palered );
  draw(box( (0,0), (5,4) ), black);
  fill( (0,3)--(1,3)--(1,3.2)--(0,4)--cycle, gray);
  fill( (1,2)--(2,2)--(2,2.4)--(1.25,3)--(1,3)--cycle, gray);
  fill( (2,1)--(3,1)--(3,1.6)--(2.50,2)--(2,2)--cycle, gray);
  fill( (3,0)--(4,0)--(4,0.8)--(3.75,1)--(3,1)--cycle, gray);
  fill(shift(1,0)*unitsquare, gray);
  fill(shift(0,1)*unitsquare, gray);
  for (int i=1; i<4; ++i) {
    draw((0,i)--(5,i), gray);
  }
  for (int i=1; i<5; ++i) {
    draw((i,0)--(i,4), gray);
  }
  draw((0,4)--(5,0)--(0,0)--cycle, blue+2);
\end{asy}
