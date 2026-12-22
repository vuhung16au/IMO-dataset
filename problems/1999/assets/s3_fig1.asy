\begin{asy}
size(11cm);

path aura = (1,0)--(2,0)--(2,1)--(3,1)--(3,3)--(2,3)--(2,4)--(1,4)--(1,3)--(0,3)--(0,1)--(1,1)--cycle;
picture aura_up(pen fill) {
  picture pic = new picture;
  fill(pic, aura, fill);
  draw(pic, (1,1)--(2,1), lightgray );
  draw(pic, (1,3)--(2,3), lightgray );
  draw(pic, (0,2)--(3,2), lightgray );
  draw(pic, (1,1)--(1,3), lightgray );
  draw(pic, (2,1)--(2,3), lightgray );
  draw(pic, aura, blue+1.25);
  return pic;
}

picture aura_right(pen fill) {
  return shift(0,3) * rotate(-90) * aura_up(fill);
}

add(shift(-1,-1)*aura_up(palegreen));
add(shift(-1,3)*aura_up(palegreen));
add(shift(-1,7)*aura_up(palegreen));
add(shift(1,1)*aura_up(palegreen));
add(shift(1,5)*aura_up(palegreen));
add(shift(3,3)*aura_up(palegreen));
add(shift(6,3)*aura_up(palegreen));
add(shift(8,1)*aura_up(palegreen));
add(shift(8,5)*aura_up(palegreen));
add(shift(10,-1)*aura_up(palegreen));
add(shift(10,3)*aura_up(palegreen));
add(shift(10,7)*aura_up(palegreen));

add(shift(4,6)*aura_right(palered));
add(shift(2,8)*aura_right(palered));
add(shift(6,8)*aura_right(palered));
/*
add(shift(0,10)*aura_right(palered));
add(shift(4,10)*aura_right(palered));
add(shift(8,10)*aura_right(palered));
*/
add(shift(4,1)*aura_right(palered));
add(shift(2,-1)*aura_right(palered));
add(shift(6,-1)*aura_right(palered));
add(shift(0,-3)*aura_right(palered));
add(shift(4,-3)*aura_right(palered));
add(shift(8,-3)*aura_right(palered));

draw(shift(0,-2)*scale(12)*unitsquare, black+2);

path cell = shift(16,-2)*unitsquare;
for (int i = 0; i <= 11; ++i) {
for (int j = 0; j <= 11; ++j) {
  if (max(abs(i-5.5), abs(j-5.5)) == 5.5)
    filldraw(shift(i,j)*cell, paleblue, gray);
  else if (max(abs(i-5.5), abs(j-5.5)) == 3.5)
    filldraw(shift(i,j)*cell, paleblue, gray);
  else if (max(abs(i-5.5), abs(j-5.5)) == 1.5)
    filldraw(shift(i,j)*cell, paleblue, gray);
  else draw(shift(i,j)*cell, gray);
}
}
\end{asy}
