From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition close x y := 0<=y /\ 999*y<=1000*x<=1001*y.
Lemma abs_top n : n<=Z.abs n. Proof. destruct n;cbn;lia. Qed.
Lemma cubic x a b c d :
 1024<=x -> 0<=a -> 1000*(Z.abs b+Z.abs c+Z.abs d)<=1024*a ->
 close (a*x^3+b*x^2+c*x+d) (a*x^3).
Proof.
 intros X A H.
 assert (G:0<=x^2) by (apply Z.pow_nonneg;lia).
 assert (L:0<=x^3) by (apply Z.pow_nonneg;lia).
 split;[apply Z.mul_nonneg_nonneg;assumption|].
 assert (U: (Z.abs b+Z.abs c+Z.abs d)*1000*x^2<=a*x^3).
 { replace (a*x^3) with (x*a*x^2) by ring.
   apply Z.mul_le_mono_nonneg_r;[exact G|nia]. }
 pose proof (Z.abs_nonneg b). pose proof (Z.abs_nonneg c). pose proof (Z.abs_nonneg d).
 pose proof (abs_top b). pose proof (abs_top c). pose proof (abs_top d).
 pose proof (abs_top (-b)) as B. rewrite Z.abs_opp in B.
 pose proof (abs_top (-c)) as C. rewrite Z.abs_opp in C.
 pose proof (abs_top (-d)) as D. rewrite Z.abs_opp in D.
 assert (V:x<=x^2) by (clear - L X;nia).
 assert (R:Z.abs c*x<=Z.abs c*x^2) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (S:Z.abs d<=Z.abs d*x^2) by (clear - D G H5 L V X;nia).
 replace ((Z.abs b+Z.abs c+Z.abs d)*1000*x^2) with
   (1000*(Z.abs b*x^2+Z.abs c*x^2+Z.abs d*x^2)) in U by ring.
 nia.
Qed.
Definition magC := 267911425^2*255*2048*266863875*128.
Definition mag x := 267911425*(267911425+255*267911425*
 (2*(1024*(x*x))*(266863875*(128*x)-1046525)-1021*(128*x)+4)).
Definition tok x := 17*(5*(15*(x^3*128)+3*(x^2*32)-4*x)-1).
Lemma mag_near x : 1024<=x -> close (mag x) (magC*x^3).
Proof.
 intro H. unfold magC.
 replace (mag x) with
 ((267911425^2*255*2048*266863875*128)*x^3+
  (-(267911425^2*255*2048*1046525))*x^2+
  (-(267911425^2*255*1021*128))*x+(267911425^2*1021)) by (unfold mag;ring).
 apply cubic;[exact H|vm_compute;discriminate|vm_compute;discriminate].
Qed.
Lemma tok_near x : 1024<=x -> close (tok x) (163200*x^3).
Proof.
 intro H. replace (tok x) with (163200*x^3+8160*x^2+(-340)*x+(-17)) by (unfold tok;ring).
 apply cubic;[exact H|vm_compute;discriminate|vm_compute;discriminate].
Qed.
