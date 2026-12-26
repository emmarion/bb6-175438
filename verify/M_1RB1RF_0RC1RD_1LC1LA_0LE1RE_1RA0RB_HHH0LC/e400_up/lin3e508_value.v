From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e503_price lin3e508_dist lin3e83_law lin3e92_crossz lin3e92_inv lin3e492_rem lin3e493_match lin3e508_bound lin3e93_sweep lin3e508_size.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma low_ident ka i j m :
 (20<=ka)%nat -> (2<=j)%nat -> (i=m+2*j)%nat -> (8<=m)%nat ->
 remT ka i j mod 4=1.
Proof.
 intros K J I M.
 assert (B:(2*1<=P0K ka)%nat) by (pose proof (pK_big ka ltac:(lia));unfold pK in *;lia).
 destruct (rem_digits ka i j 1 ltac:(lia) B J ltac:(unfold expOK;lia)) as [z E].
 rewrite (splitY ka i m j J I) in E.
 unfold factorY in E.
 replace (2*m+5)%nat with (S (2*m+4)) in E by lia.
 rewrite (quad_step (2*m+4)) in E.
 replace (p4 ka) with (4*p4 (ka-1)) in E
   by (rewrite <-quad_step;f_equal;lia).
 change (p4 1) with 4 in E.
 ring_simplify in E.
 rewrite Z.mod_eq by lia.
 pose proof (Z.mod_pos_bound (remT ka i j) 4 ltac:(lia)) as A. rewrite Z.mod_eq in A by lia.
 lia.
Qed.
Lemma residue_floor y : residue15 y 2 (-32) ->
 Z.of_N y mod 4=0 /\ part y 1=0%N.
Proof.
 intros [z E]. change (p4 2) with 16 in E.
 split.
 - pose proof (Z.mod_pos_bound (Z.of_N y) 4 ltac:(lia)). rewrite Z.mod_eq in * by lia. lia.
 - apply N2Z.inj. unfold part. change (4^N.of_nat 1)%N with 4%N.
   rewrite N2Z.inj_mod,N2Z.inj_div. change (Z.of_N 4) with 4. change (Z.of_N 0) with 0.
   pose proof (Z.mod_pos_bound (Z.of_N y) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (Z.of_N y/4) 4 ltac:(lia)).
   rewrite Z.mod_eq in * by lia. lia.
Qed.
Theorem residue_total ka i j m y :
 (20<=ka)%nat -> (2<=j)%nat -> (i=m+2*j)%nat -> (8<=m)%nat -> (2*m<=ka)%nat ->
 Z.of_N y=AP (PK ka)+1-remT ka i j ->
 let x:=factorY m j in
 residue15 y (2*m) (-32) /\
 residue15 y (ka+(8*m+12)) (87*x-32+p4 ka*(30*x+320)).
Proof.
 intros K J I M T Y x. set (w:=(ka+(8*m+12))%nat).
 assert (W:(2*w<=P0K ka)%nat)
   by (pose proof (pK_big ka ltac:(lia));unfold pK,w in *;lia).
 destruct (amount_low ka w ltac:(lia) W) as [a A].
 destruct (rem_digits ka i j w ltac:(lia) W J ltac:(unfold expOK;lia)) as [b B].
 rewrite (splitY ka i m j J I) in B. fold x in B.
 assert (R:residue15 y w (87*x-32+p4 ka*(30*x+320))).
 { exists (a-b). ring_simplify in A. ring_simplify in B. ring_simplify. lia. }
 split;[|exact R].
 assert (U:residue15 y ka (87*x-32)) by
   (apply (shrink15 _ ka w _ (30*x+320));[unfold w;lia|exact R]).
 apply (shrink15 _ _ ka _ (87*(1479*1021^Z.of_nat (j-2))*p4 5) T).
 replace (-32+p4 (2*m)*(87*(1479*1021^Z.of_nat (j-2))*p4 5)) with (87*x-32)
   by (unfold x,factorY;rewrite quad_plus;ring).
 exact U.
Qed.
