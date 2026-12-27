(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import d40_to_r20_jumpc e232_to_e493_land e38_to_e772_index e482_to_e492_rem e503_to_e537_digit e83_to_e89_tokj e89_to_e701_range
 e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e506_land.
Import lin3k_phi lin3b1_jump lin3r20_jumpc lin3s7_blk lin3e9_unit Znumtheory lin3e15_cross lin3e503_price lin3e503_base lin3e503_back.
Local Open Scope N_scope.
Definition lowerLand P r :=
 let Y:=Y1 P r in let y:=Z.to_N Y in let d:=part y 1 in
 r mod 4=1 /\ RloN P<=r /\ (0<=Y<2*4^Z.of_nat (S P))%Z /\
 (Y mod 4=0)%Z /\ (d=0 \/ d=2) /\
 solvent y 1 (if (d=?0)%N then 3 else 0)%Z (P-1).
Lemma read_word y k w s :
 okS w=okGS w -> okGS w=Some (LpN 1,s) ->
 (okW (above_base y 1 k++w) <-> solvent y 1 (Z.of_N s) k).
Proof.
 intros H A. rewrite <-(enough_iff y 1 s k w A),<-(ordinary y 1 k w H).
 split.
 - intros G. destruct (ok_complete _ G) as (l & r & E). rewrite E. reflexivity.
 - destruct (okS (above_base y 1 k++w)) as [[l v]|] eqn:E;[intro;exact (proj1 (okS_ok _ _ _ E))|discriminate].
Qed.
Lemma return_word y k b : b=pB \/ b=pD ->
 okW (above_base y 1 k++[b]) -> okW (above_base y 1 k++outP b).
Proof.
 intros B A. destruct (ok_complete _ A) as (l & s & I).
 rewrite ordinary in I by (destruct B as [->| ->];reflexivity).
 pose proof (follows y 1 k [b] (outP b) ltac:(destruct B as [->| ->];vm_compute;split;congruence)) as H.
 rewrite I in H.
 rewrite <-(ordinary y 1 k (outP b) ltac:(destruct B as [->| ->];reflexivity)) in H.
 destruct (okS _) as [[m u]|] eqn:E;[exact (proj1 (okS_ok _ _ _ E))|contradiction].
Qed.
Theorem lower_iff P r : (1<=P)%nat -> (LandP P r <-> lowerLand P r).
Proof.
 intro K. unfold LandP,lowerLand. cbv zeta. set (y:=Z.to_N (Y1 P r)).
 replace (lowW y P) with (lowW y (1+(P-1))) by (f_equal;lia).
 rewrite base_split. change (lowW y 1) with [pairOf (part y 1)].
 assert (B:part y 1<4) by (unfold part;apply N.mod_lt;lia).
 split.
 - intros (A & R & C & D & E & u & b & T & F & I & O).
   apply app_inj_tail in T as [<- <-]. split;[exact A|]. split;[exact R|].
   split;[exact (conj C D)|]. split;[exact E|].
   assert (U:part y 1=0 \/ part y 1=2).
   { destruct (N.eq_dec (part y 1) 1), (N.eq_dec (part y 1) 3);try lia;
       first [rewrite e in F|rewrite e0 in F];destruct F;discriminate. }
   split;[exact U|]. destruct U as [Y|Y];rewrite Y in I |- *.
   + exact (proj1 (read_word y (P-1) [pD] 3 eq_refl eq_refl) I).
   + exact (proj1 (read_word y (P-1) [pB] 0 eq_refl eq_refl) I).
 - intros (A & R & [C D] & E & F & I).
   refine (conj A (conj R (conj C (conj D (conj E _))))).
   exists (above_base y 1 (P-1)),(pairOf (part y 1)).
   assert (J:pairOf (part y 1)=pB \/ pairOf (part y 1)=pD)
    by (destruct F as [Y|Y];rewrite Y;[right|left];reflexivity).
   split;[reflexivity|]. split;[exact J|].
   assert (W:okW (above_base y 1 (P-1)++[pairOf (part y 1)])).
   { destruct F as [Y|Y];rewrite Y in I |- *.
     - exact (proj2 (read_word y (P-1) [pD] 3 eq_refl eq_refl) I).
     - exact (proj2 (read_word y (P-1) [pB] 0 eq_refl eq_refl) I). }
   exact (conj W (return_word _ _ _ J W)).
Qed.
End lin3e506_land.

Module lin3e508_value.
Import lin3e9_unit lin3e35_kap lin3e503_price lin3e508_dist lin3e83_law lin3e92_crossz lin3e92_inv lin3e492_rem lin3e493_match lin3e508_bound
 lin3e93_sweep lin3e508_size.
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
End lin3e508_value.

Module lin3e508_land.
Import lin3e9_unit lin3e35_kap lin3e503_price lin3e92_crossz lin3e92_inv lin3e493_land lin3e506_land lin3e508_bound lin3e508_sparse lin3e508_size
 lin3e508_value.
Lemma priceY ka i j m y :
 (20<=ka)%nat -> (2<=j<=m)%nat -> (i=m+2*j)%nat ->
 (8<=m)%nat -> (2*m<=ka)%nat -> Z.of_N y=AP (PK ka)+1-remT ka i j ->
 Z.of_N y mod 4=0 /\ part y 1=0%N /\ solvent y 1 3 (PK ka-1).
Proof.
 intros K J I M T Y.
 destruct (residue_total ka i j m y K (proj1 J) I M T Y) as [X R].
 destruct (residue_floor y (keep15 y 2 (2*m) (-32) ltac:(lia) X)) as [B C].
 split;[exact B|]. split;[exact C|].
 destruct (factor_fits ka m j J) as (A & D & E & F).
 exact (sparse_credit y (2*m) ka (8*m+12) (87*factorY m j-32) (30*factorY m j+320)
   (PK ka-1) ltac:(lia) ltac:(lia) (shift_bound m M)
   (full_bound ka (8*m+12) ltac:(lia) ltac:(lia)) A D E F X R).
Qed.
Theorem uniform_lower ka i j :
 (20<=ka)%nat -> (2<=j)%nat -> (2*j+8<=i<=12*ka)%nat -> (3*j<=i)%nat ->
 lowerLand (PK ka) (Z.to_N (remT ka i j)).
Proof.
 intros K J I L. destruct (early_data ka i j ltac:(lia) J ltac:(lia)) as (E & R & C & B).
 destruct (le_dec (2*i) (ka+4*j)) as [D|D].
 2:{ apply (proj1 (lower_iff (PK ka) (Z.to_N (remT ka i j)) ltac:(unfold PK;lia))).
     exact (proj2 (land_tok ka ltac:(lia) i j _ J
       (valOKh_valOK ka ltac:(lia) i j (enough_exponent ka i j J ltac:(lia))) C E)). }
 set (m:=(i-2*j)%nat) in *.
 assert (A:(i=m+2*j)%nat) by (unfold m;lia).
 pose proof (low_ident ka i j m K J A ltac:(lia)) as G.
 set (r:=remT ka i j) in *. set (P:=PK ka) in *.
 destruct R as [R U]. assert (T:0<=r) by lia.
 assert (V:Y1 P (Z.to_N r)=AP P+1-r).
 { unfold Y1. rewrite N2Z.inj_div,Z2N.id by exact T. change (Z.of_N 4) with 4.
   rewrite Z.mod_eq in G by lia. lia. }
 set (y:=Z.to_N (Y1 P (Z.to_N r))).
 assert (W:Z.of_N y=AP P+1-r) by (unfold y;rewrite Z2N.id by lia;exact V).
 destruct (priceY ka i j m y K ltac:(lia) A ltac:(lia) ltac:(lia) W) as (X & F & S).
 unfold lowerLand. cbv zeta. fold y. rewrite F.
 split;[apply N2Z.inj;rewrite N2Z.inj_mod,Z2N.id by exact T;exact G|].
 split;[apply N2Z.inj_le;rewrite Z2N.id by exact T;exact R|].
 split;[lia|]. split;[rewrite V,<-W;exact X|].
 split;[left;reflexivity|exact S].
Qed.
End lin3e508_land.
