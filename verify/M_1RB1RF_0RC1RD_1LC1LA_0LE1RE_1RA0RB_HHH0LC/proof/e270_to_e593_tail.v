(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d40_to_r20_jumpc e267_to_e581_range e269_to_e581_low e38_to_e772_index e503_to_e537_digit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e270_land.
Import List lin3k_phi lin3b1_jump lin3s7_blk lin3e9_inv lin3e15_ucls lin3e15_cross lin3e39_ncfz lin3e267_law lin3e269_middle lin3e269_upper
 lin3e270_range lin3e270_words.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Lemma short_word X P h :
 (2<=h)%nat -> (2*h+h+2<=P)%nat ->
 8*N.of_nat P+11<=4^N.of_nat h -> 4*X+20<4^N.of_nat h ->
 X mod 4=0 -> (X/4) mod 4=2 ->
 (exists s, okGS (lowW X h)=Some (LpN h,s) /\
   4^N.of_nat (S h)<=3*s+X+4*N.of_nat h+4) ->
 (exists s, okGS (lowW (4*X+8) (S h))=Some (LpN (S h),s) /\
   4^N.of_nat (S (S h))<=3*s+(4*X+8)+4*N.of_nat (S h)+4) ->
 WokG (Z.of_N X) ucb3 P h 3=true.
Proof.
 intros H L B U M R (s & E & D) (t & F & Y).
 rewrite (lin3s7_blk.pow4_S (S h)),(lin3s7_blk.pow4_S h) in Y.
 rewrite (lin3s7_blk.pow4_S h) in D.
 assert (A:X<4^N.of_nat (S h)) by (rewrite lin3s7_blk.pow4_S;lia).
 assert (G:Z.to_N ((Z.of_N X+uD ucb3-(3-3 mod 4)) mod mZ h)=X).
 { change (uD ucb3) with 0%Z. change (3-3 mod 4)%Z with 0%Z.
   rewrite Z.add_0_r,Z.sub_0_r,Z.mod_small;[apply N2Z.id|].
   pose proof (powN (S h)). change (0<=Z.of_N X<powZ 4 (S h))%Z. clear - A H H0 M R;lia. }
 destruct (landing_shape X h H M R A) as (S0a & I1 & I2).
 unfold WokG. rewrite G. change (length (uvi ucb3)) with 1%nat.
 change (uvi ucb3) with [pB]. change (uvo ucb3) with [pB;pB].
 rewrite S0a,I1,I2,E,F,M,(proj2 (Nat.leb_le h P) ltac:((clear - H L; lia))),
   (proj2 (N.leb_le (N.of_nat (P-h)) s) ltac:((clear - B D G H L U; lia))),
   (proj2 (N.leb_le (N.of_nat (P-h)) t) ltac:((clear - B G H L U Y; lia))).
 reflexivity.
Qed.
Local Opaque target sizeAt.
Theorem higher_landing ka i :
 (3<=ka)%nat -> (3<=i)%nat ->
 WokG (target ka i) ucb3 (sizeAt ka i) (span ka i) 3=true.
Proof.
 intros K I0. pose proof (in_range ka i K) as R.
 set (X:=Z.to_N (target ka i)).
 assert (E:Z.of_N X=target ka i) by (unfold X;rewrite Z2N.id;[reflexivity|unfold room in R;lia]).
 destruct (room_nat _ _ _ _ R E) as (L & B & _ & U).
 destruct (suffix_nat ka i X I0 E) as [M Y].
 rewrite <-E. refine (short_word X (sizeAt ka i) (span ka i) ltac:(unfold span;lia) L B U M Y _ _).
 - exact (proj2 (upper_word ka i 1 0 X (span ka i) K I0 (or_introl (conj eq_refl eq_refl))
     ltac:(clear - E M X Y;lia) ltac:(unfold span;(clear;lia)))).
 - exact (proj2 (upper_word ka i 4 8 (4*X+8) (S (span ka i)) K I0
     (or_intror (or_introl (conj eq_refl eq_refl))) ltac:(clear - E M X Y;lia) ltac:(unfold span;(clear;lia)))).
Qed.
End lin3e270_land.

Module lin3e593_tail.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e15_cross lin3e503_price lin3e503_base lin3e503_back lin3e269_suffix lin3e270_words.
Local Open Scope N_scope.
Definition ordinaryTail := [lin3k_phi.pA;pD;pB].
Lemma split_tail y h :
 (5<=h)%nat -> y<4^N.of_nat h -> y mod 256=200 -> okW (lowW y h) ->
 exists x n, let u:=lowW x n in
 lowW y h=(pD::u)++ordinaryTail /\ okW (u++ordinaryTail) /\ Tv ((pD::u)++ordinaryTail)=y.
Proof.
 intros H B R O. destruct h as [|h];[lia|].
 set (u:=lowW (y/64) (h-3)).
 assert (E:lowW y h=u++ordinaryTail).
 { replace h with (h-3+3)%nat at 1 by lia. rewrite lowW_app,(lowW_mod y 3).
   change (4^N.of_nat 4)%N with 256. rewrite R. reflexivity. }
 assert (T:lowW y (S h)=(pD::u)++ordinaryTail).
 { cbn [lowW]. rewrite N.div_small by exact B. rewrite E. reflexivity. }
 exists (y/64),(h-3)%nat. split;[exact T|]. split;[rewrite T in O;exact (proj1 O)|].
 fold u. rewrite <-T. apply full_value.
 - pose proof (N.div_mod y 256 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (64*(y/256)+50));lia.
 - rewrite Nat2N.inj_succ,N.pow_succ_r';lia.
Qed.
Lemma upgrade x n v :
 more (okGS ordinaryTail) (okGS v) ->
 okW (lowW x n++ordinaryTail) ->
 exists l s,okGS (lowW x n++v)=Some (l,s).
Proof.
 intros D W. destruct (ok_complete _ W) as (l & s & E).
 rewrite ordinary_tests in E by (apply NF_app;split;[apply NF_lowW|repeat constructor]).
 pose proof (follows x 0 n _ _ D) as F.
 assert (B:above_base x 0 n=lowW x n).
 { pose proof (base_split x 0 n) as L. cbn [lowW Nat.add] in L. rewrite app_nil_r in L. symmetry. exact L. }
 rewrite B,E in F. destruct (okGS (lowW x n++v)) as [[m t]|];[exists m,t;reflexivity|contradiction].
Qed.
End lin3e593_tail.
