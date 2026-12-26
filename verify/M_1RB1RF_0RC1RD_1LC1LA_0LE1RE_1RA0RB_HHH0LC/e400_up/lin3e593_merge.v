From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e28_merge.
Import ListNotations.
From L3 Require Import lin3e593_input lin3e592_base lin3e592_limit lin3e592_space lin3e592_marker lin3e591_adjust lin3e591_merge lin3e584_row lin3e593_lift lin3e270_range lin3e270_merge lin3e93_sweep.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fourth_merge k u j :
 let P:=sizeAt k 2 in let h:=testWidth k 0 u in let X:=corrected k 0 u j in
 (lock 0 u<=k)%nat -> (j<=u/2)%nat -> mwin false P h h (mergeCode X h)=true.
Proof.
 intros P h X H J.
 destruct (width_margin k 0 u H) as ([B C] & V & _).
 change (rowIndex 0) with 2%nat in C,V. fold P h in B,C,V.
 destruct (marker_bound k 0 u j J H) as [L U]. fold X h in L,U.
 set (y:=Z.to_N (4*X+20)).
 assert (D:Z.of_N y=4*X+20) by (unfold y;rewrite Z2N.id;lia).
 pose proof (fourth_word k u j y 4 20 H J
    (or_intror (or_introl (conj eq_refl eq_refl))) D) as F.
 pose proof (fourth_word k u j (4*y)%N 16 80 H J
    (or_intror (or_intror (conj eq_refl eq_refl))) ltac:(fold X;lia)) as G.
 assert (W:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 unfold mergeCode. rewrite <-D,neg_dm by lia.
 apply (merge_word y P h ltac:(lia) C ltac:(lia) ltac:(lia) ltac:(lia)).
 - apply N2Z.inj. rewrite N2Z.inj_mod,D. change ((4*X+20) mod 4=0).
   rewrite Z.mod_eq by lia. lia.
 - apply leading_ok;[rewrite lin3s7_blk.pow4_S;lia|exact F].
 - apply leading_ok;[rewrite lin3s7_blk.pow4_S;lia|exact G].
Qed.
