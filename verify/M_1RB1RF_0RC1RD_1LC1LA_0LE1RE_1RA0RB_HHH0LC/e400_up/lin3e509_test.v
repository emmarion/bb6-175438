From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3r20_jumpc lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e28_crit lin3e28_merge lin3e487_test lin3e509_shift.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem shared ka h x :
 (10<=ka)%nat -> (ka+7<=h)%nat -> (2*(ka+4)+h+2<=PK ka)%nat ->
 4*x+28<4^N.of_nat h -> x mod 64=32 -> okW (lowW x h) ->
 mwin true (PK ka) (ka+4) h (4^N.of_nat (S (S h))-(4*x+28))=true.
Proof.
 intros K J P B R O.
 pose proof (shifted_ok x h ltac:(lia) R O) as [G H].
 destruct (merge_space ka K) as [A F].
 assert (More:4^N.of_nat (S (ka+7))<=4^N.of_nat (S h))
    by (apply N.pow_le_mono_r;lia).
 set (M:=4^N.of_nat (S (S h))).
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (W:4^N.of_nat (S h)=4*4^N.of_nat h) by (rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 set (v:=4*x+28) in *. set (y:=4*x+32) in *.
 assert (Z:y=v+4) by (unfold y,v;lia).
 assert (D:0<v) by (unfold v;lia).
 assert (V:y mod 64=32).
 { pose proof (N.div_mod x 64 ltac:(lia)). unfold y. symmetry. apply (N.mod_unique _ _ (4*(x/64)+2));lia. }
 assert (U:crB4 (S (PK ka)) (S h) y=true).
 { unfold crB4. rewrite G. cbn [andb]. apply N.leb_le.
   pose proof (Tv_lowW y (S h)) as L. fold M in L |- *. rewrite (N.mod_small y M) in L by lia. lia. }
 assert (L:(M-v) mod 4=0).
 { replace (M-v) with ((4^N.of_nat (S h)-x-7)*4) by (unfold v in *;lia).
   apply N.Div0.mod_mul. }
 unfold mwin. cbv zeta. fold M.
 replace ((M+4-(M-v)) mod M) with y by (replace (M+4-(M-v)) with y by lia;symmetry;apply N.mod_small;lia).
 replace ((M-(M-v)) mod M) with v by (replace (M-(M-v)) with v by lia;symmetry;apply N.mod_small;lia).
 rewrite U,H,L,V,N.div_small by lia.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
 repeat split;try reflexivity;lia.
Qed.
