From L3 Require lin3e0_fastphi lin3e105_skel lin3e107_sweep lin3e111_int lin3e17_val lin3e51_sweepv lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e734_hold lin3e740_end lin3e740_train lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e105_skel lin3e107_sweep lin3e111_int lin3e707_train lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ vfrzX vmk vend.
From L3 Require Import lin3e740_train lin3e740_end lin3e734_hold lin3e93_sweep.
Local Open Scope nat_scope.
Definition bareEnd q p := q+p+4.
Definition lastTrain P p := OT (dtsN (S p)) (N.of_nat (finishPay P)).
Lemma wake_train P q p s :
 trainRoom P q p -> margin 16 (p4 P) KE 0 (S q) 4 s ->
 exists a,vobjX s (lastTrain P p)=Some a /\
 margin 16 (p4 P) K1 0 (bareEnd q p) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros (L & D & Q & U) F.
 assert (Y:q+p+5<=limit P) by (unfold limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 pose proof (big_price P ltac:(lia)) as B.
 destruct (bank_marker 16 (p4 P) KE 0 (S q) 4 s (6*LpF p) ltac:(lia)
   (small_cost P (S q) ltac:(lia) ltac:(unfold limit in Y;lia)) B ltac:(lia) ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P ltac:(lia)))) as (a & E & H).
 rewrite six_res in H.
 destruct (scale_six 16 P KE 0 p ltac:(lia) ltac:(lia) ltac:(discriminate) ltac:(lia) (S (S q)) a ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S (S q)+p) ltac:(lia) ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (variable_false 16 (p4 P) (S (S q)+p) u (N.of_nat (finishPay P)) ltac:(lia) B ltac:(lia) C ltac:(lia) Next)
    as (d & O & Good).
 exists d. split.
 - cbn [lastTrain vobjX vobj dtsN vtrain]. rewrite E,Train. exact O.
 - unfold bareEnd. replace (q+p+4) with (S (S q)+p+2) by lia. exact Good.
Qed.
