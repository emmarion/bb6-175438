(* lin3xs6_z_i42_word: lin3i42_word WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i42_word. *)
From L3 Require lin3e0_fastphi lin3e105_skel lin3e107_sweep lin3e111_int lin3e17_val lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e734_hold lin3xs6_z_e734_hold lin3e740_end lin3xs6_z_e740_end lin3e740_train lin3xs6_z_e740_train lin3e741_train lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e105_skel lin3e107_sweep lin3e111_int lin3e707_train lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e734_hold lin3xs6_z_e734_hold lin3e740_train lin3xs6_z_e740_train lin3e740_end lin3xs6_z_e740_end.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e740_train lin3xs6_z_e740_train lin3e740_end lin3xs6_z_e740_end lin3e734_hold lin3xs6_z_e734_hold lin3e741_train lin3e93_sweep.
From L3 Require Import lin3i42_word.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ vfrzX vmk vend.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Local Open Scope nat_scope.
Lemma wake_trainR r P q p s :
 (1<=r)%Z -> trainRoom P q p -> margin r (p4 P) KE 0 (S q) 4 s ->
 exists a,vobjX s (lastTrain P p)=Some a /\
 margin r (p4 P) K1 0 (bareEnd q p) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros Rr (L & D & Q & U) F.
 assert (Y:q+p+5<=limit P) by (unfold limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 pose proof (big_price P ltac:(lia)) as B.
 destruct (bank_marker r (p4 P) KE 0 (S q) 4 s (6*LpF p) Rr
   (small_cost P (S q) ltac:(lia) ltac:(unfold limit in Y;lia)) B ltac:(lia) ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P ltac:(lia)))) as (a & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE 0 p Rr ltac:(lia) ltac:(discriminate) ltac:(lia) (S (S q)) a ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S (S q)+p) ltac:(lia) ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (variable_false r (p4 P) (S (S q)+p) u (N.of_nat (finishPay P)) Rr B ltac:(lia) C ltac:(lia) Next)
    as (d & O & Good).
 exists d. split.
 - cbn [lastTrain vobjX vobj dtsN vtrain]. rewrite E,Train. exact O.
 - unfold bareEnd. replace (q+p+4) with (S (S q)+p+2) by lia. exact Good.
Qed.
