From L3 Require lin3e257_measured lin3e27_geo lin3e504_hist lin3e555_order lin3e659_bound lin3e671_law lin3e696_room lin3e699_bound lin3e699_guard lin3e699_pin lin3e83_law lin3f68_mark lin3w02_s16gen lin3w13_rootg.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e659_bound lin3e699_pin lin3e27_geo lin3e83_law lin3e257_measured lin3e504_hist lin3e555_order lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e309_factors.base_power pK lin3e309_factors.root_power.
Local Open Scope Z_scope.
Theorem last_marker k : (7<=k)%nat -> 64<=pK k -> (0<wideMarker (lowD k 3) (due k 0%nat) (lastTurn k))%nat.
Proof.
 intros K P. destruct (turn_spec k K) as (T & _ & All). pose proof (room_past k _ K (root_date k K)) as Rm.
 destruct (lastTurn k) as [|p] eqn:E;[exfalso;lia|].
 pose proof (All p (Nat.lt_succ_diag_r p)) as A. unfold turnsOK in A. apply Z.ltb_lt in A. rewrite lin3w02_s16gen.charge_measured in A.
 apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|].
 rewrite lin3w13_rootg.dp_row. apply lin3w13_rootg.under_ap;[exact K|exact P|lia|].
 unfold gainAt. rewrite Nat.sub_0_r. change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 unfold measured in A. replace (Z.of_nat (p+2)) with (Z.succ (Z.of_nat (S p))) in A by lia.
 rewrite Z.pow_succ_r in A by lia.
 pose proof (lin3w13_rootg.yq_pos k K) as Y.
 assert (X:1000<=lam2^Z.of_nat (S p)).
 { rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (0<lam2^Z.of_nat p) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
   change lam2 with 68317413376 at 1. lia. }
 rewrite lin3w13_rootg.bp_form. apply lin3w13_rootg.band_const;[lia|exact X|].
 assert (N:0<=Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia]]).
 revert A N. generalize (Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) (2^pK k). clear. intros. lia.
Qed.
