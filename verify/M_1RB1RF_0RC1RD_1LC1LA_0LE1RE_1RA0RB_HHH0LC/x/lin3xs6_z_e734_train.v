(* lin3xs6_z_e734_train: lin3e734_train WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e734_train. *)
From L3 Require lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e17_val lin3e20_zone lin3e35_hcr lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e723_train lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e723_train lin3e93_sweep.
From L3 Require Import lin3e734_train.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Lemma variable_train r P q s :
 (1<=r)%Z -> wideEnough P q -> margin r (p4 (Pnx P)) KE 0 q 5 s ->
 exists u,vtrain s (dtsN (2*P+2))=Some u /\
 margin r (p4 (Pnx P)) KE 0 (q+(2*P+2)) 2 u.
Proof.
 intros Pos D H. destruct (upper_cost _ _ D) as ([A B] & C).
 destruct D as (L & Q & _).
 set (j:=2*P+1). assert (J:j<=Pnx P) by (unfold j,Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(lia)) as Y.
 assert (G:(BQ q<=Z.of_N (6*LpF j))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price j ltac:(unfold j;lia)). fold j in A. lia. }
 destruct (bank_marker r _ KE 0 q 5 s (6*LpF j)%N ltac:(lia) (Z.le_trans _ _ _ A B)
    Y Q ltac:(discriminate) H G (proj2 (six_bound _ _ J))) as (a & E & V).
 rewrite six_res in V. replace (2*P+2) with (S j) by (unfold j;lia).
 cbn [dtsN vtrain]. rewrite E. replace (q+S j) with (S q+j) by lia.
 exact (scale_six r (Pnx P) KE 0 j ltac:(lia) ltac:(lia) ltac:(discriminate)
   J (S q) a ltac:(lia) ltac:(unfold j;lia) V).
Qed.
