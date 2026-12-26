From L3 Require lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e17_val lin3e35_hcr lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e723_train lin3e737_ramp lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e723_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e737_ramp.
Lemma half_train r P q s :
 (1<=r)%Z -> wideEnough P q -> margin r (p4 (halfP P)) KE 0 q 5 s ->
 exists u,vtrain s (dtsN (2*P+2))=Some u /\
 margin r (p4 (halfP P)) KE 0 (q+(2*P+2)) 2 u.
Proof.
 intros Pos D H. destruct (upper_cost _ _ D) as ([A _] & _).
 assert (B:(p4 (2*P+1)<=p4 (halfP P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold halfP;lia).
 destruct D as (L & Q & Upper).
 set (j:=2*P+1). assert (J:j<=halfP P) by (unfold j,halfP;lia).
 pose proof (big_price (halfP P) ltac:(lia)) as Y.
 assert (G:(BQ q<=Z.of_N (6*LpF j))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price j ltac:(unfold j;lia)). fold j in A. lia. }
 destruct (bank_marker r _ KE 0 q 5 s (6*LpF j)%N ltac:(lia) (Z.le_trans _ _ _ A B)
    Y Q ltac:(discriminate) H G (proj2 (six_bound _ _ J))) as (a & E & V).
 rewrite six_res in V. replace (2*P+2) with (S j) by (unfold j;lia).
 cbn [dtsN vtrain]. rewrite E. replace (q+S j) with (S q+j) by lia.
 exact (scale_six r (halfP P) KE 0 j ltac:(lia) ltac:(lia) ltac:(discriminate)
   J (S q) a ltac:(lia) ltac:(unfold j,halfP,limit in *;rewrite Nat.pow_2_r in Upper|-*;nia) V).
Qed.
