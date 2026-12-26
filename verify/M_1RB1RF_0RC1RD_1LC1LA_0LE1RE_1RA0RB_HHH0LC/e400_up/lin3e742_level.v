From L3 Require lin3e206_toll lin3e212_short lin3e35_kap lin3e472_cost lin3e472_room lin3e56_memo lin3e69_seq lin3e72_ind lin3e72_join lin3e739_merge lin3e741_ready lin3e742_ceiling lin3e742_upper lin3e84_seq lin3e93_sweep perf04_lp.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e84_seq lin3e72_join lin3e206_toll lin3e35_kap lin3e472_cost lin3e742_upper lin3e742_ceiling lin3e472_room lin3e212_short lin3e741_ready lin3e739_merge lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K p4 seqL lp credit lin3e65_const.aL atSuffix.
Lemma credit_limit m j :
 4*Z.of_nat (lp (seqL m))+12<=j -> 2*Z.of_nat (lp (seqL (S m)))<=j ->
 2*Z.of_nat (P0K (S (S m)+2))+2<=j -> credit m<=4^(j+10).
Proof.
 intros L Q T. refine (Z.le_trans _ _ _ (all_credit m) _).
 destruct (memo_seq_closed (S m)) as (_ & HN & HL & _).
 pose proof (lev_pa (S (S m)) _ ltac:(lia) HN HL).
 pose proof (lev_am (S (S m)) _ ltac:(lia) HN HL).
 unfold ceiling. apply power_cap;lia.
Qed.
Lemma eighth_scale : Z.of_nat (P0K 8)=502439.
Proof.
 rewrite (lin3e212_short.next_scale 7 ltac:(lia)). pose proof seven_level. lia.
Qed.
Lemma eighth_top : Z.of_nat (lp (seqL 4))=62802.
Proof.
 rewrite (lp_S 3),perf04_lp.lp4_eq. rewrite Nat2Z.inj_add,Nat2Z.inj_mul. reflexivity.
Qed.
Theorem credit_eight : creditEight.
Proof.
 unfold creditEight. rewrite p4_eq.
 refine (Z.le_trans _ _ _ (credit_limit 4 1004880 _ _ _) _).
 - rewrite eighth_top. lia.
 - rewrite (lp_S 4),Nat2Z.inj_add,Nat2Z.inj_mul,eighth_top. lia.
 - change (S (S 4)+2)%nat with 8%nat. rewrite eighth_scale. lia.
 - apply Z.pow_le_mono_r;[lia|]. pose proof last_size. lia.
Qed.
