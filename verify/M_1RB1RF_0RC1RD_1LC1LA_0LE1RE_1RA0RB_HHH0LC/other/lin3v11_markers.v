From L3 Require lin3e105_skel lin3e111_marg lin3e123_tg lin3e476_entries lin3e684_sweep lin3e707_cost lin3e714_reserve lin3e714_train lin3e740_test lin3e93_sweep.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
From L3 Require Import lin3e476_entries lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt lin3e683_fold.countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
From L3 Require Import lin3e123_tg lin3e105_skel lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque p4 lin3e136_foldv.vsweepV lin3e608_fold.mass lin3e683_rank.rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e684_sweep lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e618_gap.entryGap lin3e626_kind.suffix.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
From L3 Require Import lin3e111_marg lin3e714_reserve lin3e714_train lin3e707_cost lin3e740_test lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e136_foldv.vsweepV lin3e683_rank.rank.
Lemma marker_testG r m T P u b a :
 (1<=r<=1073741824)%Z -> 128<=P -> 64<=u -> u<=limit P -> paidEnd m u ->
 margin r (p4 P) KV 1 u b a ->
 exists I,endTests m T I u false a.
Proof.
 intros Rr L Q U D A.
 destruct (bounds r (p4 P) KV 1 u b a ltac:(lia) (big_price P L) (small_cost P u L U) A)
   as (t & M & B & C).
 destruct a as [[[k hd] j] I]. destruct A as [(-> & Len & -> & _) _].
 destruct hd as [|h [|i l]];cbn in Len;try discriminate.
 destruct M as [V M]. cbn [zl] in C. change (keep KV (p4 P)) with (256*p4 P)%Z in C.
 assert (Y:(256*p4 (u-16)<=p4 u)%Z).
 { replace 256%Z with (4^4)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 pose proof (BQ_ge u). pose proof (big_price P L).
 assert (0<p4 (u-16))%Z by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (Y2:(65536*p4 (u-16)<=p4 u)%Z).
 { replace 65536%Z with (4^8)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 assert (Y3:(p4 u=4294967296*p4 (u-16))%Z).
 { replace 4294967296%Z with (4^16)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. f_equal. lia. }
 assert (Y4:(4*Z.of_nat (u-16)+5<=p4 (u-16))%Z).
 { rewrite p4_eq. replace (u-16) with (3+(u-19)) by lia. generalize (u-19). intro k0.
   induction k0 as [|k0 IH];[cbn;lia|].
   replace (Z.of_nat (3+S k0)) with (Z.succ (Z.of_nat (3+k0))) by lia. rewrite Z.pow_succ_r by lia. lia. }
 unfold paidEnd in D. exists I. apply endsM;[exact V|rewrite p4S';lia|].
 rewrite <-reserve_false,p4S'.
 assert (C2:forall z:Z,(z<=r*(t-256*p4 P) -> 0<z -> z<=1073741824*(t-256*p4 P))%Z) by (intros z Z1 Z2;nia).
 destruct h as [|[|h]];try lia;
   change (Z.of_nat 0) with 0%Z in M;change (Z.of_nat 1) with 1%Z in M;
   pose proof (C2 _ C ltac:(lia));lia.
Qed.
