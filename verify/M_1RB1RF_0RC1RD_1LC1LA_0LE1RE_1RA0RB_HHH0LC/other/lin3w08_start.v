From L3 Require lin3e20_zone lin3e223_place lin3e224_balance lin3e224_class lin3e224_guard lin3e27_geo lin3e305_room lin3e309_factors lin3e35_kap lin3e38_fin lin3e38_k2 lin3e38_l1c lin3e547_product lin3e83_law lin3i04_start.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
Local Open Scope nat_scope.
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque lin3e529_rows.quote.
From L3 Require Import lin3e38_fin.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
From L3 Require Import lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e38_k2.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3e309_factors lin3e83_law lin3e35_kap lin3e38_l1c lin3e224_balance lin3e224_class lin3e224_guard lin3e547_product.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e227_relay.balanceAt.
From L3 Require Import lin3e38_fin lin3e305_room lin3i04_start.
Local Open Scope Z_scope.
Local Opaque startMass limitMass magnify.
Theorem sharp_seed ka I Y : (6<=ka)%nat -> 64<=pK ka -> 0<=I -> 0<Y ->
 I*Y*N1<=N2*base_power ka -> I*(magnify ka*(17*(5*Bq ka-1))*Y)<=limitMass ka.
Proof.
 intros H P64 PI PY HI. assert (K:(3<=ka)%nat) by lia.
 refine (sharp_ratio (base_power ka) (4^Z.of_nat (PK ka)) (upperSlope ka) (magnify ka) (17*(5*Bq ka-1))
   Y (root_power ka) (D02K ka) (limitMass ka) I _ _ _ _ _ _ PY _ _ _ PI HI).
 - unfold base_power. apply Z.pow_le_mono_r;lia.
 - apply base_four.
 - unfold upperSlope. rewrite (FF_A ka K). reflexivity.
 - Local Transparent magnify. reflexivity.
 - unfold Bq,base_power. cbv zeta. rewrite !p2_pow.
   assert (P:0<=pK ka) by (unfold pK;lia).
   rewrite !Z.pow_add_r by lia.
   rewrite (Z.mul_comm 3 (pK ka)), (Z.mul_comm 2 (pK ka)), !Z.pow_mul_r by lia.
   replace (2^pK ka*2^2) with (4*2^pK ka) by ring.
   replace ((2^pK ka)^2*2^5) with (32*(2^pK ka)^2) by ring.
   replace ((2^pK ka)^3*2^7) with (128*(2^pK ka)^3) by ring. reflexivity.
 - unfold root_power. apply raised_power.
 - unfold D02K. lia.
 - unfold root_power,upperP,D02K.
   assert (Q:(6<=PK ka)%nat).
   { assert (2*Z.of_nat (PK ka)=4+pK ka*4) by (unfold PK,pK;lia). lia. }
   pose proof (tiny_pad (Pnx (PK ka)) ltac:(unfold Pnx;lia)). lia.
 - pose proof (kap_all ka 0 K) as B. change (0<=kap2K ka) in B.
   assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
   Local Transparent limitMass. unfold limitMass,vL,lam2. rewrite E. lia.
Qed.
