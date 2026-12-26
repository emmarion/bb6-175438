From L3 Require lin3e224_balance lin3e224_class lin3e224_guard lin3e309_factors lin3e35_kap lin3e38_l1c lin3e547_product lin3e83_law lin3e92_inv lin3i04_start.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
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
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque lin3e529_rows.quote.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e507_seq.fee lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin lin3e529_rows.quote.
Local Opaque lin3e512_turn.refund lin3e512_range.payout.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e529_rows.quote lin3e258_forecast.forecast.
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
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e309_factors lin3e83_law lin3e35_kap lin3e38_l1c lin3e224_balance lin3e224_class lin3e224_guard lin3e92_inv lin3e547_product.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e227_relay.balanceAt.
From L3 Require Import lin3i04_start.
Local Open Scope Z_scope.
Local Transparent lin3e227_relay.balanceAt.
Definition cL20 := 267911425*267911425*255*(2*1024*128*266863875-1)*163200.
Lemma low_ratio x a s M T :
 2^64<=x -> a=16*x^4 ->
 s=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4 ->
 M=267911425*(267911425+255*267911425*s) ->
 T=17*(5*(15*(128*x^3)+3*(32*x^2)-4*x)-1) ->
 cL20*4096*x^15<=M*T.
Proof.
 intros Bx Ha Hs HM HT.
 assert (x1:18446744073709551616<=x) by exact Bx.
 assert (x2:x<=x*x) by nia.
 assert (x3:x*x<=x*x*x).
 { replace (x*x*x) with (x*(x*x)) by ring. rewrite <-(Z.mul_1_l (x*x)) at 1.
   apply Z.mul_le_mono_nonneg_r;nia. }
 assert (A1:18446744073709551616<=a).
 { rewrite Ha. assert (0<=x^4) by (apply Z.pow_nonneg;lia).
   replace (x^4) with (x*(x*x*x)) in * by ring. nia. }
 assert (a2:18446744073709551616*a<=a*a) by nia.
 assert (a3:18446744073709551616*(a*a)<=a*a*a).
 { replace (a*a*a) with (a*(a*a)) by ring. apply Z.mul_le_mono_nonneg_r;nia. }
 assert (S1:(2*1024*128*266863875-1)*(a*a*a)<=s) by (rewrite Hs;lia).
 assert (M1:267911425*267911425*255*(2*1024*128*266863875-1)*(a*a*a)<=M) by (rewrite HM;lia).
 replace (x^3) with (x*x*x) in HT by ring. replace (x^2) with (x*x) in HT by ring.
 assert (T1:163200*(x*x*x)<=T) by (rewrite HT;lia).
 assert (E2:cL20*4096*x^15=267911425*267911425*255*(2*1024*128*266863875-1)*(a*a*a)*(163200*(x*x*x)))
   by (unfold cL20;rewrite Ha;ring).
 rewrite E2. apply Z.mul_le_mono_nonneg;[nia|exact M1|nia|exact T1].
Qed.
Local Opaque startMass limitMass magnify.
Theorem sharp_start ka : (6<=ka)%nat -> 64<=pK ka ->
 cL20*4096*Yq ka 20 5*base_power ka^16<=startMass ka*base_power ka /\
 root_power ka=2^32*base_power ka^16.
Proof.
 intros H P64. assert (K:(3<=ka)%nat) by lia.
 rewrite (start_form ka H).
 assert (L:cL20*4096*base_power ka^15<=magnify ka*(17*(5*Bq ka-1))).
 { refine (low_ratio (base_power ka) (4^Z.of_nat (PK ka)) (upperSlope ka) (magnify ka) (17*(5*Bq ka-1)) _ _ _ _ _).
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
     replace ((2^pK ka)^3*2^7) with (128*(2^pK ka)^3) by ring. reflexivity. }
 assert (Y:0<Yq ka 20 5) by (apply lin3e92_inv.Yq_pos;first [exact K|unfold expOK;lia]).
 assert (B:0<base_power ka) by (unfold base_power;apply Z.pow_pos_nonneg;lia).
 split.
 - set (MT:=magnify ka*(17*(5*Bq ka-1))) in *. clearbody MT. set (y:=Yq ka 20 5) in *. clearbody y.
   set (x:=base_power ka) in *. clearbody x.
   replace (x^16) with (x^15*x) by ring.
   replace (cL20*4096*y*(x^15*x)) with (cL20*4096*x^15*(y*x)) by ring.
   replace (MT*y*x) with (MT*(y*x)) by ring.
   apply Z.mul_le_mono_nonneg_r;[nia|exact L].
 - unfold root_power. rewrite raised_power,base_four. ring.
Qed.
Theorem mark_sharp ka G : (6<=ka)%nat -> 64<=pK ka -> 0<=G ->
 2^73*base_power ka<=G*(cL20*4096*Yq ka 20 5) -> 2^41*root_power ka<=G*startMass ka.
Proof.
 intros H P64 PG HG. destruct (sharp_start ka H P64) as [L E]. rewrite E.
 assert (B:0<base_power ka) by (unfold base_power;apply Z.pow_pos_nonneg;lia).
 clear E. set (m:=startMass ka) in *. clearbody m. set (y:=Yq ka 20 5) in *. clearbody y.
 set (x:=base_power ka) in *. clearbody x.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ B)).
 assert (P16:0<=x^15) by (apply Z.pow_nonneg;lia).
 replace (2^41*(2^32*x^16)*x) with (2^73*x*x^15*x) by ring.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ P16 HG) as A1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ PG L) as A2.
 replace (G*(cL20*4096*y)*x^15) with (G*(cL20*4096*y*x^15)) in A1 by ring.
 replace (x^16) with (x^15*x) in A2 by ring.
 assert (A3:2^73*x*x^15*x<=G*(cL20*4096*y*x^15)*x) by (apply Z.mul_le_mono_nonneg_r;[lia|exact A1]).
 replace (G*(cL20*4096*y*x^15)*x) with (G*(cL20*4096*y*(x^15*x))) in A3 by ring.
 replace (G*m*x) with (G*(m*x)) by ring. lia.
Qed.
