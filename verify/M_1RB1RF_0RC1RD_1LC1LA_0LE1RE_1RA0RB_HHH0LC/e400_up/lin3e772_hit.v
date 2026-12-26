From L3 Require lin3e20_zone lin3e229_hit lin3e288_class lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e38_sz lin3e40_w4 lin3e41_fin lin3e41_tow lin3e514_deficit lin3e550_first lin3e565_tail lin3e566_law lin3e570_block lin3e570_row lin3e574_hit lin3e575_ages lin3e575_fit lin3e575_gate lin3e575_land lin3e597_cut lin3e597_frozen lin3e597_fund lin3e597_land lin3e768_hit lin3e769_ready lin3e772_ready.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e38_sz lin3e41_tow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.AP lin3e9_unit.KR.
From L3 Require Import lin3e229_hit.
Local Open Scope Z_scope.
Definition hitBand P x := 0<=x /\ 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P.
Theorem hit_margin P b c x :
 RegSz P -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P ->
 b<=x -> hitBand P x ->
 0<=hitY P b c x /\
 15*hitY P b c x+15<=44*4^Z.of_nat (2*S P+2).
Proof.
 intros Sz B BM C CM D [L H].
 replace (4^Z.of_nat (2*S P+2)) with (256*(4^Z.of_nat P)^2).
 2:{ change 256 with (4^4). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. f_equal. lia. }
 pose proof (pow4_L P) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (LpN_lin P). pose proof (proj1 Sz).
 unfold hitY. set (X:=4^Z.of_nat P) in *.
 assert (I:0<32*X-15*Z.of_nat P-26-b-4*c<128*X) by lia.
 assert (Z0:0<=X) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ X Z0 (ltac:(lia):60*(x-b)<=352*X-240)).
 split;nia.
Qed.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e20_zone lin3e38_lvl lin3e550_first lin3e41_fin lin3e514_deficit lin3e565_tail lin3e40_w4 lin3e566_law lin3e570_block lin3e574_hit lin3e575_gate lin3e575_fit lin3e575_land lin3e575_ages lin3e597_cut lin3e597_fund lin3e597_frozen.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e570_row lin3e41_fin lin3e41_tow lin3e597_land lin3e288_class lin3e768_hit lin3e769_ready lin3e772_ready.
Local Open Scope nat_scope.
Theorem margin_slot k x y h :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 h+3=y -> y<thirdLength x -> h mod 4=1 ->
 (highPrice k (S h)<=highPrice k (h+3))%Z -> hitBand (Pnx (upstairs k)) (highPrice k (h+3)) ->
 slotReady (Pnx (upstairs k)) (highPrice k (h+3)) (highFee k h).
Proof.
 intros K X Y H J U D Band.
 assert (A:forall u,u<y -> (0<=highPrice k u /\ 4*highPrice k u<=4^Z.of_nat (Pnx (upstairs k)))%Z).
 { intros u T. destruct (price_bounds _ _ _ (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) T))
     as [F B]. split;[exact F|].
   pose proof (max_width (d4K k 0 0 0) (lvg4_K k ltac:(lia))) as M.
   change (4*rowPrice (d4K k 0 0 0) (thirdValue k 0) u<=4^Z.of_nat (dP (d4K k 0 0 0)))%Z. lia. }
 destruct (A (S h) ltac:(lia)) as [F1 U1].
 destruct (A (S (S h)) ltac:(lia)) as [F2 U2].
 pose proof (hit_margin (Pnx (upstairs k)) _ _ _ (regPL k 3 ltac:(lia)) F1 U1 F2 U2 D Band) as G.
 rewrite <-(last_closed k x y h K X Y H) in G.
 destruct G as [L B].
 assert (W:acceptsFrozen (size4 k) (highHit k h)).
 { rewrite (last_closed k x y h K X Y H) in L |- *.
   destruct (regular_shared4 k x h K X ltac:(lia) U) as (a & b & j & J0 & V & T).
   rewrite V,T in L |- *. exact (regular_frozen k a b j (highPrice k (h+3)) K J0 L). }
 exact (margin_ready (size4 k) (highHit k h) L B W).
Qed.
