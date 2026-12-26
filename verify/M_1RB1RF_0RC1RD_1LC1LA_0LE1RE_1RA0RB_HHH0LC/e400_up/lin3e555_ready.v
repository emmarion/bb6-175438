From L3 Require lin3e15_inst lin3e20_zone lin3e223_place lin3e35_kap lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_lvg lin3e40_reg lin3e481_width lin3e508_dist lin3e510_size lin3e511_price lin3e511_scale lin3e514_deficit lin3e516_checkwin lin3e516_credit lin3e516_merge lin3e516_unit lin3e522_width lin3e555_age lin3e555_credit lin3e555_pair lin3e83_law lin3e92_crossz lin3e93_sweep lin3e9_inv lin3k_phi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e9_inv lin3e35_kap lin3e38_lvl lin3e223_place lin3e92_crossz lin3e83_law lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e40_l3 lin3e514_deficit lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e15_inst lin3e511_scale lin3e510_size lin3e516_credit lin3e522_width lin3e508_dist lin3e481_width lin3e516_checkwin lin3e511_price lin3e516_unit lin3e92_crossz lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e555_pair lin3e40_reg lin3e516_merge lin3e555_credit lin3e40_lvg lin3e93_sweep.
Local Open Scope Z_scope.
Theorem history_ready ka t j :
 (j<=2+2*t)%nat -> (60<=ka)%nat -> (34+16*t<=ka)%nat ->
 let d:=(2+2*t)%nat in let h:=ageLength ka d j in
 LvG (ucz3 lin3k_phi.pA) (upstairs ka) h (ageValue ka t j mod mZ h)
   lam3 (kap3K ka) (lo3K ka) (M3K ka) false h (D03K ka).
Proof.
 intros R K T d h. assert (J:(2<=d /\ j<=d)%nat) by (unfold d;lia).
 assert (D:(creditWidth d<=ka)%nat) by (unfold creditWidth,d;lia).
 unfold creditWidth in D. set (P:=upstairs ka).
 assert (U:(5<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold h,ageLength,ageWidth,reach_width,widthR,spanT,lin3e83_law.pK,P,upstairs,upperP,Pnx,PK in *. lia. }
 assert (G:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { pose proof (upper_level ka ltac:(lia)).
   pose proof (quad_le (ka+6) h ltac:(unfold h,ageLength,ageWidth,reach_width,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 6) with 4096 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. unfold P,upstairs,Pnx. lia. }
 destruct (credit_amount ka d j J K D) as (x & A & X & F & O). fold h in X,O.
 assert (B:(4*x+20<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 rewrite (history_residue ka t j h x K ltac:(lia) A).
 refine (lvg_PL (ucz3 lin3k_phi.pA) ka 2 h ((-3*Z.of_nat P-9-Z.of_N x) mod mZ h)
   lam3 (kap3K ka) false h ltac:(lia) lam3_ge ClsOb_cz3 uD_cz3 _ _).
 - change (PL ka 2) with P. apply (third_landing P h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 1024 ltac:(lia)) as L. rewrite F in L.
     unfold P,upstairs,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (upperP ka). intro n. lia.
   + exact (upstairs_value ka h x ltac:(lia) ltac:(fold P;lia) X).
   + clear - B. lia.
 - change (PL ka 2) with P. change (12*Z.of_nat P+16) with (D03K ka).
   unfold P. rewrite (upstairs_debit ka h x X). exact (third_merge P h h x ltac:(lia) ltac:(lia) G B F O).
Qed.
