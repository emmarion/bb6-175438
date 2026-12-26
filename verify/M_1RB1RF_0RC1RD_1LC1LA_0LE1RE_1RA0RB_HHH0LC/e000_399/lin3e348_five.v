From L3 Require lin3e20_zone lin3e221_start lin3e251_size lin3e259_block lin3e283_live lin3e288_group lin3e288_higher lin3e290_sizes lin3e292_five lin3e297_offer lin3e312_dates lin3e319_cut lin3e341_stored lin3e346_dated lin3e347_join lin3e348_offer lin3e348_row lin3e38_lvl lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e283_live lin3e312_dates lin3e288_higher lin3e251_size.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e38_lvl lin3e221_start lin3e341_stored lin3e290_sizes lin3e346_dated lin3e347_join lin3e348_row lin3e348_offer lin3e297_offer lin3e288_group lin3e292_five lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma end_points n : 0<=n ->
 256*4^n=2^(2*n+8) /\ 512*4^n=2^(2*n+9).
Proof.
 intro H. replace (4^n) with (2^(2*n)) by (rewrite Z.pow_mul_r by lia;reflexivity).
 rewrite !Z.pow_add_r by lia. split;ring.
Qed.
Local Opaque Z.pow.
Theorem settles_five u : settles (PL 5 3) scale256 u -> price121 u.
Proof.
 assert (P3:Z.of_nat (PL 5 3)=1004712) by (vm_compute;reflexivity).
 pose proof size256 as Size.
 assert (E:Z.of_nat (scale256+S (Pnx (PL 5 3)))=7007444) by (unfold Pnx;lia).
 unfold settles. cbv zeta. rewrite p4_eq,E.
 destruct (end_points 7007444 ltac:(lia)) as [X Y]. rewrite X,Y. exact (fun H=>H).
Qed.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA currentR DatedInv lin3e298_table.terminal_input new_offer.
Lemma offer80 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp80 80 top c ->
 sized 2 D5 stamp80 80 (currentR 5 8 80) 64 ->
 loaded high5 top -> paid_window high5 scale256 top ->
 price121 (new_offer high5 (feed5 stamp80 80) top).
Proof.
 intros T S0 L W.
 destruct (read_high l Rt top c stamp80 80 64 (entry_count 1 1 0) eq_refl eq_refl T S0)
   as (D & K & F & u & <- & I0 & R & A).
 destruct (three_rows_five 2 (le_n _)) as [Reg Gates].
 apply settles_five.
 exact (row_offer high5 _ u _ _ _ _ D K Reg Gates (proj1 high_res)
  (regPL 5 4 ltac:(clear;lia)) I0 R eq_refl A eq_refl F L sizes_five W).
Qed.
