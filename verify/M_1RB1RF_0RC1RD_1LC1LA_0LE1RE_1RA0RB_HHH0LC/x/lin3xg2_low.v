(* lin3xg2_low: rowThree for a row three at or under its deadline (no strict clause is left in the chain above row two) *)
From L3 Require lin3e221_loop lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e549_bounds lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_c_h70_link lin3ex6u_c_i40_inst lin3ex6u_c_i40_toll lin3ex6u_c_x12_tower lin3ex6u_c_x12_v_i40_rows lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h68_price lin3h70_third lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll lin3i43_rows lin3w11_mass lin3x12_line lin3x15_pay lin3x17_row lin3x21_safe.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h32_rows lin3h36_four.
From L3 Require Import lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Opaque lin3h22_values.amountAt lamT Z.pow lin3e83_law.pK.
From L3 Require Import lin3ex6u_y01h_rows.
From L3 Require Import lin3xe5_rows.
From L3 Require lin3xg2_rows lin3xg2_three.
Theorem three_low n M m h2x q2 c Hf qf : (9<=level n<=level n)%nat -> liftsAt (level n) -> (forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 lin3xg2_rows.rowChainG M m h2x q2 c Hf qf -> lin3x21_safe.tightL (level n) 0 (U2 h2x q2) (K2 h2x) -> lin3x21_safe.tightL (level n) 1 (Uf Hf qf 0) (Kf Hf 0) -> lin3xg2_rows.rowThree n Hf qf.
Proof.
 intros K Lf Lim Ch T2 Ti. pose proof (proj1 (proj2 Ch) 0%nat (Nat.le_0_l _)) as D. cbn [Mf] in D. unfold dt,thirdDate in D.
 assert (K7:(7<=level n)%nat) by (clear - K;lia).
 pose proof (lin3x21_safe.tight_line (level n) 1 (Uf Hf qf 0) (Kf Hf 0) (TBL (level n)) K7 ltac:(unfold Uf,Kf;clear;lia) (lin3x12_line.line_three _ K7) Ti) as T3.
 apply (lin3xg2_three.three_clock12 (level n) 0 (U2 h2x q2) (K2 h2x) (Uf Hf qf 0) (Kf Hf 0) K Lf (lin3xg2_rows.rect_two n M m h2x q2 c Hf qf K Lim Ch T2));[..|exact T3];
  unfold Uf,Kf,U2,K2;clear - D;lia.
Qed.
