(* lin3ya0_z_xn0_fast: lin3xn0_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xg0_reg lin3ya0_z_xg0_reg.
From L3 Require lin3xn0_reg lin3ya0_z_xn0_reg.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_more lin3ya0_z_xg8_more.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xn0_fast.
Local Open Scope Z_scope.
Definition q_xn0_reg_stopF {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xn0_reg.stopF] in lin3ya0_z_xn0_reg.stopF in let b:=eval pattern lin3ya0_z_y03_num.stopT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_stopT) in exact r end).
Lemma q_xn0_reg_stopF_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xn0_reg_stopF k Q=lin3ya0_z_xn0_reg.stopF k Q.
Proof. unfold q_xn0_reg_stopF,lin3ya0_z_xn0_reg.stopF. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok). Qed.
Definition q_xn0_reg_leanF {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xn0_reg.leanF] in lin3ya0_z_xn0_reg.leanF in let b:=eval pattern lin3ya0_z_xn0_reg.stopF,lin3ya0_z_y03_num.rootT,lin3ya0_z_xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xn0_reg_stopF q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xn0_reg_leanF_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xn0_reg_leanF n0 z r=lin3ya0_z_xn0_reg.leanF n0 z r.
Proof. unfold q_xn0_reg_leanF,lin3ya0_z_xn0_reg.leanF. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xn0_reg_stopF @q_xn0_reg_stopF_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xg0_reg_rowR @q_xg0_reg_rowR_ok). Qed.
