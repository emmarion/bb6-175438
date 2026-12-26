(* lin3ya0_z_xq9_fastgen: lin3xq9_fastgen, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop.
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xg0_reg lin3ya0_z_xg0_reg.
From L3 Require lin3xp0_reg lin3ya0_z_xp0_reg.
From L3 Require lin3xq9_reg lin3ya0_z_xq9_reg.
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
From L3 Require Import lin3xq9_fastgen.
Local Open Scope Z_scope.
Definition q_xp0_reg_threeWideT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xp0_reg.threeWideT] in lin3ya0_z_xp0_reg.threeWideT in let b:=eval pattern lin3ya0_z_y03_num.ltT,lin3ya0_z_y03_num.geT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_y03_num_ltT q_y03_num_geT) in exact r end).
Lemma q_xp0_reg_threeWideT_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xp0_reg_threeWideT k Q=lin3ya0_z_xp0_reg.threeWideT k Q.
Proof. unfold q_xp0_reg_threeWideT,lin3ya0_z_xp0_reg.threeWideT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_ltT @q_y03_num_ltT_ok;lin3ya0_width.swap @q_y03_num_geT @q_y03_num_geT_ok). Qed.
Definition q_xq9_reg_foldWideR {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xq9_reg.foldWideR] in lin3ya0_z_xq9_reg.foldWideR in let b:=eval pattern lin3ya0_z_xp0_reg.threeWideT,lin3ya0_z_y03_num.rootT,lin3ya0_z_xg0_reg.rowR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xp0_reg_threeWideT q_y03_num_rootT q_xg0_reg_rowR) in exact r end).
Lemma q_xq9_reg_foldWideR_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xq9_reg_foldWideR n0 z r=lin3ya0_z_xq9_reg.foldWideR n0 z r.
Proof. unfold q_xq9_reg_foldWideR,lin3ya0_z_xq9_reg.foldWideR. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xp0_reg_threeWideT @q_xp0_reg_threeWideT_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xg0_reg_rowR @q_xg0_reg_rowR_ok). Qed.
