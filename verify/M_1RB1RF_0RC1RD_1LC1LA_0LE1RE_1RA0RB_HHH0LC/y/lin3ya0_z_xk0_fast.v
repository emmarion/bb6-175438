(* lin3ya0_z_xk0_fast: lin3xk0_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts.
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xk0_kid lin3ya0_z_xk0_kid.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap lin3ya0_z_y03_gap.
From L3 Require lin3y03_level lin3ya0_z_y03_level.
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xk0_fast.
Local Open Scope Z_scope.
Definition q_xk0_kid_kidXL {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xk0_kid.kidXL] in lin3ya0_z_xk0_kid.kidXL in let b:=eval pattern lin3ya0_z_y03_level.commonT,lin3ya0_z_y03_gap.gapT,lin3ya0_z_y03_gap.liftT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_gapT q_y03_gap_liftT) in exact r end).
Lemma q_xk0_kid_kidXL_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xk0_kid_kidXL n0 z r=lin3ya0_z_xk0_kid.kidXL n0 z r.
Proof. unfold q_xk0_kid_kidXL,lin3ya0_z_xk0_kid.kidXL. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok;lin3ya0_width.swap @q_y03_gap_gapT @q_y03_gap_gapT_ok;lin3ya0_width.swap @q_y03_gap_liftT @q_y03_gap_liftT_ok). Qed.
