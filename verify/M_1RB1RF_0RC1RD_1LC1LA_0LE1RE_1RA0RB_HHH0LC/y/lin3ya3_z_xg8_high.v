(* lin3ya3_z_xg8_high: lin3xg8_high over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya0_z_w54_wfast.
From L3 Require lin3xe2_num lin3ya3_z_xe2_num.
From L3 Require lin3ya0_z_xe2_test lin3ya3_z_xe2_test.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow lin3ya0_z_xg8_pow.
From L3 Require Import lin3xg8_reg lin3ya0_z_xg8_reg.
From L3 Require Import lin3xg8_tac.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xg8_high lin3ya0_z_xg8_high.
Local Open Scope Z_scope.
Definition q_xe2_test_oddRowS {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xe2_test.oddRowS] in lin3ya3_z_xe2_test.oddRowS in let b:=eval pattern lin3ya0_z_w48_fast.safeE,lin3ya0_z_xe2_test.over4E,lin3ya0_z_w48_fast.underE,lin3ya0_z_w48_fast.highE,lin3ya0_z_w48_fast.zeroE in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_safeE q_xe2_test_over4E q_w48_fast_underE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_xe2_test_oddRowS_ok {wdt:lin3ya0_width.Width} (k : nat) (e : lin3w48_fast.ent) (U M X : BinNums.Z) : q_xe2_test_oddRowS k e U M X=lin3ya3_z_xe2_test.oddRowS k e U M X.
Proof. unfold q_xe2_test_oddRowS,lin3ya3_z_xe2_test.oddRowS. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_safeE @q_w48_fast_safeE_ok;lin3ya0_width.swap @q_xe2_test_over4E @q_xe2_test_over4E_ok;lin3ya0_width.swap @q_w48_fast_underE @q_w48_fast_underE_ok;lin3ya0_width.swap @q_w48_fast_highE @q_w48_fast_highE_ok;lin3ya0_width.swap @q_w48_fast_zeroE @q_w48_fast_zeroE_ok). Qed.
Definition q_xe2_num_thirdT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xe2_num.thirdT] in lin3ya3_z_xe2_num.thirdT in let b:=eval pattern lin3ya0_z_w48_fast.cutE,lin3ya3_z_xe2_test.oddRowS,lin3ya0_z_w54_wfast.evenRowE in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_xe2_test_oddRowS q_w54_wfast_evenRowE) in exact r end).
Lemma q_xe2_num_thirdT_ok {wdt:lin3ya0_width.Width} (k : nat) (X U M : BinNums.Z) (kd : lin3xe2_num.rkind) (e : lin3w48_fast.ent) : q_xe2_num_thirdT k X U M kd e=lin3ya3_z_xe2_num.thirdT k X U M kd e.
Proof. unfold q_xe2_num_thirdT,lin3ya3_z_xe2_num.thirdT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_cutE @q_w48_fast_cutE_ok;lin3ya0_width.swap @q_xe2_test_oddRowS @q_xe2_test_oddRowS_ok;lin3ya0_width.swap @q_w54_wfast_evenRowE @q_w54_wfast_evenRowE_ok). Qed.
Definition q_xe2_num_rowT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya3_z_xe2_num.rowT] in lin3ya3_z_xe2_num.rowT in let b:=eval pattern lin3ya0_z_w48_fast.cutE,lin3ya0_z_w48_fast.safeE,lin3ya3_z_xe2_test.oddRowS in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_w48_fast_safeE q_xe2_test_oddRowS) in exact r end).
Lemma q_xe2_num_rowT_ok {wdt:lin3ya0_width.Width} (k : nat) (X : BinNums.Z) (i : nat) (U M : BinNums.Z) (kd : lin3xe2_num.rkind) (e : lin3w48_fast.ent) : q_xe2_num_rowT k X i U M kd e=lin3ya3_z_xe2_num.rowT k X i U M kd e.
Proof. unfold q_xe2_num_rowT,lin3ya3_z_xe2_num.rowT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_cutE @q_w48_fast_cutE_ok;lin3ya0_width.swap @q_w48_fast_safeE @q_w48_fast_safeE_ok;lin3ya0_width.swap @q_xe2_test_oddRowS @q_xe2_test_oddRowS_ok). Qed.
Fixpoint q_xe2_num_upT {wdt:lin3ya0_width.Width} (k:nat) (X:Z) (tb:nat->lin3w48_fast.ent) (i:nat) (M:Z) (us:list (Z*lin3xe2_num.rkind)) : bool := match us with nil => true
 | (U,kd)::us' => if q_xe2_num_rowT k X i U M kd (tb (S (S i))) then q_xe2_num_upT k X tb (S i) ((U-9)/4) us' else false end.
Lemma q_xe2_num_upT_ok {wdt:lin3ya0_width.Width} k X tb tb' (H:forall j,tb j=tb' j) : forall us i M,q_xe2_num_upT k X tb i M us=lin3ya3_z_xe2_num.upT k X tb' i M us.
Proof. induction us as [|(U,kd) us IH];intros i M;[reflexivity|]. cbn [q_xe2_num_upT lin3ya3_z_xe2_num.upT]. rewrite q_xe2_num_rowT_ok,H,IH. reflexivity. Qed.
