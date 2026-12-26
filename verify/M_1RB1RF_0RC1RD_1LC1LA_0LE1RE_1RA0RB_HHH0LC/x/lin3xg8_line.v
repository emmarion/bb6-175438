(* lin3xg8_line (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xg2_wide.lineWideF, lin3xf2_level.lineMF, lin3xe1_wire.lineXF.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  60 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3e27_geo.
From L3 Require lin3e697_power.
From L3 Require lin3e83_law.
From L3 Require lin3ex6u_base.
From L3 Require lin3ex6u_fast.
From L3 Require lin3ex6u_level.
From L3 Require lin3h98_mass.
From L3 Require lin3i04_start.
From L3 Require lin3i20_start.
From L3 Require lin3w48_c_w11_tests.
From L3 Require lin3w48_c_y01g_fast.
From L3 Require lin3w48_c_y01g_num.
From L3 Require lin3w48_c_y01h_three.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3x91_num.
From L3 Require lin3xe1_wire.
From L3 Require lin3xe5_level.
From L3 Require lin3xe5_num.
From L3 Require lin3xe5_root.
From L3 Require lin3xf2_level.
From L3 Require lin3xf2_num.
From L3 Require lin3xg2_branch.
From L3 Require lin3xg2_dates.
From L3 Require lin3xg2_level.
From L3 Require lin3xg2_num.
From L3 Require lin3xg2_wide.
From L3 Require lin3xg4_level.
From L3 Require lin3xg4_num.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_w48_c_y01g_num_meterD := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.meterD] in lin3w48_c_y01g_num.meterD in let b:=eval pattern lin3w48_pow.mulD,lin3w48_c_w11_tests.zpD in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulDq zpDq) in exact r end).
Lemma q_w48_c_y01g_num_meterD_ok (k : nat) (Q c : BinNums.Z) : q_w48_c_y01g_num_meterD k Q c=lin3w48_c_y01g_num.meterD k Q c.
Proof. unfold q_w48_c_y01g_num_meterD,lin3w48_c_y01g_num.meterD. cbv zeta. eqs ltac:(rewrite ?mulDq_ok,?zpDq_ok). Qed.
Definition q_w48_c_y01g_num_overT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.overT] in lin3w48_c_y01g_num.overT in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_y01g_num.meterD in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulUq q_w48_c_y01g_num_meterD) in exact r end).
Lemma q_w48_c_y01g_num_overT_ok (k : nat) (Q c a : BinNums.Z) : q_w48_c_y01g_num_overT k Q c a=lin3w48_c_y01g_num.overT k Q c a.
Proof. unfold q_w48_c_y01g_num_overT,lin3w48_c_y01g_num.overT. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_c_y01g_num_meterD_ok). Qed.
Definition q_w48_c_y01g_num_oneT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.oneT] in lin3w48_c_y01g_num.oneT in let b:=eval pattern lin3w48_c_y01g_num.overT in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_overT) in exact r end).
Lemma q_w48_c_y01g_num_oneT_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01g_num_oneT k Q=lin3w48_c_y01g_num.oneT k Q.
Proof. unfold q_w48_c_y01g_num_oneT,lin3w48_c_y01g_num.oneT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_w48_c_y01g_num_meterU := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.meterU] in lin3w48_c_y01g_num.meterU in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulUq zpUq) in exact r end).
Lemma q_w48_c_y01g_num_meterU_ok (k : nat) (Q c : BinNums.Z) : q_w48_c_y01g_num_meterU k Q c=lin3w48_c_y01g_num.meterU k Q c.
Proof. unfold q_w48_c_y01g_num_meterU,lin3w48_c_y01g_num.meterU. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok). Qed.
Definition q_w48_c_y01g_num_underT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.underT] in lin3w48_c_y01g_num.underT in let b:=eval pattern lin3w48_c_y01g_num.meterU,lin3w48_pow.mulD in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_meterU mulDq) in exact r end).
Lemma q_w48_c_y01g_num_underT_ok (k : nat) (Q c a : BinNums.Z) : q_w48_c_y01g_num_underT k Q c a=lin3w48_c_y01g_num.underT k Q c a.
Proof. unfold q_w48_c_y01g_num_underT,lin3w48_c_y01g_num.underT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_meterU_ok,?mulDq_ok). Qed.
Definition q_w48_c_y01g_num_twoT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.twoT] in lin3w48_c_y01g_num.twoT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_w48_c_y01g_num_twoT_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01g_num_twoT k Q=lin3w48_c_y01g_num.twoT k Q.
Proof. unfold q_w48_c_y01g_num_twoT,lin3w48_c_y01g_num.twoT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_w48_c_y01g_num_fourT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.fourT] in lin3w48_c_y01g_num.fourT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_w48_c_y01g_num_fourT_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01g_num_fourT k Q=lin3w48_c_y01g_num.fourT k Q.
Proof. unfold q_w48_c_y01g_num_fourT,lin3w48_c_y01g_num.fourT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_w48_c_y01g_num_shortT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.shortT] in lin3w48_c_y01g_num.shortT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_w48_c_y01g_num_shortT_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01g_num_shortT k Q=lin3w48_c_y01g_num.shortT k Q.
Proof. unfold q_w48_c_y01g_num_shortT,lin3w48_c_y01g_num.shortT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_w48_c_y01g_num_fullT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.fullT] in lin3w48_c_y01g_num.fullT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_w48_c_y01g_num_fullT_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01g_num_fullT k Q=lin3w48_c_y01g_num.fullT k Q.
Proof. unfold q_w48_c_y01g_num_fullT,lin3w48_c_y01g_num.fullT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_w48_c_y01g_num_liftT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.liftT] in lin3w48_c_y01g_num.liftT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_w48_c_y01g_num_liftT_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01g_num_liftT k Q=lin3w48_c_y01g_num.liftT k Q.
Proof. unfold q_w48_c_y01g_num_liftT,lin3w48_c_y01g_num.liftT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_w48_c_y01h_three_threeT := ltac:(let b:=eval cbv delta [lin3w48_c_y01h_three.threeT] in lin3w48_c_y01h_three.threeT in let b:=eval pattern lin3w48_c_y01g_num.underT,lin3w48_c_y01g_num.overT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underT q_w48_c_y01g_num_overT) in exact r end).
Lemma q_w48_c_y01h_three_threeT_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01h_three_threeT k Q=lin3w48_c_y01h_three.threeT k Q.
Proof. unfold q_w48_c_y01h_three_threeT,lin3w48_c_y01h_three.threeT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underT_ok,?q_w48_c_y01g_num_overT_ok). Qed.
Definition q_ex6u_base_stopT := ltac:(let b:=eval cbv delta [lin3ex6u_base.stopT] in lin3ex6u_base.stopT in let b:=eval pattern lin3w48_c_y01g_num.oneT,lin3w48_c_y01g_num.twoT,lin3w48_c_y01g_num.fourT,lin3w48_c_y01g_num.shortT,lin3w48_c_y01g_num.fullT,lin3w48_c_y01g_num.liftT,lin3w48_c_y01h_three.threeT in b in match b with ?G _ _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_oneT q_w48_c_y01g_num_twoT q_w48_c_y01g_num_fourT q_w48_c_y01g_num_shortT q_w48_c_y01g_num_fullT q_w48_c_y01g_num_liftT q_w48_c_y01h_three_threeT) in exact r end).
Lemma q_ex6u_base_stopT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_ex6u_base_stopT N r=lin3ex6u_base.stopT N r.
Proof. unfold q_ex6u_base_stopT,lin3ex6u_base.stopT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_oneT_ok,?q_w48_c_y01g_num_twoT_ok,?q_w48_c_y01g_num_fourT_ok,?q_w48_c_y01g_num_shortT_ok,?q_w48_c_y01g_num_fullT_ok,?q_w48_c_y01g_num_liftT_ok,?q_w48_c_y01h_three_threeT_ok). Qed.
Definition q_w48_c_y01g_num_turnT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.turnT] in lin3w48_c_y01g_num.turnT in let b:=eval pattern lin3w48_c_y01g_num.overT,lin3w48_c_y01g_num.underT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_overT q_w48_c_y01g_num_underT) in exact r end).
Lemma q_w48_c_y01g_num_turnT_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01g_num_turnT k Q=lin3w48_c_y01g_num.turnT k Q.
Proof. unfold q_w48_c_y01g_num_turnT,lin3w48_c_y01g_num.turnT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_overT_ok,?q_w48_c_y01g_num_underT_ok). Qed.
Definition q_w48_c_y01g_num_baseD := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.baseD] in lin3w48_c_y01g_num.baseD in let b:=eval pattern lin3w48_pow.mulD in b in match b with ?G _ => let r:=eval cbv beta in (G mulDq) in exact r end).
Lemma q_w48_c_y01g_num_baseD_ok (k : nat) (a : BinNums.Z) : q_w48_c_y01g_num_baseD k a=lin3w48_c_y01g_num.baseD k a.
Proof. unfold q_w48_c_y01g_num_baseD,lin3w48_c_y01g_num.baseD. cbv zeta. eqs ltac:(rewrite ?mulDq_ok). Qed.
Definition q_w48_c_y01g_num_zeroT0 := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.zeroT0] in lin3w48_c_y01g_num.zeroT0 in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3w48_c_y01g_num.baseD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq zpUq q_w48_c_y01g_num_baseD) in exact r end).
Lemma q_w48_c_y01g_num_zeroT0_ok (k : nat) (Q : BinNums.Z) : q_w48_c_y01g_num_zeroT0 k Q=lin3w48_c_y01g_num.zeroT0 k Q.
Proof. unfold q_w48_c_y01g_num_zeroT0,lin3w48_c_y01g_num.zeroT0. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?q_w48_c_y01g_num_baseD_ok). Qed.
Definition q_w48_c_y01g_num_pairU := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.pairU] in lin3w48_c_y01g_num.pairU in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulUq zpUq) in exact r end).
Lemma q_w48_c_y01g_num_pairU_ok (e c : BinNums.Z) : q_w48_c_y01g_num_pairU e c=lin3w48_c_y01g_num.pairU e c.
Proof. unfold q_w48_c_y01g_num_pairU,lin3w48_c_y01g_num.pairU. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok). Qed.
Definition q_w48_c_y01g_num_underRT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.underRT] in lin3w48_c_y01g_num.underRT in let b:=eval pattern lin3w48_c_y01g_num.pairU,lin3w48_c_y01g_num.baseD in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_pairU q_w48_c_y01g_num_baseD) in exact r end).
Lemma q_w48_c_y01g_num_underRT_ok (k : nat) (a c : BinNums.Z) : q_w48_c_y01g_num_underRT k a c=lin3w48_c_y01g_num.underRT k a c.
Proof. unfold q_w48_c_y01g_num_underRT,lin3w48_c_y01g_num.underRT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_pairU_ok,?q_w48_c_y01g_num_baseD_ok). Qed.
Definition q_w48_c_y01g_num_baseU := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.baseU] in lin3w48_c_y01g_num.baseU in let b:=eval pattern lin3w48_pow.mulU in b in match b with ?G _ => let r:=eval cbv beta in (G mulUq) in exact r end).
Lemma q_w48_c_y01g_num_baseU_ok (k : nat) (a : BinNums.Z) : q_w48_c_y01g_num_baseU k a=lin3w48_c_y01g_num.baseU k a.
Proof. unfold q_w48_c_y01g_num_baseU,lin3w48_c_y01g_num.baseU. cbv zeta. eqs ltac:(rewrite ?mulUq_ok). Qed.
Definition q_w48_c_y01g_num_pairD := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.pairD] in lin3w48_c_y01g_num.pairD in let b:=eval pattern lin3w48_pow.mulD,lin3w48_c_w11_tests.zpD in b in match b with ?G _ _ => let r:=eval cbv beta in (G mulDq zpDq) in exact r end).
Lemma q_w48_c_y01g_num_pairD_ok (e c : BinNums.Z) : q_w48_c_y01g_num_pairD e c=lin3w48_c_y01g_num.pairD e c.
Proof. unfold q_w48_c_y01g_num_pairD,lin3w48_c_y01g_num.pairD. cbv zeta. eqs ltac:(rewrite ?mulDq_ok,?zpDq_ok). Qed.
Definition q_xg4_num_mergeT := ltac:(let b:=eval cbv delta [lin3xg4_num.mergeT] in lin3xg4_num.mergeT in let b:=eval pattern lin3w48_c_y01g_num.underRT,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underRT q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD) in exact r end).
Lemma q_xg4_num_mergeT_ok (k : nat) (a : BinNums.Z) : q_xg4_num_mergeT k a=lin3xg4_num.mergeT k a.
Proof. unfold q_xg4_num_mergeT,lin3xg4_num.mergeT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underRT_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok). Qed.
Definition q_xg2_wide_mergeB := ltac:(let b:=eval cbv delta [lin3xg2_wide.mergeB] in lin3xg2_wide.mergeB in let b:=eval pattern lin3ex6u_base.stopT,lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3xg4_num.mergeT in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_xg4_num_mergeT) in exact r end).
Lemma q_xg2_wide_mergeB_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xg2_wide_mergeB N r=lin3xg2_wide.mergeB N r.
Proof. unfold q_xg2_wide_mergeB,lin3xg2_wide.mergeB. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_xg4_num_mergeT_ok). Qed.
Definition q_ex6u_fast_tightE := ltac:(let b:=eval cbv delta [lin3ex6u_fast.tightE] in lin3ex6u_fast.tightE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_fast.gUe,lin3w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_fast_gUe mulDq) in exact r end).
Lemma q_ex6u_fast_tightE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_ex6u_fast_tightE e U I X=lin3ex6u_fast.tightE e U I X.
Proof. unfold q_ex6u_fast_tightE,lin3ex6u_fast.tightE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_fast_gUe_ok,?mulDq_ok). Qed.
Definition q_ex6u_fast_cornE := ltac:(let b:=eval cbv delta [lin3ex6u_fast.cornE] in lin3ex6u_fast.cornE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.powU,lin3w48_fast.gUe,lin3w48_pow.mulD in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G mulUq powUq q_w48_fast_gUe mulDq) in exact r end).
Lemma q_ex6u_fast_cornE_ok (j : nat) (e e2 : lin3w48_fast.ent) (U I X : BinNums.Z) : q_ex6u_fast_cornE j e e2 U I X=lin3ex6u_fast.cornE j e e2 U I X.
Proof. unfold q_ex6u_fast_cornE,lin3ex6u_fast.cornE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?powUq_ok,?q_w48_fast_gUe_ok,?mulDq_ok). Qed.
Definition q_ex6u_fast_highLE := ltac:(let b:=eval cbv delta [lin3ex6u_fast.highLE] in lin3ex6u_fast.highLE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.mulD,lin3w48_fast.gDe in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq mulDq q_w48_fast_gDe) in exact r end).
Lemma q_ex6u_fast_highLE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_ex6u_fast_highLE e U I X=lin3ex6u_fast.highLE e U I X.
Proof. unfold q_ex6u_fast_highLE,lin3ex6u_fast.highLE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?mulDq_ok,?q_w48_fast_gDe_ok). Qed.
Definition q_ex6u_fast_zeroLE := ltac:(let b:=eval cbv delta [lin3ex6u_fast.zeroLE] in lin3ex6u_fast.zeroLE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_c_w11_tests.zpU,lin3w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq zpUq mulDq) in exact r end).
Lemma q_ex6u_fast_zeroLE_ok (e : lin3w48_fast.ent) (U X : BinNums.Z) : q_ex6u_fast_zeroLE e U X=lin3ex6u_fast.zeroLE e U X.
Proof. unfold q_ex6u_fast_zeroLE,lin3ex6u_fast.zeroLE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?zpUq_ok,?mulDq_ok). Qed.
Definition q_xe5_num_cutF1 (X:Z) (e:lin3w48_fast.ent) (u mu:Z) : bool := if 4<=?u then
  (let hm:=shareD (lin3w48_fast.eMD e) (u/2) in let hl:=shareD (lin3w48_fast.eLD e) (u-u/2) in
   let hi:=fun I => if 0<=?X then lin3w48_fast.leZ (mulUq (16336,4) (lin3w48_fast.eTU e)) (mulDq (mulDq (hm I) (hl (u-I))) (lin3w48_fast.eKL e)) else false in
   if (if hi (u/2) then (if hi (u/2-1) then true else hi (u/2-2)) else false) then q_ex6u_fast_zeroLE e mu X else false) else false.
Lemma q_xe5_num_cutF1_ok X e u mu : q_xe5_num_cutF1 X e u mu=lin3xe5_num.cutF1 X e u mu.
Proof.
 unfold q_xe5_num_cutF1,lin3xe5_num.cutF1,lin3ex6u_fast.highLE,lin3w48_fast.gDe. cbv zeta beta. rewrite q_ex6u_fast_zeroLE_ok,!mulUq_ok,!mulDq_ok,!shareD_ok. destruct (4<=?u);reflexivity.
Qed.
Definition q_xg2_dates_numsDF := ltac:(let b:=eval cbv delta [lin3xg2_dates.numsDF] in lin3xg2_dates.numsDF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3ex6u_fast.tightE,lin3ex6u_fast.cornE,lin3xe5_num.cutF1 in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_ex6u_fast_cornE q_xe5_num_cutF1) in exact r end).
Lemma q_xg2_dates_numsDF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_xg2_dates_numsDF ka M c X m hx qx D=lin3xg2_dates.numsDF ka M c X m hx qx D.
Proof. unfold q_xg2_dates_numsDF,lin3xg2_dates.numsDF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_getE_ok,?q_ex6u_fast_tightE_ok,?q_ex6u_fast_cornE_ok,?q_xe5_num_cutF1_ok). Qed.
Definition q_xg2_dates_rowsDF := ltac:(let b:=eval cbv delta [lin3xg2_dates.rowsDF] in lin3xg2_dates.rowsDF in let b:=eval pattern lin3xg2_dates.numsDF in b in match b with ?G _ => let r:=eval cbv beta in (G q_xg2_dates_numsDF) in exact r end).
Lemma q_xg2_dates_rowsDF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_xg2_dates_rowsDF ka M c X m hx qx D C Q=lin3xg2_dates.rowsDF ka M c X m hx qx D C Q.
Proof. unfold q_xg2_dates_rowsDF,lin3xg2_dates.rowsDF. cbv zeta. eqs ltac:(rewrite ?q_xg2_dates_numsDF_ok). Qed.
Definition q_xg2_level_baseG := ltac:(let b:=eval cbv delta [lin3xg2_level.baseG] in lin3xg2_level.baseG in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0 in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0) in exact r end).
Lemma q_xg2_level_baseG_ok (tab tab' root root':nat->lin3ex6u_base.LineLevel->bool) (H:forall N r,tab N r=tab' N r) (R:forall N r,root N r=root' N r) N r : q_xg2_level_baseG tab root N r=lin3xg2_level.baseG tab' root' N r.
Proof. unfold q_xg2_level_baseG,lin3xg2_level.baseG. rewrite q_w48_c_y01g_num_turnT_ok,q_w48_c_y01g_num_zeroT0_ok,H,R. reflexivity. Qed.
Definition q_xg2_level_lineTG (tab root:nat->lin3ex6u_base.LineLevel->bool) N r := if lin3ex6u_base.stopT N r then q_xg2_level_baseG tab root N r else false.
Lemma q_xg2_level_lineTG_ok (tab tab' root root':nat->lin3ex6u_base.LineLevel->bool) (H:forall N r,tab N r=tab' N r) (R:forall N r,root N r=root' N r) N r : q_xg2_level_lineTG tab root N r=lin3xg2_level.lineTG tab' root' N r.
Proof. unfold q_xg2_level_lineTG,lin3xg2_level.lineTG. rewrite (q_xg2_level_baseG_ok tab tab' root root' H R). reflexivity. Qed.
Definition q_xg2_level_fourPassG (tab root:nat->lin3ex6u_base.LineLevel->bool) N r := if q_w48_c_y01g_num_fourT (lin3e221_loop.level N) (lin3ex6u_base.lQ r) then q_xg2_level_baseG tab root N (lin3xe1_wire.asPass r) else false.
Lemma q_xg2_level_fourPassG_ok (tab tab' root root':nat->lin3ex6u_base.LineLevel->bool) (H:forall N r,tab N r=tab' N r) (R:forall N r,root N r=root' N r) N r : q_xg2_level_fourPassG tab root N r=lin3xg2_level.fourPassG tab' root' N r.
Proof. unfold q_xg2_level_fourPassG,lin3xg2_level.fourPassG. rewrite q_w48_c_y01g_num_fourT_ok,(q_xg2_level_baseG_ok tab tab' root root' H R). reflexivity. Qed.
Definition q_xg2_level_lineG := ltac:(let b:=eval cbv delta [lin3xg2_level.lineG] in lin3xg2_level.lineG in let b:=eval pattern lin3xg2_level.lineTG,lin3xg2_level.fourPassG in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xg2_level_lineTG q_xg2_level_fourPassG) in exact r end).
Lemma q_xg2_level_lineG_ok (tab tab' root root':nat->lin3ex6u_base.LineLevel->bool) (H:forall N r,tab N r=tab' N r) (R:forall N r,root N r=root' N r) N r : q_xg2_level_lineG tab root N r=lin3xg2_level.lineG tab' root' N r.
Proof. unfold q_xg2_level_lineG,lin3xg2_level.lineG. rewrite (q_xg2_level_lineTG_ok tab tab' root root' H R),(q_xg2_level_fourPassG_ok tab tab' root root' H R). reflexivity. Qed.
Definition q_w48_c_y01g_num_evenT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.evenT] in lin3w48_c_y01g_num.evenT in let b:=eval pattern lin3w48_c_y01g_num.pairU,lin3w48_c_y01g_num.baseD,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_pairU q_w48_c_y01g_num_baseD q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD) in exact r end).
Lemma q_w48_c_y01g_num_evenT_ok (k : nat) (a : BinNums.Z) : q_w48_c_y01g_num_evenT k a=lin3w48_c_y01g_num.evenT k a.
Proof. unfold q_w48_c_y01g_num_evenT,lin3w48_c_y01g_num.evenT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_pairU_ok,?q_w48_c_y01g_num_baseD_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok). Qed.
Definition q_w48_c_y01g_num_oddT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.oddT] in lin3w48_c_y01g_num.oddT in let b:=eval pattern lin3w48_c_y01g_num.pairU,lin3w48_c_y01g_num.baseD,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_pairU q_w48_c_y01g_num_baseD q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD) in exact r end).
Lemma q_w48_c_y01g_num_oddT_ok (k : nat) (a : BinNums.Z) : q_w48_c_y01g_num_oddT k a=lin3w48_c_y01g_num.oddT k a.
Proof. unfold q_w48_c_y01g_num_oddT,lin3w48_c_y01g_num.oddT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_pairU_ok,?q_w48_c_y01g_num_baseD_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok). Qed.
Definition q_x91_num_sharpT := ltac:(let b:=eval cbv delta [lin3x91_num.sharpT] in lin3x91_num.sharpT in let b:=eval pattern lin3w48_c_y01g_num.pairU,lin3w48_c_y01g_num.baseD,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_pairU q_w48_c_y01g_num_baseD q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD) in exact r end).
Lemma q_x91_num_sharpT_ok (k : nat) (a : BinNums.Z) : q_x91_num_sharpT k a=lin3x91_num.sharpT k a.
Proof. unfold q_x91_num_sharpT,lin3x91_num.sharpT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_pairU_ok,?q_w48_c_y01g_num_baseD_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok). Qed.
Definition q_x91_num_oddT := ltac:(let b:=eval cbv delta [lin3x91_num.oddT] in lin3x91_num.oddT in let b:=eval pattern lin3w48_c_y01g_num.oddT,lin3x91_num.sharpT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_oddT q_x91_num_sharpT) in exact r end).
Lemma q_x91_num_oddT_ok (k : nat) (a : BinNums.Z) : q_x91_num_oddT k a=lin3x91_num.oddT k a.
Proof. unfold q_x91_num_oddT,lin3x91_num.oddT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_oddT_ok,?q_x91_num_sharpT_ok). Qed.
Definition q_x91_num_rootT := ltac:(let b:=eval cbv delta [lin3x91_num.rootT] in lin3x91_num.rootT in let b:=eval pattern lin3w48_c_y01g_num.evenT,lin3x91_num.oddT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_evenT q_x91_num_oddT) in exact r end).
Lemma q_x91_num_rootT_ok (k : nat) (m : BinNums.Z) (t0 : nat) : q_x91_num_rootT k m t0=lin3x91_num.rootT k m t0.
Proof. unfold q_x91_num_rootT,lin3x91_num.rootT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_evenT_ok,?q_x91_num_oddT_ok). Qed.
Definition q_w48_c_y01g_num_beforeT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.beforeT] in lin3w48_c_y01g_num.beforeT in let b:=eval pattern lin3w48_c_y01g_num.pairU,lin3w48_c_y01g_num.baseD in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_pairU q_w48_c_y01g_num_baseD) in exact r end).
Lemma q_w48_c_y01g_num_beforeT_ok (k : nat) (a : BinNums.Z) : q_w48_c_y01g_num_beforeT k a=lin3w48_c_y01g_num.beforeT k a.
Proof. unfold q_w48_c_y01g_num_beforeT,lin3w48_c_y01g_num.beforeT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_pairU_ok,?q_w48_c_y01g_num_baseD_ok). Qed.
Definition q_w48_c_y01g_num_leanT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.leanT] in lin3w48_c_y01g_num.leanT in let b:=eval pattern lin3w48_c_y01g_num.beforeT,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD,lin3w48_c_y01g_num.underRT in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_beforeT q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD q_w48_c_y01g_num_underRT) in exact r end).
Lemma q_w48_c_y01g_num_leanT_ok (k : nat) (a : BinNums.Z) : q_w48_c_y01g_num_leanT k a=lin3w48_c_y01g_num.leanT k a.
Proof. unfold q_w48_c_y01g_num_leanT,lin3w48_c_y01g_num.leanT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_beforeT_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok,?q_w48_c_y01g_num_underRT_ok). Qed.
Definition q_xe5_root_underE := ltac:(let b:=eval cbv delta [lin3xe5_root.underE] in lin3xe5_root.underE in let b:=eval pattern lin3w48_c_y01g_num.underRT in b in match b with ?G _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_underRT) in exact r end).
Lemma q_xe5_root_underE_ok (k : nat) (a : BinNums.Z) : q_xe5_root_underE k a=lin3xe5_root.underE k a.
Proof. unfold q_xe5_root_underE,lin3xe5_root.underE. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_underRT_ok). Qed.
Definition q_xe5_root_emptyT32 := ltac:(let b:=eval cbv delta [lin3xe5_root.emptyT32] in lin3xe5_root.emptyT32 in let b:=eval pattern lin3w48_c_y01g_num.beforeT,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD,lin3xe5_root.underE in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_beforeT q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD q_xe5_root_underE) in exact r end).
Lemma q_xe5_root_emptyT32_ok (k : nat) (a : BinNums.Z) : q_xe5_root_emptyT32 k a=lin3xe5_root.emptyT32 k a.
Proof. unfold q_xe5_root_emptyT32,lin3xe5_root.emptyT32. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_beforeT_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok,?q_xe5_root_underE_ok). Qed.
Definition q_xe5_level_rootT32 := ltac:(let b:=eval cbv delta [lin3xe5_level.rootT32] in lin3xe5_level.rootT32 in let b:=eval pattern lin3x91_num.rootT,lin3w48_c_y01g_num.leanT,lin3xe5_root.emptyT32 in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_x91_num_rootT q_w48_c_y01g_num_leanT q_xe5_root_emptyT32) in exact r end).
Lemma q_xe5_level_rootT32_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xe5_level_rootT32 N r=lin3xe5_level.rootT32 N r.
Proof. unfold q_xe5_level_rootT32,lin3xe5_level.rootT32. cbv zeta. eqs ltac:(rewrite ?q_x91_num_rootT_ok,?q_w48_c_y01g_num_leanT_ok,?q_xe5_root_emptyT32_ok). Qed.
Lemma onRow_ext rows rows' : (forall ka M c X m hx qx D C Q,rows ka M c X m hx qx D C Q=rows' ka M c X m hx qx D C Q) -> forall N r,lin3xg2_dates.onRow rows N r=lin3xg2_dates.onRow rows' N r.
Proof. intros H N r. unfold lin3xg2_dates.onRow. apply H. Qed.
Definition q_xg2_dates_lineDatesF := q_xg2_level_lineG (lin3xg2_dates.onRow q_xg2_dates_rowsDF) q_xe5_level_rootT32.
Lemma q_xg2_dates_lineDatesF_ok N r : q_xg2_dates_lineDatesF N r=lin3xg2_dates.lineDatesF N r.
Proof. unfold q_xg2_dates_lineDatesF,lin3xg2_dates.lineDatesF. apply q_xg2_level_lineG_ok;[apply onRow_ext;exact q_xg2_dates_rowsDF_ok|exact q_xe5_level_rootT32_ok]. Qed.
Definition q_xg2_wide_lineWideF := lin3xg2_branch.extG lin3xg2_wide.mergeSel (fun r=>r) q_xg2_wide_mergeB (lin3xg2_dates.onRow q_xg2_dates_rowsDF) q_xg2_dates_lineDatesF.
Lemma q_xg2_wide_lineWideF_ok N r : q_xg2_wide_lineWideF N r=lin3xg2_wide.lineWideF N r.
Proof. unfold q_xg2_wide_lineWideF,lin3xg2_wide.lineWideF,lin3xg2_branch.extG. rewrite q_xg2_wide_mergeB_ok,(onRow_ext _ _ q_xg2_dates_rowsDF_ok),q_xg2_dates_lineDatesF_ok. reflexivity. Qed.
Definition q_xe5_level_rootsT32 := ltac:(let b:=eval cbv delta [lin3xe5_level.rootsT32] in lin3xe5_level.rootsT32 in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3xe5_level.rootT32 in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_xe5_level_rootT32) in exact r end).
Lemma q_xe5_level_rootsT32_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xe5_level_rootsT32 N r=lin3xe5_level.rootsT32 N r.
Proof. unfold q_xe5_level_rootsT32,lin3xe5_level.rootsT32. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_xe5_level_rootT32_ok). Qed.
Definition q_xe5_num_numsF1 := ltac:(let b:=eval cbv delta [lin3xe5_num.numsF1] in lin3xe5_num.numsF1 in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3ex6u_fast.tightE,lin3ex6u_fast.cornE,lin3xe5_num.cutF1 in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_ex6u_fast_cornE q_xe5_num_cutF1) in exact r end).
Lemma q_xe5_num_numsF1_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_xe5_num_numsF1 ka M c X m hx qx D=lin3xe5_num.numsF1 ka M c X m hx qx D.
Proof. unfold q_xe5_num_numsF1,lin3xe5_num.numsF1. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_getE_ok,?q_ex6u_fast_tightE_ok,?q_ex6u_fast_cornE_ok,?q_xe5_num_cutF1_ok). Qed.
Definition q_xf2_num_rowsMF := ltac:(let b:=eval cbv delta [lin3xf2_num.rowsMF] in lin3xf2_num.rowsMF in let b:=eval pattern lin3xe5_num.numsF1 in b in match b with ?G _ => let r:=eval cbv beta in (G q_xe5_num_numsF1) in exact r end).
Lemma q_xf2_num_rowsMF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_xf2_num_rowsMF ka M c X m hx qx D C Q=lin3xf2_num.rowsMF ka M c X m hx qx D C Q.
Proof. unfold q_xf2_num_rowsMF,lin3xf2_num.rowsMF. cbv zeta. eqs ltac:(rewrite ?q_xe5_num_numsF1_ok). Qed.
Definition q_xf2_level_baseMF := ltac:(let b:=eval cbv delta [lin3xf2_level.baseMF] in lin3xf2_level.baseMF in let b:=eval pattern lin3xe5_level.rootsT32,lin3xf2_num.rowsMF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_xe5_level_rootsT32 q_xf2_num_rowsMF) in exact r end).
Lemma q_xf2_level_baseMF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf2_level_baseMF N r=lin3xf2_level.baseMF N r.
Proof. unfold q_xf2_level_baseMF,lin3xf2_level.baseMF. cbv zeta. eqs ltac:(rewrite ?q_xe5_level_rootsT32_ok,?q_xf2_num_rowsMF_ok). Qed.
Definition q_xf2_level_lineMF := ltac:(let b:=eval cbv delta [lin3xf2_level.lineMF] in lin3xf2_level.lineMF in let b:=eval pattern lin3ex6u_base.stopT,lin3xf2_level.baseMF,lin3w48_c_y01g_num.fourT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_xf2_level_baseMF q_w48_c_y01g_num_fourT) in exact r end).
Lemma q_xf2_level_lineMF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xf2_level_lineMF N r=lin3xf2_level.lineMF N r.
Proof. unfold q_xf2_level_lineMF,lin3xf2_level.lineMF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_xf2_level_baseMF_ok,?q_w48_c_y01g_num_fourT_ok). Qed.
Definition q_w48_c_y01g_num_emptyT := ltac:(let b:=eval cbv delta [lin3w48_c_y01g_num.emptyT] in lin3w48_c_y01g_num.emptyT in let b:=eval pattern lin3w48_c_y01g_num.beforeT,lin3w48_c_y01g_num.baseU,lin3w48_c_y01g_num.pairD,lin3w48_c_y01g_num.underRT in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_beforeT q_w48_c_y01g_num_baseU q_w48_c_y01g_num_pairD q_w48_c_y01g_num_underRT) in exact r end).
Lemma q_w48_c_y01g_num_emptyT_ok (k : nat) (a : BinNums.Z) : q_w48_c_y01g_num_emptyT k a=lin3w48_c_y01g_num.emptyT k a.
Proof. unfold q_w48_c_y01g_num_emptyT,lin3w48_c_y01g_num.emptyT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_beforeT_ok,?q_w48_c_y01g_num_baseU_ok,?q_w48_c_y01g_num_pairD_ok,?q_w48_c_y01g_num_underRT_ok). Qed.
Definition q_ex6u_level_rootT := ltac:(let b:=eval cbv delta [lin3ex6u_level.rootT] in lin3ex6u_level.rootT in let b:=eval pattern lin3x91_num.rootT,lin3w48_c_y01g_num.leanT,lin3w48_c_y01g_num.emptyT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_x91_num_rootT q_w48_c_y01g_num_leanT q_w48_c_y01g_num_emptyT) in exact r end).
Lemma q_ex6u_level_rootT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_ex6u_level_rootT N r=lin3ex6u_level.rootT N r.
Proof. unfold q_ex6u_level_rootT,lin3ex6u_level.rootT. cbv zeta. eqs ltac:(rewrite ?q_x91_num_rootT_ok,?q_w48_c_y01g_num_leanT_ok,?q_w48_c_y01g_num_emptyT_ok). Qed.
Definition q_ex6u_level_rootsT := ltac:(let b:=eval cbv delta [lin3ex6u_level.rootsT] in lin3ex6u_level.rootsT in let b:=eval pattern lin3w48_c_y01g_num.turnT,lin3w48_c_y01g_num.zeroT0,lin3ex6u_level.rootT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_turnT q_w48_c_y01g_num_zeroT0 q_ex6u_level_rootT) in exact r end).
Lemma q_ex6u_level_rootsT_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_ex6u_level_rootsT N r=lin3ex6u_level.rootsT N r.
Proof. unfold q_ex6u_level_rootsT,lin3ex6u_level.rootsT. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_turnT_ok,?q_w48_c_y01g_num_zeroT0_ok,?q_ex6u_level_rootT_ok). Qed.
Definition q_ex6u_fast_cutF (X:Z) (e:lin3w48_fast.ent) (u mu:Z) : bool := if 4<=?u then
  (let hm:=shareD (lin3w48_fast.eMD e) (u/2) in let hl:=shareD (lin3w48_fast.eLD e) (u-u/2) in
   let hi:=fun I => if 0<=?X then lin3w48_fast.leZ (mulUq (16336,4) (lin3w48_fast.eTU e)) (mulDq (mulDq (hm I) (hl (u-I))) (lin3w48_fast.eKL e)) else false in
   if (if hi (u/2) then hi (u/2-2) else false) then q_ex6u_fast_zeroLE e mu X else false) else false.
Lemma q_ex6u_fast_cutF_ok X e u mu : q_ex6u_fast_cutF X e u mu=lin3ex6u_fast.cutF X e u mu.
Proof.
 unfold q_ex6u_fast_cutF,lin3ex6u_fast.cutF,lin3ex6u_fast.highLE,lin3w48_fast.gDe. cbv zeta beta. rewrite q_ex6u_fast_zeroLE_ok,!mulUq_ok,!mulDq_ok,!shareD_ok. destruct (4<=?u);reflexivity.
Qed.
Definition q_ex6u_fast_numsF := ltac:(let b:=eval cbv delta [lin3ex6u_fast.numsF] in lin3ex6u_fast.numsF in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3ex6u_fast.tightE,lin3ex6u_fast.cornE,lin3ex6u_fast.cutF in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_ex6u_fast_tightE q_ex6u_fast_cornE q_ex6u_fast_cutF) in exact r end).
Lemma q_ex6u_fast_numsF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) : q_ex6u_fast_numsF ka M c X m hx qx D=lin3ex6u_fast.numsF ka M c X m hx qx D.
Proof. unfold q_ex6u_fast_numsF,lin3ex6u_fast.numsF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_table_ok,?q_w48_fast_getE_ok,?q_ex6u_fast_tightE_ok,?q_ex6u_fast_cornE_ok,?q_ex6u_fast_cutF_ok). Qed.
Definition q_ex6u_fast_rowsF := ltac:(let b:=eval cbv delta [lin3ex6u_fast.rowsF] in lin3ex6u_fast.rowsF in let b:=eval pattern lin3ex6u_fast.numsF in b in match b with ?G _ => let r:=eval cbv beta in (G q_ex6u_fast_numsF) in exact r end).
Lemma q_ex6u_fast_rowsF_ok (ka M c : nat) (X m hx qx : BinNums.Z) (D : list BinNums.Z) (C Q : BinNums.Z) : q_ex6u_fast_rowsF ka M c X m hx qx D C Q=lin3ex6u_fast.rowsF ka M c X m hx qx D C Q.
Proof. unfold q_ex6u_fast_rowsF,lin3ex6u_fast.rowsF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_fast_numsF_ok). Qed.
Definition q_ex6u_fast_tableF := ltac:(let b:=eval cbv delta [lin3ex6u_fast.tableF] in lin3ex6u_fast.tableF in let b:=eval pattern lin3ex6u_fast.rowsF in b in match b with ?G _ => let r:=eval cbv beta in (G q_ex6u_fast_rowsF) in exact r end).
Lemma q_ex6u_fast_tableF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_ex6u_fast_tableF N r=lin3ex6u_fast.tableF N r.
Proof. unfold q_ex6u_fast_tableF,lin3ex6u_fast.tableF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_fast_rowsF_ok). Qed.
Definition q_ex6u_level_baseF := ltac:(let b:=eval cbv delta [lin3ex6u_level.baseF] in lin3ex6u_level.baseF in let b:=eval pattern lin3ex6u_level.rootsT,lin3ex6u_fast.tableF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_level_rootsT q_ex6u_fast_tableF) in exact r end).
Lemma q_ex6u_level_baseF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_ex6u_level_baseF N r=lin3ex6u_level.baseF N r.
Proof. unfold q_ex6u_level_baseF,lin3ex6u_level.baseF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_level_rootsT_ok,?q_ex6u_fast_tableF_ok). Qed.
Definition q_ex6u_level_lineF := ltac:(let b:=eval cbv delta [lin3ex6u_level.lineF] in lin3ex6u_level.lineF in let b:=eval pattern lin3ex6u_base.stopT,lin3ex6u_level.baseF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_base_stopT q_ex6u_level_baseF) in exact r end).
Lemma q_ex6u_level_lineF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_ex6u_level_lineF N r=lin3ex6u_level.lineF N r.
Proof. unfold q_ex6u_level_lineF,lin3ex6u_level.lineF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_base_stopT_ok,?q_ex6u_level_baseF_ok). Qed.
Definition q_xe1_wire_fourPassF := ltac:(let b:=eval cbv delta [lin3xe1_wire.fourPassF] in lin3xe1_wire.fourPassF in let b:=eval pattern lin3w48_c_y01g_num.fourT,lin3ex6u_level.baseF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_w48_c_y01g_num_fourT q_ex6u_level_baseF) in exact r end).
Lemma q_xe1_wire_fourPassF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xe1_wire_fourPassF N r=lin3xe1_wire.fourPassF N r.
Proof. unfold q_xe1_wire_fourPassF,lin3xe1_wire.fourPassF. cbv zeta. eqs ltac:(rewrite ?q_w48_c_y01g_num_fourT_ok,?q_ex6u_level_baseF_ok). Qed.
Definition q_xe1_wire_lineXF := ltac:(let b:=eval cbv delta [lin3xe1_wire.lineXF] in lin3xe1_wire.lineXF in let b:=eval pattern lin3ex6u_level.lineF,lin3xe1_wire.fourPassF in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_ex6u_level_lineF q_xe1_wire_fourPassF) in exact r end).
Lemma q_xe1_wire_lineXF_ok (N : nat) (r : lin3ex6u_base.LineLevel) : q_xe1_wire_lineXF N r=lin3xe1_wire.lineXF N r.
Proof. unfold q_xe1_wire_lineXF,lin3xe1_wire.lineXF. cbv zeta. eqs ltac:(rewrite ?q_ex6u_level_lineF_ok,?q_xe1_wire_fourPassF_ok). Qed.
