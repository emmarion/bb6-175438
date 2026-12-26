(* lin3xg8_high (written by work/lin3xg8/genfast.py): fast copies of the checkers lin3xf1_reg.pass2T, lin3xe2_reg.uniLevelT, lin3xf5_kid.goneAll, lin3xe9_reg.zeroR, lin3xe6_reg.wideLowT.
   q_MODULE_NAME = the definition of lin3MODULE.NAME with the products, squares and powers of lin3xg8_pow; q_.._ok: it is EQUAL to the old one for all arguments.  19 definitions.  No law, no soundness proof. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_kid.
From L3 Require lin3ex4_reg.
From L3 Require lin3ex4_wide.
From L3 Require lin3f27_link.
From L3 Require lin3w48_c_w12_level.
From L3 Require lin3w48_c_w14_facts.
From L3 Require lin3w48_fast.
From L3 Require lin3w48_pow.
From L3 Require lin3w54_wfast.
From L3 Require lin3x92_level.
From L3 Require lin3xe2_num.
From L3 Require lin3xe2_reg.
From L3 Require lin3xe2_test.
From L3 Require lin3xe6_ap.
From L3 Require lin3xe6_odd.
From L3 Require lin3xe6_reg.
From L3 Require lin3xe9_reg.
From L3 Require lin3xf1_reg.
From L3 Require lin3xf5_kid.
From L3 Require lin3y01g_cap.
From L3 Require lin3y01h_cap.
From L3 Require lin3y03_gap.
From L3 Require lin3y03_level.
From L3 Require lin3y03_num.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3xg8_pow.
From L3 Require Import lin3xg8_reg.
From L3 Require Import lin3xg8_tac.
Local Open Scope Z_scope.
Definition q_xe6_ap_underAE := ltac:(let b:=eval cbv delta [lin3xe6_ap.underAE] in lin3xe6_ap.underAE in let b:=eval pattern lin3w48_pow.mulU,lin3w48_fast.gUe,lin3w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_fast_gUe mulDq) in exact r end).
Lemma q_xe6_ap_underAE_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_xe6_ap_underAE e U I X=lin3xe6_ap.underAE e U I X.
Proof. unfold q_xe6_ap_underAE,lin3xe6_ap.underAE. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?q_w48_fast_gUe_ok,?mulDq_ok). Qed.
Definition q_xe6_odd_oddAF := ltac:(let b:=eval cbv delta [lin3xe6_odd.oddAF] in lin3xe6_odd.oddAF in let b:=eval pattern lin3w48_fast.direct,lin3w48_fast.safeE,lin3w48_fast.over3E,lin3xe6_ap.underAE,lin3w48_fast.highE,lin3w48_fast.zeroE in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_direct q_w48_fast_safeE q_w48_fast_over3E q_xe6_ap_underAE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_xe6_odd_oddAF_ok (k : nat) (X F U2 : BinNums.Z) : q_xe6_odd_oddAF k X F U2=lin3xe6_odd.oddAF k X F U2.
Proof. unfold q_xe6_odd_oddAF,lin3xe6_odd.oddAF. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_direct_ok,?q_w48_fast_safeE_ok,?q_w48_fast_over3E_ok,?q_xe6_ap_underAE_ok,?q_w48_fast_highE_ok,?q_w48_fast_zeroE_ok). Qed.
Definition q_xe6_reg_rowLA := ltac:(let b:=eval cbv delta [lin3xe6_reg.rowLA] in lin3xe6_reg.rowLA in let b:=eval pattern lin3xe6_odd.oddAF,lin3w54_wfast.evenRowE,lin3w48_fast.direct,lin3w48_fast.restF in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_xe6_odd_oddAF q_w54_wfast_evenRowE q_w48_fast_direct q_w48_fast_restF) in exact r end).
Lemma q_xe6_reg_rowLA_ok (k z : nat) (r : lin3y03_level.RegLevel) : q_xe6_reg_rowLA k z r=lin3xe6_reg.rowLA k z r.
Proof. unfold q_xe6_reg_rowLA,lin3xe6_reg.rowLA. cbv zeta. eqs ltac:(rewrite ?q_xe6_odd_oddAF_ok,?q_w54_wfast_evenRowE_ok,?q_w48_fast_direct_ok,?q_w48_fast_restF_ok). Qed.
Definition q_xf1_reg_pass2T := ltac:(let b:=eval cbv delta [lin3xf1_reg.pass2T] in lin3xf1_reg.pass2T in let b:=eval pattern lin3y03_gap.liftT,lin3y03_num.stopT,lin3y03_num.rootT,lin3xe6_reg.rowLA,lin3y03_level.commonT,lin3ex4_reg.dateK in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_gap_liftT q_y03_num_stopT q_y03_num_rootT q_xe6_reg_rowLA q_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma q_xf1_reg_pass2T_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf1_reg_pass2T n0 z r=lin3xf1_reg.pass2T n0 z r.
Proof. unfold q_xf1_reg_pass2T,lin3xf1_reg.pass2T. cbv zeta. eqs ltac:(rewrite ?q_y03_gap_liftT_ok,?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?q_xe6_reg_rowLA_ok,?q_y03_level_commonT_ok,?q_ex4_reg_dateK_ok). Qed.
Definition q_xe2_reg_twoT := ltac:(let b:=eval cbv delta [lin3xe2_reg.twoT] in lin3xe2_reg.twoT in let b:=eval pattern lin3w48_fast.cutE,lin3y03_level.oddF,lin3w54_wfast.evenRowE in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_y03_level_oddF q_w54_wfast_evenRowE) in exact r end).
Lemma q_xe2_reg_twoT_ok (k : nat) (X F U : BinNums.Z) (kd : lin3xe2_reg.twoKind) (e : lin3w48_fast.ent) : q_xe2_reg_twoT k X F U kd e=lin3xe2_reg.twoT k X F U kd e.
Proof. unfold q_xe2_reg_twoT,lin3xe2_reg.twoT. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_cutE_ok,?q_y03_level_oddF_ok,?q_w54_wfast_evenRowE_ok). Qed.
Definition q_xe2_test_over4E := ltac:(let b:=eval cbv delta [lin3xe2_test.over4E] in lin3xe2_test.over4E in let b:=eval pattern lin3w48_pow.mulU,lin3w48_pow.mulD,lin3w48_fast.gDe in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq mulDq q_w48_fast_gDe) in exact r end).
Lemma q_xe2_test_over4E_ok (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_xe2_test_over4E e U I X=lin3xe2_test.over4E e U I X.
Proof. unfold q_xe2_test_over4E,lin3xe2_test.over4E. cbv zeta. eqs ltac:(rewrite ?mulUq_ok,?mulDq_ok,?q_w48_fast_gDe_ok). Qed.
Definition q_xe2_test_oddRowS := ltac:(let b:=eval cbv delta [lin3xe2_test.oddRowS] in lin3xe2_test.oddRowS in let b:=eval pattern lin3w48_fast.safeE,lin3xe2_test.over4E,lin3w48_fast.underE,lin3w48_fast.highE,lin3w48_fast.zeroE in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_safeE q_xe2_test_over4E q_w48_fast_underE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_xe2_test_oddRowS_ok (k : nat) (e : lin3w48_fast.ent) (U M X : BinNums.Z) : q_xe2_test_oddRowS k e U M X=lin3xe2_test.oddRowS k e U M X.
Proof. unfold q_xe2_test_oddRowS,lin3xe2_test.oddRowS. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_safeE_ok,?q_xe2_test_over4E_ok,?q_w48_fast_underE_ok,?q_w48_fast_highE_ok,?q_w48_fast_zeroE_ok). Qed.
Definition q_xe2_num_thirdT := ltac:(let b:=eval cbv delta [lin3xe2_num.thirdT] in lin3xe2_num.thirdT in let b:=eval pattern lin3w48_fast.cutE,lin3xe2_test.oddRowS,lin3w54_wfast.evenRowE in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_xe2_test_oddRowS q_w54_wfast_evenRowE) in exact r end).
Lemma q_xe2_num_thirdT_ok (k : nat) (X U M : BinNums.Z) (kd : lin3xe2_num.rkind) (e : lin3w48_fast.ent) : q_xe2_num_thirdT k X U M kd e=lin3xe2_num.thirdT k X U M kd e.
Proof. unfold q_xe2_num_thirdT,lin3xe2_num.thirdT. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_cutE_ok,?q_xe2_test_oddRowS_ok,?q_w54_wfast_evenRowE_ok). Qed.
Definition q_xe2_num_rowT := ltac:(let b:=eval cbv delta [lin3xe2_num.rowT] in lin3xe2_num.rowT in let b:=eval pattern lin3w48_fast.cutE,lin3w48_fast.safeE,lin3xe2_test.oddRowS in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_w48_fast_safeE q_xe2_test_oddRowS) in exact r end).
Lemma q_xe2_num_rowT_ok (k : nat) (X : BinNums.Z) (i : nat) (U M : BinNums.Z) (kd : lin3xe2_num.rkind) (e : lin3w48_fast.ent) : q_xe2_num_rowT k X i U M kd e=lin3xe2_num.rowT k X i U M kd e.
Proof. unfold q_xe2_num_rowT,lin3xe2_num.rowT. cbv zeta. eqs ltac:(rewrite ?q_w48_fast_cutE_ok,?q_w48_fast_safeE_ok,?q_xe2_test_oddRowS_ok). Qed.
Fixpoint q_xe2_num_upT (k:nat) (X:Z) (tb:nat->lin3w48_fast.ent) (i:nat) (M:Z) (us:list (Z*lin3xe2_num.rkind)) : bool := match us with nil => true
 | (U,kd)::us' => if q_xe2_num_rowT k X i U M kd (tb (S (S i))) then q_xe2_num_upT k X tb (S i) ((U-9)/4) us' else false end.
Lemma q_xe2_num_upT_ok k X tb tb' (H:forall j,tb j=tb' j) : forall us i M,q_xe2_num_upT k X tb i M us=lin3xe2_num.upT k X tb' i M us.
Proof. induction us as [|(U,kd) us IH];intros i M;[reflexivity|]. cbn [q_xe2_num_upT lin3xe2_num.upT]. rewrite q_xe2_num_rowT_ok,H,IH. reflexivity. Qed.
Definition q_xe2_reg_uniRowsT := ltac:(let b:=eval cbv delta [lin3xe2_reg.uniRowsT] in lin3xe2_reg.uniRowsT in let b:=eval pattern lin3w48_fast.table,lin3w48_fast.getE,lin3xe2_reg.twoT,lin3xe2_num.thirdT,lin3xe2_num.upT in b in match b with ?G _ _ _ _ _ =>
 let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_xe2_reg_twoT q_xe2_num_thirdT q_xe2_num_upT) in exact r end).
Lemma q_xe2_reg_uniRowsT_ok k z r : q_xe2_reg_uniRowsT k z r=lin3xe2_reg.uniRowsT k z r.
Proof.
 unfold q_xe2_reg_uniRowsT,lin3xe2_reg.uniRowsT. cbv zeta. destruct (lin3xe2_reg.uRows r) as [|(U3,k3) us];[reflexivity|]. rewrite !q_w48_fast_table_ok,!q_w48_fast_getE_ok,q_xe2_reg_twoT_ok,q_xe2_num_thirdT_ok.
 rewrite (q_xe2_num_upT_ok _ _ _ _ (q_w48_fast_getE_ok _ _ _)). reflexivity.
Qed.
Definition q_xe2_reg_uniLevelT := ltac:(let b:=eval cbv delta [lin3xe2_reg.uniLevelT] in lin3xe2_reg.uniLevelT in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3xe2_reg.uniRowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_xe2_reg_uniRowsT) in exact r end).
Lemma q_xe2_reg_uniLevelT_ok (n0 z : nat) (r : lin3xe2_reg.UniLevel) : q_xe2_reg_uniLevelT n0 z r=lin3xe2_reg.uniLevelT n0 z r.
Proof. unfold q_xe2_reg_uniLevelT,lin3xe2_reg.uniLevelT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?q_xe2_reg_uniRowsT_ok). Qed.
Definition q_xf5_kid_apT := ltac:(let b:=eval cbv delta [lin3xf5_kid.apT] in lin3xf5_kid.apT in let b:=eval pattern lin3y03_num.geT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_geT) in exact r end).
Lemma q_xf5_kid_apT_ok (k : nat) (Q : BinNums.Z) : q_xf5_kid_apT k Q=lin3xf5_kid.apT k Q.
Proof. unfold q_xf5_kid_apT,lin3xf5_kid.apT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_geT_ok). Qed.
Definition q_xf5_kid_overT := ltac:(let b:=eval cbv delta [lin3xf5_kid.overT] in lin3xf5_kid.overT in let b:=eval pattern lin3x92_level.tollT,lin3xf5_kid.apT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_x92_level_tollT q_xf5_kid_apT) in exact r end).
Lemma q_xf5_kid_overT_ok (k : nat) (Q : BinNums.Z) : q_xf5_kid_overT k Q=lin3xf5_kid.overT k Q.
Proof. unfold q_xf5_kid_overT,lin3xf5_kid.overT. cbv zeta. eqs ltac:(rewrite ?q_x92_level_tollT_ok,?q_xf5_kid_apT_ok). Qed.
Definition q_xf5_kid_kidG := ltac:(let b:=eval cbv delta [lin3xf5_kid.kidG] in lin3xf5_kid.kidG in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.gapT,lin3xf5_kid.overT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_gapT q_xf5_kid_overT) in exact r end).
Lemma q_xf5_kid_kidG_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf5_kid_kidG n0 z r=lin3xf5_kid.kidG n0 z r.
Proof. unfold q_xf5_kid_kidG,lin3xf5_kid.kidG. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_gapT_ok,?q_xf5_kid_overT_ok). Qed.
Definition q_xf5_kid_kidGO := ltac:(let b:=eval cbv delta [lin3xf5_kid.kidGO] in lin3xf5_kid.kidGO in let b:=eval pattern lin3y03_level.commonT,lin3y03_gap.ogapT,lin3xf5_kid.overT,lin3w48_fast.cutE,lin3w48_fast.direct in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT q_xf5_kid_overT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma q_xf5_kid_kidGO_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf5_kid_kidGO n0 z r=lin3xf5_kid.kidGO n0 z r.
Proof. unfold q_xf5_kid_kidGO,lin3xf5_kid.kidGO. cbv zeta. eqs ltac:(rewrite ?q_y03_level_commonT_ok,?q_y03_gap_ogapT_ok,?q_xf5_kid_overT_ok,?q_w48_fast_cutE_ok,?q_w48_fast_direct_ok). Qed.
Definition q_xe9_reg_zeroR := ltac:(let b:=eval cbv delta [lin3xe9_reg.zeroR] in lin3xe9_reg.zeroR in let b:=eval pattern lin3x92_level.tollT,lin3y03_level.commonT,lin3ex4_reg.dateK in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_x92_level_tollT q_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma q_xe9_reg_zeroR_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe9_reg_zeroR n0 z r=lin3xe9_reg.zeroR n0 z r.
Proof. unfold q_xe9_reg_zeroR,lin3xe9_reg.zeroR. cbv zeta. eqs ltac:(rewrite ?q_x92_level_tollT_ok,?q_y03_level_commonT_ok,?q_ex4_reg_dateK_ok). Qed.
Definition q_xf5_kid_goneAll := ltac:(let b:=eval cbv delta [lin3xf5_kid.goneAll] in lin3xf5_kid.goneAll in let b:=eval pattern lin3xf5_kid.kidG,lin3xf5_kid.kidGO,lin3xe9_reg.zeroR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xf5_kid_kidG q_xf5_kid_kidGO q_xe9_reg_zeroR) in exact r end).
Lemma q_xf5_kid_goneAll_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf5_kid_goneAll n0 z r=lin3xf5_kid.goneAll n0 z r.
Proof. unfold q_xf5_kid_goneAll,lin3xf5_kid.goneAll. cbv zeta. eqs ltac:(rewrite ?q_xf5_kid_kidG_ok,?q_xf5_kid_kidGO_ok,?q_xe9_reg_zeroR_ok). Qed.
Definition q_xe6_reg_wideLowT := ltac:(let b:=eval cbv delta [lin3xe6_reg.wideLowT] in lin3xe6_reg.wideLowT in let b:=eval pattern lin3y03_num.stopT,lin3y03_num.rootT,lin3xe6_reg.rowLA in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_xe6_reg_rowLA) in exact r end).
Lemma q_xe6_reg_wideLowT_ok (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe6_reg_wideLowT n0 z r=lin3xe6_reg.wideLowT n0 z r.
Proof. unfold q_xe6_reg_wideLowT,lin3xe6_reg.wideLowT. cbv zeta. eqs ltac:(rewrite ?q_y03_num_stopT_ok,?q_y03_num_rootT_ok,?q_xe6_reg_rowLA_ok). Qed.
