(* lin3ya0_z_xg8_high: lin3xg8_high, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop.
From L3 Require lin3ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3ex4_reg lin3ya0_z_ex4_reg.
From L3 Require lin3ex4_wide lin3ya0_z_ex4_wide.
From L3 Require lin3f27_link lin3xs6_z_f27_link.
From L3 Require lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level.
From L3 Require lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts.
From L3 Require lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3w54_wfast lin3ya0_z_w54_wfast.
From L3 Require lin3x92_level lin3ya0_z_x92_level.
From L3 Require lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num.
From L3 Require lin3xe2_reg lin3ya0_z_xe2_reg.
From L3 Require lin3xe2_test lin3ya0_z_xe2_test.
From L3 Require lin3xe6_ap lin3ya0_z_xe6_ap.
From L3 Require lin3xe6_odd lin3ya0_z_xe6_odd.
From L3 Require lin3xe6_reg lin3ya0_z_xe6_reg.
From L3 Require lin3xe9_reg lin3ya0_z_xe9_reg.
From L3 Require lin3xf1_reg lin3ya0_z_xf1_reg.
From L3 Require lin3xf5_kid lin3ya0_z_xf5_kid.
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
From L3 Require Import lin3xg8_high.
Local Open Scope Z_scope.
Definition q_xe6_ap_underAE {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe6_ap.underAE] in lin3ya0_z_xe6_ap.underAE in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_fast.gUe,lin3ya0_z_w48_pow.mulD in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq q_w48_fast_gUe mulDq) in exact r end).
Lemma q_xe6_ap_underAE_ok {wdt:lin3ya0_width.Width} (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_xe6_ap_underAE e U I X=lin3ya0_z_xe6_ap.underAE e U I X.
Proof. unfold q_xe6_ap_underAE,lin3ya0_z_xe6_ap.underAE. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @q_w48_fast_gUe @q_w48_fast_gUe_ok;lin3ya0_width.swap @mulDq @mulDq_ok). Qed.
Definition q_xe6_odd_oddAF {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe6_odd.oddAF] in lin3ya0_z_xe6_odd.oddAF in let b:=eval pattern lin3ya0_z_w48_fast.direct,lin3ya0_z_w48_fast.safeE,lin3ya0_z_w48_fast.over3E,lin3ya0_z_xe6_ap.underAE,lin3ya0_z_w48_fast.highE,lin3ya0_z_w48_fast.zeroE in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_direct q_w48_fast_safeE q_w48_fast_over3E q_xe6_ap_underAE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_xe6_odd_oddAF_ok {wdt:lin3ya0_width.Width} (k : nat) (X F U2 : BinNums.Z) : q_xe6_odd_oddAF k X F U2=lin3ya0_z_xe6_odd.oddAF k X F U2.
Proof. unfold q_xe6_odd_oddAF,lin3ya0_z_xe6_odd.oddAF. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_direct @q_w48_fast_direct_ok;lin3ya0_width.swap @q_w48_fast_safeE @q_w48_fast_safeE_ok;lin3ya0_width.swap @q_w48_fast_over3E @q_w48_fast_over3E_ok;lin3ya0_width.swap @q_xe6_ap_underAE @q_xe6_ap_underAE_ok;lin3ya0_width.swap @q_w48_fast_highE @q_w48_fast_highE_ok;lin3ya0_width.swap @q_w48_fast_zeroE @q_w48_fast_zeroE_ok). Qed.
Definition q_xe6_reg_rowLA {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe6_reg.rowLA] in lin3ya0_z_xe6_reg.rowLA in let b:=eval pattern lin3ya0_z_xe6_odd.oddAF,lin3ya0_z_w54_wfast.evenRowE,lin3ya0_z_w48_fast.direct,lin3ya0_z_w48_fast.restF in b in match b with ?G _ _ _ _ => let r:=eval cbv beta in (G q_xe6_odd_oddAF q_w54_wfast_evenRowE q_w48_fast_direct q_w48_fast_restF) in exact r end).
Lemma q_xe6_reg_rowLA_ok {wdt:lin3ya0_width.Width} (k z : nat) (r : lin3y03_level.RegLevel) : q_xe6_reg_rowLA k z r=lin3ya0_z_xe6_reg.rowLA k z r.
Proof. unfold q_xe6_reg_rowLA,lin3ya0_z_xe6_reg.rowLA. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xe6_odd_oddAF @q_xe6_odd_oddAF_ok;lin3ya0_width.swap @q_w54_wfast_evenRowE @q_w54_wfast_evenRowE_ok;lin3ya0_width.swap @q_w48_fast_direct @q_w48_fast_direct_ok;lin3ya0_width.swap @q_w48_fast_restF @q_w48_fast_restF_ok). Qed.
Definition q_xf1_reg_pass2T {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf1_reg.pass2T] in lin3ya0_z_xf1_reg.pass2T in let b:=eval pattern lin3ya0_z_y03_gap.liftT,lin3ya0_z_y03_num.stopT,lin3ya0_z_y03_num.rootT,lin3ya0_z_xe6_reg.rowLA,lin3ya0_z_y03_level.commonT,lin3ya0_z_ex4_reg.dateK in b in match b with ?G _ _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_gap_liftT q_y03_num_stopT q_y03_num_rootT q_xe6_reg_rowLA q_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma q_xf1_reg_pass2T_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf1_reg_pass2T n0 z r=lin3ya0_z_xf1_reg.pass2T n0 z r.
Proof. unfold q_xf1_reg_pass2T,lin3ya0_z_xf1_reg.pass2T. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_gap_liftT @q_y03_gap_liftT_ok;lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xe6_reg_rowLA @q_xe6_reg_rowLA_ok;lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok;lin3ya0_width.swap @q_ex4_reg_dateK @q_ex4_reg_dateK_ok). Qed.
Definition q_xe2_reg_twoT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe2_reg.twoT] in lin3ya0_z_xe2_reg.twoT in let b:=eval pattern lin3ya0_z_w48_fast.cutE,lin3ya0_z_y03_level.oddF,lin3ya0_z_w54_wfast.evenRowE in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_y03_level_oddF q_w54_wfast_evenRowE) in exact r end).
Lemma q_xe2_reg_twoT_ok {wdt:lin3ya0_width.Width} (k : nat) (X F U : BinNums.Z) (kd : lin3xe2_reg.twoKind) (e : lin3w48_fast.ent) : q_xe2_reg_twoT k X F U kd e=lin3ya0_z_xe2_reg.twoT k X F U kd e.
Proof. unfold q_xe2_reg_twoT,lin3ya0_z_xe2_reg.twoT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_cutE @q_w48_fast_cutE_ok;lin3ya0_width.swap @q_y03_level_oddF @q_y03_level_oddF_ok;lin3ya0_width.swap @q_w54_wfast_evenRowE @q_w54_wfast_evenRowE_ok). Qed.
Definition q_xe2_test_over4E {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe2_test.over4E] in lin3ya0_z_xe2_test.over4E in let b:=eval pattern lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_fast.gDe in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G mulUq mulDq q_w48_fast_gDe) in exact r end).
Lemma q_xe2_test_over4E_ok {wdt:lin3ya0_width.Width} (e : lin3w48_fast.ent) (U I X : BinNums.Z) : q_xe2_test_over4E e U I X=lin3ya0_z_xe2_test.over4E e U I X.
Proof. unfold q_xe2_test_over4E,lin3ya0_z_xe2_test.over4E. cbv zeta. eqs ltac:(lin3ya0_width.swap @mulUq @mulUq_ok;lin3ya0_width.swap @mulDq @mulDq_ok;lin3ya0_width.swap @q_w48_fast_gDe @q_w48_fast_gDe_ok). Qed.
Definition q_xe2_test_oddRowS {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe2_test.oddRowS] in lin3ya0_z_xe2_test.oddRowS in let b:=eval pattern lin3ya0_z_w48_fast.safeE,lin3ya0_z_xe2_test.over4E,lin3ya0_z_w48_fast.underE,lin3ya0_z_w48_fast.highE,lin3ya0_z_w48_fast.zeroE in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_w48_fast_safeE q_xe2_test_over4E q_w48_fast_underE q_w48_fast_highE q_w48_fast_zeroE) in exact r end).
Lemma q_xe2_test_oddRowS_ok {wdt:lin3ya0_width.Width} (k : nat) (e : lin3w48_fast.ent) (U M X : BinNums.Z) : q_xe2_test_oddRowS k e U M X=lin3ya0_z_xe2_test.oddRowS k e U M X.
Proof. unfold q_xe2_test_oddRowS,lin3ya0_z_xe2_test.oddRowS. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_safeE @q_w48_fast_safeE_ok;lin3ya0_width.swap @q_xe2_test_over4E @q_xe2_test_over4E_ok;lin3ya0_width.swap @q_w48_fast_underE @q_w48_fast_underE_ok;lin3ya0_width.swap @q_w48_fast_highE @q_w48_fast_highE_ok;lin3ya0_width.swap @q_w48_fast_zeroE @q_w48_fast_zeroE_ok). Qed.
Definition q_xe2_num_thirdT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe2_num.thirdT] in lin3ya0_z_xe2_num.thirdT in let b:=eval pattern lin3ya0_z_w48_fast.cutE,lin3ya0_z_xe2_test.oddRowS,lin3ya0_z_w54_wfast.evenRowE in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_xe2_test_oddRowS q_w54_wfast_evenRowE) in exact r end).
Lemma q_xe2_num_thirdT_ok {wdt:lin3ya0_width.Width} (k : nat) (X U M : BinNums.Z) (kd : lin3xe2_num.rkind) (e : lin3w48_fast.ent) : q_xe2_num_thirdT k X U M kd e=lin3ya0_z_xe2_num.thirdT k X U M kd e.
Proof. unfold q_xe2_num_thirdT,lin3ya0_z_xe2_num.thirdT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_cutE @q_w48_fast_cutE_ok;lin3ya0_width.swap @q_xe2_test_oddRowS @q_xe2_test_oddRowS_ok;lin3ya0_width.swap @q_w54_wfast_evenRowE @q_w54_wfast_evenRowE_ok). Qed.
Definition q_xe2_num_rowT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe2_num.rowT] in lin3ya0_z_xe2_num.rowT in let b:=eval pattern lin3ya0_z_w48_fast.cutE,lin3ya0_z_w48_fast.safeE,lin3ya0_z_xe2_test.oddRowS in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_w48_fast_cutE q_w48_fast_safeE q_xe2_test_oddRowS) in exact r end).
Lemma q_xe2_num_rowT_ok {wdt:lin3ya0_width.Width} (k : nat) (X : BinNums.Z) (i : nat) (U M : BinNums.Z) (kd : lin3xe2_num.rkind) (e : lin3w48_fast.ent) : q_xe2_num_rowT k X i U M kd e=lin3ya0_z_xe2_num.rowT k X i U M kd e.
Proof. unfold q_xe2_num_rowT,lin3ya0_z_xe2_num.rowT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_w48_fast_cutE @q_w48_fast_cutE_ok;lin3ya0_width.swap @q_w48_fast_safeE @q_w48_fast_safeE_ok;lin3ya0_width.swap @q_xe2_test_oddRowS @q_xe2_test_oddRowS_ok). Qed.
Fixpoint q_xe2_num_upT {wdt:lin3ya0_width.Width} (k:nat) (X:Z) (tb:nat->lin3w48_fast.ent) (i:nat) (M:Z) (us:list (Z*lin3xe2_num.rkind)) : bool := match us with nil => true
 | (U,kd)::us' => if q_xe2_num_rowT k X i U M kd (tb (S (S i))) then q_xe2_num_upT k X tb (S i) ((U-9)/4) us' else false end.
Lemma q_xe2_num_upT_ok {wdt:lin3ya0_width.Width} k X tb tb' (H:forall j,tb j=tb' j) : forall us i M,q_xe2_num_upT k X tb i M us=lin3ya0_z_xe2_num.upT k X tb' i M us.
Proof. induction us as [|(U,kd) us IH];intros i M;[reflexivity|]. cbn [q_xe2_num_upT lin3ya0_z_xe2_num.upT]. rewrite q_xe2_num_rowT_ok,H,IH. reflexivity. Qed.
Definition q_xe2_reg_uniRowsT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe2_reg.uniRowsT] in lin3ya0_z_xe2_reg.uniRowsT in let b:=eval pattern lin3ya0_z_w48_fast.table,lin3ya0_z_w48_fast.getE,lin3ya0_z_xe2_reg.twoT,lin3ya0_z_xe2_num.thirdT,lin3ya0_z_xe2_num.upT in b in match b with ?G _ _ _ _ _ =>
 let r:=eval cbv beta in (G q_w48_fast_table q_w48_fast_getE q_xe2_reg_twoT q_xe2_num_thirdT q_xe2_num_upT) in exact r end).
Lemma q_xe2_reg_uniRowsT_ok {wdt:lin3ya0_width.Width} k z r : q_xe2_reg_uniRowsT k z r=lin3ya0_z_xe2_reg.uniRowsT k z r.
Proof.
 unfold q_xe2_reg_uniRowsT,lin3ya0_z_xe2_reg.uniRowsT. cbv zeta. destruct (lin3xe2_reg.uRows r) as [|(U3,k3) us];[reflexivity|]. rewrite !q_w48_fast_table_ok,!q_w48_fast_getE_ok,q_xe2_reg_twoT_ok,q_xe2_num_thirdT_ok.
 rewrite (q_xe2_num_upT_ok _ _ _ _ (q_w48_fast_getE_ok _ _ _)). reflexivity.
Qed.
Definition q_xe2_reg_uniLevelT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe2_reg.uniLevelT] in lin3ya0_z_xe2_reg.uniLevelT in let b:=eval pattern lin3ya0_z_y03_num.stopT,lin3ya0_z_y03_num.rootT,lin3ya0_z_xe2_reg.uniRowsT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_xe2_reg_uniRowsT) in exact r end).
Lemma q_xe2_reg_uniLevelT_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3xe2_reg.UniLevel) : q_xe2_reg_uniLevelT n0 z r=lin3ya0_z_xe2_reg.uniLevelT n0 z r.
Proof. unfold q_xe2_reg_uniLevelT,lin3ya0_z_xe2_reg.uniLevelT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xe2_reg_uniRowsT @q_xe2_reg_uniRowsT_ok). Qed.
Definition q_xf5_kid_apT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf5_kid.apT] in lin3ya0_z_xf5_kid.apT in let b:=eval pattern lin3ya0_z_y03_num.geT in b in match b with ?G _ => let r:=eval cbv beta in (G q_y03_num_geT) in exact r end).
Lemma q_xf5_kid_apT_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xf5_kid_apT k Q=lin3ya0_z_xf5_kid.apT k Q.
Proof. unfold q_xf5_kid_apT,lin3ya0_z_xf5_kid.apT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_geT @q_y03_num_geT_ok). Qed.
Definition q_xf5_kid_overT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf5_kid.overT] in lin3ya0_z_xf5_kid.overT in let b:=eval pattern lin3ya0_z_x92_level.tollT,lin3ya0_z_xf5_kid.apT in b in match b with ?G _ _ => let r:=eval cbv beta in (G q_x92_level_tollT q_xf5_kid_apT) in exact r end).
Lemma q_xf5_kid_overT_ok {wdt:lin3ya0_width.Width} (k : nat) (Q : BinNums.Z) : q_xf5_kid_overT k Q=lin3ya0_z_xf5_kid.overT k Q.
Proof. unfold q_xf5_kid_overT,lin3ya0_z_xf5_kid.overT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_x92_level_tollT @q_x92_level_tollT_ok;lin3ya0_width.swap @q_xf5_kid_apT @q_xf5_kid_apT_ok). Qed.
Definition q_xf5_kid_kidG {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf5_kid.kidG] in lin3ya0_z_xf5_kid.kidG in let b:=eval pattern lin3ya0_z_y03_level.commonT,lin3ya0_z_y03_gap.gapT,lin3ya0_z_xf5_kid.overT in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_gapT q_xf5_kid_overT) in exact r end).
Lemma q_xf5_kid_kidG_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf5_kid_kidG n0 z r=lin3ya0_z_xf5_kid.kidG n0 z r.
Proof. unfold q_xf5_kid_kidG,lin3ya0_z_xf5_kid.kidG. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok;lin3ya0_width.swap @q_y03_gap_gapT @q_y03_gap_gapT_ok;lin3ya0_width.swap @q_xf5_kid_overT @q_xf5_kid_overT_ok). Qed.
Definition q_xf5_kid_kidGO {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf5_kid.kidGO] in lin3ya0_z_xf5_kid.kidGO in let b:=eval pattern lin3ya0_z_y03_level.commonT,lin3ya0_z_y03_gap.ogapT,lin3ya0_z_xf5_kid.overT,lin3ya0_z_w48_fast.cutE,lin3ya0_z_w48_fast.direct in b in match b with ?G _ _ _ _ _ => let r:=eval cbv beta in (G q_y03_level_commonT q_y03_gap_ogapT q_xf5_kid_overT q_w48_fast_cutE q_w48_fast_direct) in exact r end).
Lemma q_xf5_kid_kidGO_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf5_kid_kidGO n0 z r=lin3ya0_z_xf5_kid.kidGO n0 z r.
Proof. unfold q_xf5_kid_kidGO,lin3ya0_z_xf5_kid.kidGO. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok;lin3ya0_width.swap @q_y03_gap_ogapT @q_y03_gap_ogapT_ok;lin3ya0_width.swap @q_xf5_kid_overT @q_xf5_kid_overT_ok;lin3ya0_width.swap @q_w48_fast_cutE @q_w48_fast_cutE_ok;lin3ya0_width.swap @q_w48_fast_direct @q_w48_fast_direct_ok). Qed.
Definition q_xe9_reg_zeroR {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe9_reg.zeroR] in lin3ya0_z_xe9_reg.zeroR in let b:=eval pattern lin3ya0_z_x92_level.tollT,lin3ya0_z_y03_level.commonT,lin3ya0_z_ex4_reg.dateK in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_x92_level_tollT q_y03_level_commonT q_ex4_reg_dateK) in exact r end).
Lemma q_xe9_reg_zeroR_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe9_reg_zeroR n0 z r=lin3ya0_z_xe9_reg.zeroR n0 z r.
Proof. unfold q_xe9_reg_zeroR,lin3ya0_z_xe9_reg.zeroR. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_x92_level_tollT @q_x92_level_tollT_ok;lin3ya0_width.swap @q_y03_level_commonT @q_y03_level_commonT_ok;lin3ya0_width.swap @q_ex4_reg_dateK @q_ex4_reg_dateK_ok). Qed.
Definition q_xf5_kid_goneAll {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xf5_kid.goneAll] in lin3ya0_z_xf5_kid.goneAll in let b:=eval pattern lin3ya0_z_xf5_kid.kidG,lin3ya0_z_xf5_kid.kidGO,lin3ya0_z_xe9_reg.zeroR in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_xf5_kid_kidG q_xf5_kid_kidGO q_xe9_reg_zeroR) in exact r end).
Lemma q_xf5_kid_goneAll_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xf5_kid_goneAll n0 z r=lin3ya0_z_xf5_kid.goneAll n0 z r.
Proof. unfold q_xf5_kid_goneAll,lin3ya0_z_xf5_kid.goneAll. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_xf5_kid_kidG @q_xf5_kid_kidG_ok;lin3ya0_width.swap @q_xf5_kid_kidGO @q_xf5_kid_kidGO_ok;lin3ya0_width.swap @q_xe9_reg_zeroR @q_xe9_reg_zeroR_ok). Qed.
Definition q_xe6_reg_wideLowT {wdt:lin3ya0_width.Width} := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xe6_reg.wideLowT] in lin3ya0_z_xe6_reg.wideLowT in let b:=eval pattern lin3ya0_z_y03_num.stopT,lin3ya0_z_y03_num.rootT,lin3ya0_z_xe6_reg.rowLA in b in match b with ?G _ _ _ => let r:=eval cbv beta in (G q_y03_num_stopT q_y03_num_rootT q_xe6_reg_rowLA) in exact r end).
Lemma q_xe6_reg_wideLowT_ok {wdt:lin3ya0_width.Width} (n0 z : nat) (r : lin3y03_level.RegLevel) : q_xe6_reg_wideLowT n0 z r=lin3ya0_z_xe6_reg.wideLowT n0 z r.
Proof. unfold q_xe6_reg_wideLowT,lin3ya0_z_xe6_reg.wideLowT. cbv zeta. eqs ltac:(lin3ya0_width.swap @q_y03_num_stopT @q_y03_num_stopT_ok;lin3ya0_width.swap @q_y03_num_rootT @q_y03_num_rootT_ok;lin3ya0_width.swap @q_xe6_reg_rowLA @q_xe6_reg_rowLA_ok). Qed.
