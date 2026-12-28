(* 17 former files, each a module of its old name. *)
From L3 Require lin3ex6_far.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c5_to_f84_kind d0_to_e18_cycle e0_to_e0_fastphi e121_to_e202_path e137_to_e293_walk e197_to_e356_size e206_to_e482_bill
 e206_to_e618_low e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv
 e270_to_e615_leaf e27_to_e38_up e28_to_e28_merge e306_to_e534_residue e311_to_e525_entry e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor
 e39_to_w48_pow e407_to_e490_ten e40_to_e273_merge e415_to_e415_join e494_to_h10_route e495_to_e498_short e508_to_e510_size e50_to_e87_run e53_to_e231_rear
 e558_to_e583_call e573_to_e601_four e595_to_e595_mass e595_to_e595_range e742_to_e742_ceiling e89_to_e493_accept h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h30_restart.
Import lin3e8_arith Znumtheory Zpow_facts lin3e223_place lin3e512_turn lin3h15_e504_hist lin3h15_e504_update lin3e41_tow lin3e34_tr lin3e281_clear
 lin3e255_tick lin3e525_tick lin3h15_e505_step lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3h18_touch lin3h24_row lin3h22_values.
Local Open Scope nat_scope.
Definition rowTwoAfter ka (t:N) : lst :=
 let x3:=@lin3h22_values.amountAt true ka 3 in let x4:=@lin3h22_values.amountAt true ka 4 in
 ([x4; (4*x4-3*x3)%Z], (t-2)%N, None, None).
Lemma newL_two P r a b : newL P r [a;b]=[r;(4*r-3*a)%Z;(4*(4*r-3*a)-3*b)%Z].
Proof. unfold newL. cbn [map trR]. unfold gOut. f_equal. f_equal;[lia|]. f_equal. lia. Qed.
Lemma exit_root ka d Q D' G h ds' ss z :
 let d0:=lin3e255_tick.root ka h h 3 in let r:=@lin3h15_e504_hist.due true ka Q in
 let s:=@frame true ka Q (@lin3h16_e512_turn.lastRow true ka d G) in
 Q=2*d+3 -> D'=S (S d) -> 5<=ka -> carries d0 ds' s ss r ->
 lin3e258_forecast.forecast d0 r (lin3e257_budget.brief s)=callAmount ka d G /\
 lin3e34_tr.lvOf (dP d0) (lin3e281_clear.empty_row d0 r s (lin3e280_gap.coin d0 r s))::z=
 @lin3h15_e505_step.line true ka (S Q) (startRow D' (@lin3h17_e512_turn.refund true ka d)) z.
Proof.
 intros d0 r s -> -> K Ca. unfold s in *. clear s. unfold r in *. clear r.
 rewrite (@lin3h16_e512_turn.last_shape true ka d G) in *. cbn [lin3h15_e505_step.frame] in *.
 set (r:=@lin3h15_e504_hist.due true ka (2*d+3)) in *.
 set (rs:=@lin3h15_e504_class.writes true ka (2*d+3) (S (S d))) in *.
 set (gg:=@lin3h16_e507_seq.fee true ka d) in *. set (gf:=@lin3h16_e512_turn.far true ka d G) in *.
 set (s:=(rs,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some gg,Some gf):lst).
 assert (L:lastPaid (dP d0) r rs=lin3e257_gate.outR d0 r (length rs))
   by (destruct ds';cbn [carries] in Ca;destruct Ca as (_ & ((_ & _ & L) & _) & _);exact L).
 clear Ca.
 assert (Y:lastPaid (upperP ka) r rs=@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d)))
   by exact (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia)).
 split.
 - unfold callAmount. fold gg gf. unfold s. cbn [lin3e257_budget.brief].
   change (further (dP d0) (lin3e257_gate.outR d0 r (length rs)) gg gf=further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) gg gf).
   rewrite <-L. change (dP d0) with (upperP ka). rewrite Y. reflexivity.
 - change (dP d0) with (upperP ka).
   replace (lin3e281_clear.empty_row d0 r s (lin3e280_gap.coin d0 r s)) with (afterCarry (upperP ka) r rs gg)
     by (unfold s,afterCarry,lin3e281_clear.empty_row,lin3e280_gap.coin;change (lastPaid (upperP ka) r rs) with (lastPaid (dP d0) r rs);rewrite L;reflexivity).
   unfold afterCarry. unfold rs,r.
   rewrite (@lin3h15_e504_update.drop_row true ka (2*d+3) (S (S d)) (upperP ka) ltac:(lia) ltac:(lia)).
   fold rs r. rewrite Y. reflexivity.
Qed.
End lin3h30_restart.

Module lin3ex6u_c_h24_two.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e238_range lin3e40_l3 lin3e41_fin lin3e39_inst lin3e257_exit lin3e20_zone
 lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick lin3h22_values
 lin3h22_rises lin3e288_reserve lin3e271_full lin3h24_two.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due exitR lam3 kap3K hold ownOf keep save train_cost.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma mass_sign ka : (5<=ka)%nat -> rootLimit ka 40 ->
 0<=factor (upperP ka) lam2*vL lam2 (kap2K ka) (due ka 0).
Proof.
 intros K H. assert (K6:(4<=ka)%nat) by lia.
 pose proof (lin3h20_adm.amount_mass ka K (prior_limit ka 11 40 K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka K (prior_limit ka 24 40 K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(lin3h20_adm.amount_exact ka K (prior_limit ka 11 40 K6 ltac:(lia) H)),MA in P0.
 pose proof (wt_pos 0) as W0. revert P0.
 generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2). intros f m P0.
 replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0).
Qed.
Lemma out_two ka : (5<=ka)%nat -> rootLimit ka (4*S (S 4)+3) ->
 let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in let x4:=amountAt ka 4 in
 exitR lam3 (kap3K ka) x4 2=4*(4*x4-3*x3)-3*(4*x3-3*x2).
Proof.
 intros K H x2 x3 x4. assert (K6:(4<=ka)%nat) by lia.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 4 K H) as A4.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 3 K (prior_limit ka (4*S (S 3)+3)%nat (4*S (S 4)+3)%nat K6 ltac:(lia) H)) as A3.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 2 K (prior_limit ka (4*S (S 2)+3)%nat (4*S (S 4)+3)%nat K6 ltac:(clear;lia) H)) as A2.
 fold x2 x3 x4 in A2,A3,A4. clearbody x2 x3 x4.
 apply (exit_two_alg lam3 (kap3K ka) x2 x3 x4 (factor (upperP ka) lam2*(wt 2*vL lam2 (kap2K ka) (due ka 0))) lam3_ge).
 - exact A2.
 - rewrite A3,(wt_step 2). ring.
 - rewrite A4,(wt_step 3),(wt_step 2). ring.
Qed.
Theorem three_states ka G : (5<=ka)%nat -> rootLimit ka 40 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 readyGap (d3K ka 0 0 0) ([],G,None,None) ->
 let C:=upstairs ka in let x1:=amountAt ka 1 in let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in
 let b:=4*x2-3*x1 in let c:=4*x3-3*x2 in
 exists z1 z2,
  Rise C x1 [lvOf C ([],G,None,None)] z1 /\ Rise C x2 z1 z2 /\
  Rise C x3 z2 [lvOf C ([x3;c],sixGap C,Some (train_cost C b c),Some (save C G x1 b))] /\
  readyGap (d3K ka 0 0 0) ([x3;c],sixGap C,Some (train_cost C b c),Some (save C G x1 b)).
Proof.
 intros K H Hd G0 C x1 x2 x3 b c. assert (K6:(5<=ka)%nat) by lia. assert (K7:(5<=ka)%nat) by lia.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (PL:forall Q, (Q<=40)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q 40 (PeanoNat.Nat.lt_le_incl 4 _ K6) HQ H)).
 assert (WR:forall u, (u<=4)%nat -> wt 0<=wt u<=wt 4) by (intros u Hu;split;apply wt_mono;lia).
 destruct (lin3ex6u_c_h22_values.value_tests ka x1 (wt 1) K H Hd (lin3ex6u_c_h22_values.amount_value ka 1 K7 (PL (4*S (S 1)+3)%nat ltac:(lia))) (WR 1%nat ltac:(lia)) (lin3x17_row.occurs_wt 1))
   as (B1 & L1 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka x2 (wt 2) K H Hd (lin3ex6u_c_h22_values.amount_value ka 2 K7 (PL (4*S (S 2)+3)%nat ltac:(lia))) (WR 2%nat ltac:(lia)) (lin3x17_row.occurs_wt 2))
   as (B2 & L2 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka x3 (wt 3) K H Hd (lin3ex6u_c_h22_values.amount_value ka 3 K7 (PL (4*S (S 3)+3)%nat ltac:(clear - Hd;lia))) (WR 3%nat ltac:(clear - Hd;lia)) (lin3x17_row.occurs_wt 3))
   as (B3 & L3 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka (4*x2-3*x1) _ K H Hd (lin3ex6u_c_h22_values.mixed_value ka 1 K7 (PL (4*S (S (S 1))+3)%nat ltac:(lia))) (mixed_range 1 ltac:(lia)) (lin3x17_row.occurs_mixed 1))
   as (B12 & L12 & M12).
 destruct (lin3ex6u_c_h22_values.value_tests ka (4*x3-3*x2) _ K H Hd (lin3ex6u_c_h22_values.mixed_value ka 2 K7 (PL (4*S (S (S 2))+3)%nat ltac:(lia))) (mixed_range 2 ltac:(lia)) (lin3x17_row.occurs_mixed 2))
   as (B23 & L23 & _).
 set (d:=d3K ka 0 0 0) in *.
 assert (T:forall r rs, lin3e525_pass.tested (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (lo3K ka) (M3K ka) r rs -> budgeted d r rs).
 { intros r rs A. split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
   exact A. }
 assert (T1:budgeted d x1 []).
 { apply T. split;[constructor|]. rewrite newL_none. constructor;[exact (conj B1 L1)|constructor]. }
 assert (T2:budgeted d x2 [x1]).
 { apply T. split;[constructor;[exact B1|constructor]|]. rewrite newL_one.
   constructor;[exact (conj B2 L2)|]. constructor;[exact (conj B12 L12)|constructor]. }
 assert (T3:budgeted d x3 [x2]).
 { apply T. split;[constructor;[exact B2|constructor]|]. rewrite newL_one.
   constructor;[exact (conj B3 L3)|]. constructor;[exact (conj B23 L23)|constructor]. }
 destruct (place_first d x1 G [] T1 G0) as (R1 & G1).
 destruct (merge_second d x2 x1 _ [] T2 G1 M12) as (R2 & G2).
 destruct (place_third d x3 x2 _ _ [] T3 G2) as (R3 & G3).
 exists [lvOf C ([x1],sixGap C,Some (hold C G x1),None)].
 exists [lvOf C ([x2],ownOf C b,None,Some (keep C (hold C G x1) b))].
 rewrite (save_keep C G x1 b),(cost_hold C b c).
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|exact G3].
Qed.
End Line.
End lin3ex6u_c_h24_two.

Module lin3ex6u_c_x06_w_h18_touch.
Import Znumtheory Zpow_facts lin3e223_place lin3e227_relay lin3e512_turn lin3e505_clock lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step
 lin3h16_e512_turn lin3h17_limit lin3h17_e512_turn lin3e41_tow lin3e20_zone lin3e34_tr lin3e288_reserve lin3e558_action lin3e540_cross lin3h15_e505_pay
 lin3h16_e507_seq lin3e42_fast lin3e255_tick lin3e525_tick lin3e257_gate lin3h15_e504_class lin3e258_forecast lin3e257_budget lin3e520_gaps lin3e281_clear
 lin3e280_gap lin3e537_cross lin3e306_gap lin3h18_touch lin3e539_unwind.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Lemma call_touch ka d G w v :
 let C:=Pnx (upperP ka) in let x:=callAmount ka d G in
 5<=ka -> @lin3h17_e546_gate.rootLimit true ka (2*d+3) ->
 rich (upperP ka) G -> ordinary (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G) ->
 dP w=C -> loneAdmission w x -> lin3e306_gap.short_gap C v ->
 exists d0, dP d0=upperP ka /\
  lin3e540_cross.descend (upperP ka) [d0] [@lin3h15_e505_step.frame true ka (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G)]
    (balanceAt ka (17+8*(2*d+3)) (2+2*(2*d+3))) C x v /\
  forall y, refill [d0] [@lin3h15_e505_step.frame true ka (2*d+3) (@lin3h16_e512_turn.lastRow true ka d G)]
    (balanceAt ka (17+8*(2*d+3)) (2+2*(2*d+3))) y=
   @lin3h15_e505_step.line true ka (2*d+4) (startRow (S (S d)) (@refund true ka d)) (fresh y).
Proof.
 intros C x K H F O Hw Adm Sh.
 destruct (@lin3h18_call.call_row true ka d G ltac:(lia) H F O) as (h & FR).
 set (d0:=root ka h h 3) in *. exists d0. split;[reflexivity|].
 pose proof (row_charged _ _ _ _ _ FR) as Ch.
 destruct FR as ((Bu & Fm & L) & J & Pay).
 rewrite (@lin3h16_e512_turn.last_shape true ka d G). cbn [lin3h15_e505_step.frame lin3h15_e505_step.line].
 rewrite <-(due_line ka (2*d+3)).
 set (r:=@lin3h15_e504_hist.due true ka (2*d+3)) in *.
 set (rs:=@lin3h15_e504_class.writes true ka (2*d+3) (S (S d))) in *.
 set (gg:=@lin3h16_e507_seq.fee true ka d) in *. set (gf:=@lin3h16_e512_turn.far true ka d G) in *.
 set (s:=(rs,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some gg,Some gf):lst).
 assert (T:forecast d0 r (brief s)=x).
 { unfold x,callAmount. fold gg gf. unfold s. cbn [brief].
   change (further (dP d0) (outR d0 r (length rs)) gg gf=further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) gg gf).
   rewrite <-L. change (dP d0) with (upperP ka).
   exact (f_equal (fun t=>further (upperP ka) t gg gf) (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia))). }
 assert (De:lin3e540_cross.descend (upperP ka) [d0] [s] r C x v).
 { refine (lin3e540_cross.through d0 [] [] r rs _ gg gf C x v Ch _).
   change (lin3e540_cross.descend C [] [] (forecast d0 r (brief s)) C x v). rewrite T.
   pose proof (lin3e540_cross.touch w x v ltac:(rewrite Hw;exact (regA_PL ka 2 ltac:(lia))) Adm ltac:(rewrite Hw;exact Sh)) as Tc.
   rewrite Hw in Tc. exact Tc. }
 split;[exact De|].
 intro y. cbn [refill].
 replace (empty_row d0 r s (coin d0 r s)) with (afterCarry (upperP ka) r rs gg)
   by (unfold s,afterCarry,empty_row,coin;change (lastPaid (upperP ka) r rs) with (lastPaid (dP d0) r rs);rewrite L;reflexivity).
 unfold afterCarry. change (dP d0) with (upperP ka).
 unfold rs,r. rewrite (@lin3h15_e504_update.drop_row true ka (2*d+3) (S (S d)) (upperP ka) ltac:(lia) ltac:(lia)).
 assert (Y:lastPaid (upperP ka) (@lin3h15_e504_hist.due true ka (2*d+3)) (@lin3h15_e504_class.writes true ka (2*d+3) (S (S d)))=
   @lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) by exact (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia)).
 rewrite Y. replace (2*d+4) with (S (2*d+3)) by lia. reflexivity.
Qed.
End lin3ex6u_c_x06_w_h18_touch.

Module lin3h16_open.
Import lin3e227_relay lin3e223_place lin3e221_loop lin3e226_space lin3e230_fire lin3e233_mark lin3e201_apply lin3e506_start lin3e526_stop lin3e41_tow
 lin3e20_zone lin3e35_kap lin3e257_budget lin3e219_path lin3e197_dash lin3e224_cross lin3e226_train lin3e225_path lin3h15_e505_step lin3h15_e525_plan.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Definition openRow ka y : fields :=
 @advance true ka 2 (@advance true ka 1 (@advance true ka 0 (initialFields y))).
Lemma open_calls ka y :
 @calls true ka 0 3 (initialFields y) [] (openRow ka y) [].
Proof.
 exists (@nil lev). split;[reflexivity|]. exists (@nil lev). split;[reflexivity|].
 exists (@nil lev). split;[reflexivity|]. split;reflexivity.
Qed.
Lemma open_scales n : scales3 (third (level n)) (exitSize n-2).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold scales3,third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
Definition stopsAt ka y (d:ldat) :=
 dP d=upperP ka /\
 lin3e526_stop.stops d [] (@frame true ka 3 (openRow ka y)) [] (balanceAt ka (17+8*3) (2+2*3)).
Local Opaque lin3e227_relay.balanceAt.
End lin3h16_open.

Module lin3h16_exact.
Import lin3e227_relay lin3e34_tr lin3e41_tow lin3e20_zone lin3h11_token lin3h15_e505_step lin3e281_clear lin3h16_open.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Definition exitRow ka y : lst := @frame true ka 3 (openRow ka y).
Definition exitGap ka y (d:ldat) (e f:nat) : nat :=
 gapT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2) f.
Definition exitZone ka y (d:ldat) (e:nat) : list lev :=
 zoneT [d] (cleared [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3))
   (Z.to_N (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)))) [].
End lin3h16_exact.

Module lin3h16_stop.
Import lin3e506_start lin3e525_pass lin3e227_start lin3h15_e525_plan lin3e20_zone lin3e223_place lin3e224_cross lin3e221_loop lin3e226_space
 lin3e230_fire lin3e38_fin lin3e93_sweep lin3e255_tick lin3e257_gate lin3e503_direct lin3e508_dist lin3e526_stop lin3h14_open lin3h15_e504_hist
 lin3h15_e504_class lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_range lin3h16_e513_gap lin3h16_e513_seed lin3h16_open
 lin3h17_e546_gate lin3e201_apply lin3e35_kap lin3e219_path lin3e197_dash lin3e226_train lin3e225_path.
Local Open Scope nat_scope.
Local Opaque due.
Lemma open_sizes n :
 7+(upperP (level n)+upperP (level n))<=exitSize n /\ exitSize n+3<=third (level n).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
Definition rootW ka := let h:=@lin3x15_pay.payWidth true ka 0 in root ka h h 3.
Lemma limit3 ka : 5<=ka -> @rootLimit true ka 3.
Proof. intro K. exact (lin3h17_limit.origin_five ka 3 K ltac:(lia)). Qed.
Theorem open_rises ka y :
 5<=ka -> (2048*(p4 (upperP ka)*p4 (upperP ka))<=Z.of_N (N.of_nat (y-2)))%Z ->
 @bills true ka 0 3 (zStart ka y) (@line true ka 3 (openRow ka y) []) /\
 @fundsAt true ka 3 (openRow ka y).
Proof.
 intros K Y.
 assert (F0:@fundsAt true ka 0 (initialFields y)).
 { unfold fundsAt,frame,initialFields,writes. cbn [map seq].
   apply lin3e227_room.large_B0;[exact (lin3e42_fast.regA_PL ka 1 ltac:(lia))| |exact Y].
   exact (lin3e288_class.max_width _ (root_ok ka 0 0 0 ltac:(lia))). }
 destruct (@lin3x03_u_e595_bills.priced_bills true ka 0 3 (initialFields y) [] (openRow ka y) [] ltac:(lia) (limit3 ka K)
   (conj eq_refl eq_refl) F0 (open_calls ka y)) as (B & _ & F).
 split;[exact B|exact F].
Qed.
Lemma origin_checks ka : 5<=ka ->
 lin3e525_pass.tested lin3e15_inst.ucfz (upperP ka) (lo2K ka) (M2K ka) (@due true ka 3) (@writes true ka 3 2) /\
 merge_test (upperP ka) (D02K ka) (@payout true ka 0).
Proof.
 intro K.
 exact (@lin3x03_u_e546_all.all_dates true ka 3 2 0%N (Some 0%N) (Some 0%N) ltac:(lia)
   (proj1 (@limit_iff true ka 3 ltac:(lia)) (limit3 ka K)) (conj eq_refl eq_refl)).
Qed.
Lemma saved_limits ka j : 5<=ka ->
 (2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat j)%Z ->
 (Z.of_nat j<=2*@saved true ka 0 j /\ @saved true ka 0 j<=Z.of_nat j+32*p4 (upperP ka))%Z.
Proof.
 intros K L. unfold saved. rewrite lock_value.
 pose proof (lin3e288_class.max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M. change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z in M.
 destruct (@lin3h17_e557_band.actual_range true ka (2*0) 0 3 ltac:(lia) ltac:(lia) (limit3 ka K) eq_refl) as [A B].
 destruct (@lin3h17_e557_band.actual_range true ka (2*0+1) 1 3 ltac:(lia) ltac:(lia) (limit3 ka K) eq_refl) as [C D].
 split.
 - apply lin3e391_range.lower_at;[exact (lin3e42_fast.regA_PL ka 1 ltac:(lia))|exact L|exact A|lia].
 - apply (lin3e232_upper.frozen_upper ka j);[lia|lia|exact C].
Qed.
Lemma origin_limits n y :
 let ka:=level n in let e:=exitSize n in
 5<=ka -> (p4 e<=Z.of_nat y<=16*p4 e)%Z ->
 (Z.of_nat y<=2*@saved true ka 0 y /\ 2*@saved true ka 0 y<p4 (third ka))%Z.
Proof.
 intros ka e K [Y1 Y2]. destruct (open_sizes n) as [S1 S2]. fold ka e in S1,S2.
 pose proof (quad_le _ _ S1) as H1. rewrite (quad_plus 7),quad_plus in H1. change (p4 7) with 16384%Z in H1.
 pose proof (quad_le _ _ S2) as H2. rewrite quad_plus in H2. change (p4 3) with 64%Z in H2.
 pose proof (quad_pos (upperP ka)) as P0.
 assert (A:(p4 (upperP ka)<=p4 (upperP ka)*p4 (upperP ka))%Z) by nia.
 destruct (saved_limits ka y K ltac:(lia)) as [B C].
 split;[exact B|lia].
Qed.
Lemma request_stops n j :
 let ka:=level n in let row:=@lin3h16_e526_test.requestRow true ka j in let d:=rootW ka in
 5<=ka ->
 (Z.of_nat j<=2*@saved true ka 0 j /\ 2*@saved true ka 0 j<p4 (third ka))%Z -> @fundsAt true ka 3 (@firstRow true ka j) ->
 stops d [] row [] (@due true ka 3).
Proof.
 intros ka row d K [A B] F. unfold row,lin3h16_e526_test.requestRow. rewrite first_shape in F |- *.
 destruct (origin_checks ka K) as [Law Merge].
 set (rs:=@writes true ka 3 2) in *.
 assert (U:5<=upperP ka) by (unfold upperP,Pnx;lia).
 destruct (@lin3h17_e595_range.regular_lands true ka 0 ltac:(lia) (@lin3h17_e557_band.at_four true ka 0 ltac:(lia) (limit3 ka K))) as [(L & V & W) Tight].
 change (@exitPay true ka (2*0+3) 2) with (@payout true ka 0) in L,V,W,Tight.
 assert (E:lin3e525_tick.lastPaid (upperP ka) (@due true ka 3) rs=@payout true ka 0) by
   exact (@last_out true ka 3 2 ltac:(lia) ltac:(lia)).
 assert (X:outR d (@due true ka 3) (length rs)=@payout true ka 0).
 { unfold rs,writes. rewrite length_map,length_seq. unfold payout,exitPay,outR. reflexivity. }
 cbn [stops frame]. fold rs.
 split.
 - split.
   + split.
     * exact (conj (root_ok ka _ _ 3 ltac:(lia))
         (conj (Nat.le_trans 4 5 _ ltac:(lia) U) Law)).
     * change (merge_test (upperP ka) (D02K ka) (lin3e525_tick.lastPaid (upperP ka) (@due true ka 3) rs) /\
          lin3e525_tick.lastPaid (upperP ka) (@due true ka 3) rs=outR d (@due true ka 3) (length rs)).
       rewrite E,X. auto.
   + split;[exact F|]. rewrite X. split.
     * split;[exact L|]. split;[exact V|]. unfold lin3e273_merge.gate. apply Bool.orb_true_iff. left. exact W.
     * change (0<=@saved true ka 0 j)%Z. lia.
 - split;[exact U|]. exact (conj Tight B).
Qed.
Theorem origin_stops n y :
 let ka:=level n in let e:=exitSize n in
 5<=ka -> (p4 e<=Z.of_nat y<=16*p4 e)%Z -> stopsAt ka y (rootW ka).
Proof.
 intros ka e K Y. split;[reflexivity|].
 destruct (open_rises ka y K (entry_funds n y (proj1 Y))) as [_ F].
 pose proof (request_stops n y K (origin_limits n y K Y) F) as S.
 cbv zeta in S. fold ka in S. rewrite (@amount_at true ka 3) in S. exact S.
Qed.
End lin3h16_stop.

Module lin3h17_eleven.
Import Znumtheory Zpow_facts lin3e38_up lin3e93_sweep lin3e223_place lin3e227_relay lin3e230_fire lin3e508_dist lin3e560_gap lin3e512_turn lin3h15_e504_update
 lin3h15_e505_step lin3h16_e512_turn lin3h16_e513_seed lin3h17_base lin3h17_limit lin3h17_e512_turn lin3h17_e514_place lin3e41_tow lin3e20_zone lin3e281_clear
 lin3h11_token lin3h16_open lin3h16_exact.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Lemma exit_line ka y d e :
 5<=ka -> dP d=upperP ka ->
 exitZone ka y d e=
 @line true ka 4 (refreshed 2 (Z.to_nat (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)))) [].
Proof.
 intros K Hd. unfold exitZone. generalize (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)). intro tok.
 cbn [zoneT lin3e281_clear.cleared]. unfold lin3e281_clear.empty_row,exitRow.
 assert (Sh:openRow ka y=(2,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (@lin3h16_e507_seq.fee true ka 0),Some (@lin3h16_e513_gap.lock true ka 0 y)))
   by exact (@lin3h16_e513_seed.first_shape true ka y).
 rewrite Sh. cbn [lin3h15_e505_step.frame]. unfold lin3e38_up.rsOf. cbn [fst]. rewrite Hd.
 rewrite <-(due_line ka 3).
 rewrite (@lin3h15_e504_update.drop_row true ka 3 2 (upperP ka) (PeanoNat.Nat.lt_le_incl 4 _ K) ltac:(lia)).
 unfold lin3h15_e505_step.line,refreshed,startRow,lin3h15_e505_step.frame.
 replace (Z.to_N tok-2)%N with (N.of_nat (Z.to_nat tok-2)) by lia. reflexivity.
Qed.
Lemma token_loaded ka e v :
 2<=e -> strongPrice (S (e+third ka)) v -> loadedW ka v.
Proof.
 intros E [Lo _]. unfold loadedW.
 pose proof (quad_le (third ka+4) (S (S (e+third ka))) ltac:(lia)) as A. rewrite quad_plus in A. change (p4 4) with 256%Z in A.
 assert (H:upperP ka+upperP ka+7<=third ka) by (unfold third,Pnx;lia).
 pose proof (quad_le _ _ H) as X. rewrite !quad_plus in X. change (p4 7) with 16384%Z in X.
 pose proof (quad_pos (third ka)). pose proof (quad_pos (upperP ka)).
 revert Lo A X H0 H1. generalize (p4 (S (S (e+third ka)))) (p4 (third ka)) (p4 (upperP ka)*p4 (upperP ka))%Z. intros;lia.
Qed.
Definition exitTok ka y (d:ldat) (e:nat) : nat :=
 Z.to_nat (tokT [d] [exitRow ka y] (balanceAt ka (17+8*3) (2+2*3)) (e-2)).
Definition elevenZone ka (v:nat) : list lev :=
 @line true ka 11 (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)) [@placed true ka 2 v].
Local Opaque tokT.
End lin3h17_eleven.

Module lin3h22_blank.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e223_place lin3e508_dist lin3e560_gap lin3h17_e512_turn lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e213_train lin3h18_touch lin3h20_cycle.
Local Open Scope nat_scope.
Lemma fresh_ready ka p tok : 3<=ka -> 2*Pnx (upperP ka)+5<=p -> strongPrice p tok ->
 lin3e525_tick.readyGap (lin3e41_fin.d3K ka 0 0 0) ([],N.of_nat (tok-2),None,None).
Proof.
 intros K HP [Lo _].
 change (lin3e34_tr.B0of (Pnx (upperP ka)) (lin3e40_l3.M3K ka)<=Z.of_N (N.of_nat (tok-2)))%Z.
 apply lin3e227_room.large_B0.
 - exact (lin3e42_fast.regA_PL ka 2 K).
 - unfold lin3e40_l3.M3K.
   pose proof (Z.mul_div_le (4^Z.of_nat (lin3e38_lvl.PL ka 2)-(12*Z.of_nat (lin3e38_lvl.PL ka 2)+16)) 4 ltac:(lia)) as A.
   change (Z.of_nat (Pnx (upperP ka))) with (Z.of_nat (lin3e38_lvl.PL ka 2)). lia.
 - set (C:=Pnx (upperP ka)) in *.
   pose proof (quad_le (S (S (S (S (S (S (C+C))))))) (S p) ltac:(lia)) as A.
   rewrite !fourS,quad_plus in A. rewrite fourS in Lo.
   pose proof (quad_pos C) as B. rewrite nat_N_Z.
   assert (X:(1<=p4 C*p4 C)%Z) by (apply (Z.mul_le_mono_nonneg 1 _ 1);lia).
   revert A X Lo. generalize (p4 C*p4 C)%Z. generalize (p4 p). intros a b A X Lo. lia.
Qed.
Lemma amount_calls ka :
 callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)=@lin3h22_values.amountAt true ka 1 /\
 callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)=@lin3h22_values.amountAt true ka 2 /\
 callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)=@lin3h22_values.amountAt true ka 3.
Proof. rewrite !call_amount. unfold lin3h22_values.amountAt. split;[reflexivity|]. split;reflexivity. Qed.
End lin3h22_blank.

Module lin3h22_cycle.
Import Znumtheory Zpow_facts lin3h17_e512_turn lin3h18_touch lin3h20_cycle.
Local Open Scope nat_scope.
Lemma amount_call_at ka u :
 callAmount ka (2*S u+2) (@lin3h17_e512_turn.refund true ka (2*u+2))=@lin3h22_values.amountAt true ka u.
Proof. rewrite call_amount. unfold lin3h22_values.amountAt. reflexivity. Qed.
End lin3h22_cycle.

Module lin3h30_exit.
Import Znumtheory Zpow_facts lin3e227_relay lin3h15_e504_hist lin3h15_e525_plan.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Lemma due_form ka Q : @lin3h15_e504_hist.due true ka Q = balanceAt ka (17+8*Q) (2+2*Q).
Proof. rewrite (@lin3h15_e525_plan.amount_at true ka Q). reflexivity. Qed.
End lin3h30_exit.

Module lin3h30_seg.
Import Znumtheory Zpow_facts lin3h17_limit lin3h22_values lin3h30_ladder.
Local Open Scope nat_scope.
Lemma after_ladder ka : 5<=ka ->
 @ladder true ka 4 0 [@lin3h22_values.amountAt true ka 4;(4*@lin3h22_values.amountAt true ka 4-3*@lin3h22_values.amountAt true ka 3)%Z].
Proof.
 intros K.
 split;[|split;[|exact I]].
 - unfold massAt. rewrite coef_zero.
   exact (@lin3ex6u_c_h22_values.amount_value true ka 4 ltac:(lia) (lin3h17_limit.origin_five ka (4*S (S 4)+3) ltac:(lia) ltac:(lia))).
 - unfold massAt. rewrite (coef_next 3 0 ltac:(lia)),!coef_zero.
   exact (@lin3ex6u_c_h22_values.mixed_value true ka 3 ltac:(lia) (lin3h17_limit.origin_five ka (4*S (S (S 3))+3) ltac:(lia) ltac:(lia))).
Qed.
End lin3h30_seg.

Module lin3h46_bridge.
Import Znumtheory Zpow_facts lin3e41_tow lin3h30_ladder lin3e41_fin lin3h32_line lin3h32_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation lad := (@ladder true).
Local Notation e2 ka := (d3K ka 17 17 0).
Lemma ladder_bridge ka u rs : forall k, (k+length rs<=S u)%nat -> lad ka u k rs -> ladderG (e2 ka) (W2 ka) u k rs.
Proof.
 induction rs as [|v t IH];intros k Hk L;[exact I|].
 cbn [length] in Hk. destruct L as (M & L). split.
 - apply (proj2 (lin3h32_rows.mass_bridge ka _ v)). cbn [dlam d3K]. rewrite <-lam3_T,<-(cf_coef u k ltac:(lia)). exact M.
 - exact (IH (S k) ltac:(lia) L).
Qed.
End lin3h46_bridge.

Module lin3h56_blank.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e223_place lin3e230_fire lin3e20_zone lin3e224_cross lin3e225_path lin3e226_space
 lin3e226_train lin3e219_path lin3e201_apply.
Local Open Scope nat_scope.
Lemma sizes_gap20 n : exitSize n+20<=third (level n).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
End lin3h56_blank.

Module lin3i28_link.
Import lin3e626_leaf lin3e38_up lin3r_rules lin3e221_loop lin3e93_sweep lin3e560_gap lin3e288_reserve lin3h24_row lin3h24_nine lin3e271_full lin3e20_zone
 lin3e514_deficit lin3e223_place lin3e34_tr lin3h22_values lin3e299_loose lin3e227_upper lin3e41_fin lin3h32_rows lin3e532_budget lin3h09_side lin3h12_route
 lin3e230_fire lin3h15_e505_step lin3e233_train lin3e242_limit lin3e226_space lin3h15_e504_hist lin3h16_e512_turn lin3h17_e512_turn lin3h20_cycle lin3e35_kap
 lin3e227_start lin3h05_origin lin3e137_cnt lin3e92_crossz lin3e526_stop lin3h17_limit lin3e233_mark lin3e41_tow lin3e281_clear lin3e279_rows lin3h11_token
 lin3h14_open lin3h16_open lin3h16_exact lin3e521_scale lin3e306_gap lin3e240_guard lin3e242_fall lin3e306_contact lin3h18_touch lin3h12_join lin3h17_eleven
 lin3h18_twelve lin3h22_cycle lin3e508_dist lin3e213_train lin3e570_row lin3e570_chain lin3e570_block lin3h46_bridge lin3h22_blank lin3h24_blank lin3h24_exit
 lin3h30_exit lin3h30_restart lin3h30_seg lin3h18_room lin3i25_sizes lin3i27_grow lin3h61_kind lin3h16_stop lin3h21_fail.
Local Open Scope nat_scope.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation irrFar := lin3h09_side.irrFar.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Opaque tokT rest4 credit4.
Definition carryLaw n kc jc kk : Prop := let ka:=level n in let C:=Pnx (upperP ka) in
 forall (tok p:nat), 2*C+6<=p -> p+4<=4*C+9 -> strongPrice p tok ->
 lin3h24_row.carries (d3K ka kc jc kk) [] (rowTwoState ka tok) [] (@amountAt true ka 4).
Definition rectLaw n kc jc kk (U Kk:nat) : Prop := let ka:=level n in
 lin3x17_row.rowRect (d3K ka kc jc kk) (lin3h32_rows.W2 ka) (fun u=>@amountAt true ka u) U Kk.
Lemma link_room o n Q : 5<=level n -> Q<=48 -> roomAtO o n Q.
Proof.
 intros K HQ. pose proof K as N1. unfold level in N1. apply lin3h18_room.exact_roomO;[lia| |].
 - rewrite lin3e92_crossz.pK_l.
   assert (P:(N.of_nat (level n)+400<=4*lin3e35_kap.lK (level n))%N).
   { destruct (le_lt_dec 9 (level n)) as [K9|K9].
     - pose proof (lin3e35_kap.lK_4 (level n) ltac:(lia)) as L4. pose proof (lin3ex6_far.far_big (level n) K9) as P. rewrite <-L4 in P. lia.
     - unfold level in K9. destruct n as [|[|[|[|[|n]]]]];[lia| | | | |lia];vm_compute;discriminate. }
   revert P. generalize (lin3e35_kap.lK (level n)). intros l P. lia.
 - destruct (le_lt_dec 3 n) as [N3|N3].
   + destruct (lin3e137_cnt.kL_form (S n)) as (q & r & Hq & Em & Hr & Ek). destruct (Nat.even (S n));lia.
   + pose proof lin3e137_cnt.kL_vals as (_ & _ & V2 & V3 & _). destruct n as [|[|[|n]]];[lia| | |lia];lia.
Qed.
Definition call12 ka := callAmount ka 4 (@lin3h17_e512_turn.refund true ka 2).
Definition left12 ka tok := lin3e306_descend.left_gap (Pnx (upperP ka)) (@lin3h17_e513_gap.rest true ka 2 tok).
Definition gap12 n tok g :=
 let C:=Pnx (upperP (level n)) in
 Z.to_nat (rest4 (PEof C) (exitSize n+third (level n)+3-1) (lin3e306_gap.deficit C (call12 (level n)) (left12 (level n) tok)) g).
Definition tok12 n tok :=
 let C:=Pnx (upperP (level n)) in
 Z.to_nat (credit4 (PEof C) (exitSize n+third (level n)+3-1) (lin3e306_gap.deficit C (call12 (level n)) (left12 (level n) tok))
   (contact_mass C (call12 (level n)) (left12 (level n) tok))).
Definition valueTwo ka := let x2:=@amountAt true ka 2 in let x3:=@amountAt true ka 3 in let x4:=@amountAt true ka 4 in (4*(4*x4-3*x3)-3*(4*x3-3*x2))%Z.
Definition feeTwo ka := let x1:=@amountAt true ka 1 in let x2:=@amountAt true ka 2 in let x3:=@amountAt true ka 3 in
 lin3e271_full.train_cost (Pnx (upperP ka)) (4*x2-3*x1)%Z (4*x3-3*x2)%Z.
Definition saveTwo ka (tok:nat) := let x1:=@amountAt true ka 1 in let x2:=@amountAt true ka 2 in
 lin3e288_reserve.save (Pnx (upperP ka)) (N.of_nat (tok-2)) x1 (4*x2-3*x1)%Z.
Definition close28Z n (tok g v:nat) : Z :=
 let ka:=level n in let C:=Pnx (upperP ka) in
 let E2:=finalSize (PEof C) (lin3e226_space.exitSize n+third ka+3-1) in
 failTok (S (Pnx C)) (E2-2) g v (lin3e529_amount.stopValue C (valueTwo ka) (feeTwo ka) (saveTwo ka tok))
   (lin3e529_amount.stopMass C (valueTwo ka) (feeTwo ka) (saveTwo ka tok)).
Definition close28 n (tok g v:nat) : N := Z.to_N (close28Z n tok g v).
Lemma entry_big n : 12<=exitSize n.
Proof. pose proof (lin3h16_open.open_scales n) as Sc. unfold lin3e233_mark.scales3 in Sc. lia. Qed.
Section Link.
Variable n:nat.
Variables kc jc kk:nat.
Local Notation ka := (level n).
Local Notation e := (lin3e226_space.exitSize n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation E := (lin3e226_space.exitSize n+third (level n)+3).
Local Notation E2 := (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)).
Local Notation E3 := (3+lin3e233_train.z3 (S (Pnx (Pnx (upperP (level n)))))
  (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)-2)).
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation d0 := (rootW (level n)).
Local Notation zE := (S (lin3e233_train.z3 (S (Pnx (Pnx (upperP (level n)))))
  (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)-2))).
Local Notation rootD h := (lin3e255_tick.root (level n) h h 3).
Local Notation frame27 := (@frame true (level n) 27 (@lin3h16_e512_turn.lastRow true (level n) 12 (@lin3h17_e512_turn.refund true (level n) 10))).
Local Notation due27 := (@lin3h15_e504_hist.due true (level n) 27).
Hypothesis K : 5<=ka.
Let first_seven v := @lin3h17_e595_handoff.seven_calls true ka v ltac:(clear - K;lia) (origin_five ka 11 K ltac:(lia)).
Lemma Rooms Q : Q<=48 -> roomAtO true n Q. Proof. exact (link_room true n Q K). Qed.
Theorem link_eleven FbN tail (y f res:nat) (mid:Q*tape) :
 (p4 e<=Z.of_nat y<=16*p4 e)%Z -> creditAt res e f -> E+2<=res ->
 irrFar n FbN true e f tail 0 (zStart ka y) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\
  strongPrice (S (e+third ka)) (exitTok ka y d0 e) /\
  irrFar n FbN false E (exitGap ka y d0 e f) tail 11 (elevenZone ka (exitTok ka y d0 e)) dst /\
  (Z.of_nat f-24*p4 E<=Z.of_nat (exitGap ka y d0 e f))%Z /\ exitGap ka y d0 e f<=f.
Proof.
 intros Y Cr Fit Far.
 pose proof (origin_stops n y K Y) as St.
 assert (Res:(38*p4 E<=Z.of_nat f)%Z) by (apply (credit_reserve res e E f);[lia|exact Fit|exact Cr]).
 destruct St as [Hd Stp].
 pose proof (open_scales n) as Sc.
 assert (J:child_size [d0]=third ka) by (cbn [child_size];rewrite Hd;reflexivity).
 pose proof (entry_big n) as E2'.
 pose proof (quad_pos E) as PE.
 destruct (open_rises ka y K (entry_funds n y (proj1 Y))) as [B3 _].
 destruct (lin3ex6u_c_x06_base.rises_keep n FbN tail true e f _ _ mid 0 3
    (Rooms 2 ltac:(lia)) B3 Far) as (c3 & Run3 & Far3).
 assert (Far3':irrFar n FbN true (S (S (e-2))) f tail 3 (zoneT [d0] [exitRow ka y] []) c3).
 { replace (S (S (e-2))) with e by (clear - E2';lia). cbn [zoneT]. rewrite Hd. exact Far3. }
 assert (F0:3+z3 (child_size [d0]) (e-2)=E) by (rewrite J;unfold z3;clear - E2';lia).
 assert (High:(32*p4 (3+z3 (child_size [d0]) (e-2))<=Z.of_nat f)%Z) by (rewrite F0;clear - PE Res;lia).
 destruct (lin3h12_token.exit_stepT n FbN 3 d0 [] (exitRow ka y) [] c3 (e-2) f tail Hd
     ltac:(rewrite J;exact Sc) High (Rooms 3 ltac:(clear;lia))
     (previous_short _ _ _ _ _ Stp) Far3') as (SP & c4 & Run4 & Far4 & Le & Inv).
 rewrite J in SP. replace (z3 (third ka) (e-2)) with (e+third ka) in SP by (unfold z3;clear - E2';lia).
 change (strongPrice (S (e+third ka)) (exitTok ka y d0 e)) in SP.
 pose proof (token_loaded ka e _ ltac:(clear - E2';lia) SP) as L.
 rewrite F0 in Far4,Inv.
 change (irrFar n FbN false E (exitGap ka y d0 e f) tail 4 (exitZone ka y d0 e) c4) in Far4.
 rewrite (exit_line ka y d0 e ltac:(lia) Hd) in Far4.
 destruct (lin3ex6u_c_x06_base.rises_keep n FbN tail false E (exitGap ka y d0 e f) _ _ c4 4 7
    (Rooms 10 ltac:(lia)) (proj1 (first_seven _ L)) Far4) as (dst & Run & Next).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (evstep_trans _ _ _ _ Run4 Run))|].
 split;[exact SP|]. split;[exact Next|]. split;[|exact Le].
 change (Z.of_nat f-16*p4 E<=Z.of_nat (exitGap ka y d0 e f))%Z in Inv. clear - PE Inv. lia.
Qed.
Lemma left_short tok : strongPrice (S (e+third ka)) tok -> lin3e306_gap.short_gap C (@lin3h17_e513_gap.rest true ka 2 tok).
Proof.
 intro SP. pose proof (entry_big n) as E2'. pose proof (sizes_gap n) as SG. assert (TC:third ka=S C) by reflexivity.
 destruct (@lin3h18_call.short_rest true ka 2 (S (e+third ka)) tok K (origin_five ka 7 K ltac:(clear;lia))
   ltac:(unfold spacing,PEof;(clear - E2' SG TC;lia)) ltac:(clear - E2' TC;lia) SP) as [A B].
 split;[exact A|]. clear - A B. lia.
Qed.
Theorem link_twelve FbN tail (f res tok0 g11:nat) (mid:Q*tape) :
 creditAt res e f -> strongPrice (S (e+third ka)) tok0 ->
 irrFar n FbN false E g11 tail 11 (elevenZone ka tok0) mid ->
 (Z.of_nat f-24*p4 E<=Z.of_nat g11)%Z -> g11<=f -> E2+3<=res ->
 exists dst:Q*tape, mid -[tm]->* dst /\
  strongPrice (S (E-1+PEof C)) (tok12 n tok0) /\
  irrFar n FbN true E2 (gap12 n tok0 g11) tail 12 (twelveZone ka (tok12 n tok0)) dst /\
  (Z.of_nat f-24*p4 E-24*p4 E2<=Z.of_nat (gap12 n tok0 g11))%Z /\ gap12 n tok0 g11<=f.
Proof.
 intros Cr SP Far Lo Hi Fit.
 pose proof (lin3h20_adm.top_adm ka K) as Adm.
 assert (EE:E2=E+PEof C+1) by (unfold finalSize;lia).
 pose proof (entry_big n) as E2'.
 pose proof (sizes_gap n) as SG.
 assert (TC:third ka=S C) by reflexivity.
 pose proof (token_loaded ka e _ ltac:(lia) SP) as L.
 pose proof (proj2 (first_seven tok0 L)) as O.
 pose proof (@lin3h18_call.refund_rich true ka 2 K (origin_five ka 7 K ltac:(lia))) as Ri.
 set (v:=@lin3h17_e513_gap.rest true ka 2 tok0) in *.
 pose proof (left_short tok0 SP) as Sh. fold v in Sh.
 assert (Sc:scales4 (PEof C) (E-1)) by (unfold scales4,PEof;lia).
 destruct (lin3ex6u_c_x06_w_h18_touch.call_touch ka 4 (@lin3h17_e512_turn.refund true ka 2) (d3K ka 0 0 0) v K
   (origin_five ka 11 K ltac:(lia)) Ri O eq_refl Adm Sh) as (dd & Hd0 & De & Refill).
 change (callAmount ka 4 (@lin3h17_e512_turn.refund true ka 2)) with (call12 ka) in De.
 pose proof (quad_pos E) as PE. pose proof (quad_pos E2) as PE2.
 pose proof (quad_le E E2 ltac:(lia)) as LE.
 assert (Res:(38*p4 (S E2)<=Z.of_nat f)%Z) by (apply (credit_reserve res e (S E2) f);[lia|lia|exact Cr]).
 rewrite fourS in Res.
 assert (Room:roomAtO true n 11) by (apply Rooms;lia).
 destruct (lin3e537_cross.lone_range _ _ Adm) as (_ & X0 & X1).
 destruct (lin3h09_frozen.frozen_stepT n FbN 11 [dd] _ C (call12 ka) v mid (E-1) g11 tail
   Room Sc ltac:(clear - PE PE2 LE Res Lo;lia) (lin3e540_cross.descend_sound _ _ _ _ _ _ _ De)
   ltac:(replace (S (E-1)) with E by lia;cbn [zoneT];rewrite Hd0;exact Far))
   as (Price & dst & Run & Next & Le & Inv).
 change (2*4+3) with 11 in Refill. rewrite Refill in Next.
 exists dst. split;[exact Run|]. split;[exact (Price (lin3e42_fast.regA_PL ka 2 ltac:(lia)) X0 X1)|]. split;[exact Next|].
 change (Z.of_nat g11-16*p4 E2<=Z.of_nat (gap12 n tok0 g11))%Z in Inv.
 change (gap12 n tok0 g11<=g11) in Le.
 split;[clear - PE2 Inv Lo;lia|clear - Le Hi;lia].
Qed.
(* dates 12 to 27, with what both kinds of contact at 27 read *)
Theorem link_twentyseven FbN tail (g12 tok:nat) (mid:Q*tape) :
 carryLaw n kc jc kk -> strongPrice (S (E-1+PEof C)) tok ->
 irrFar n FbN true E2 g12 tail 12 (twelveZone ka tok) mid ->
 exists h (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN true (S (S (E2-2))) g12 tail 27 (zoneT [rootD h; d2] [frame27; rowTwoState ka tok] []) dst /\
  scales3 (S (Pnx C)) (E2-2) /\ lin3h24_row.carries (rootD h) [d2] frame27 [rowTwoState ka tok] due27.
Proof.
 intros Ca2 Pr Far.
 pose proof (sizes_gap n) as SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (HP & HQ & Sc & EE & E3e & LE & LE3).
 change (e+S C+3) with E in HP,HQ,Sc,EE,E3e,LE,LE3.
 change (S (4*C+8)) with (S (Pnx C)) in Sc,E3e.
 pose proof (origin_five ka 40 K ltac:(clear;lia)) as H40.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as D.
 destruct (@lin3ex6u_c_h24_two.three_states true ka _ ltac:(lia) H40 D (fresh_ready ka (S (E-1+PEof C)) tok ltac:(lia) ltac:(clear - HP;lia) Pr))
   as (z1 & z2 & R1 & R2 & R3 & _).
 cbv zeta in R3. rewrite (lin3h24_blank.two_state ka tok) in R3.
 destruct (amount_calls ka) as (A1 & A2 & A3). rewrite <-A1 in R1. rewrite <-A2 in R2. rewrite <-A3 in R3.
 change (lin3e514_deficit.upstairs ka) with C in R1,R2,R3.
 pose proof (lin3h20_cycle.twentyseven_bills ka tok z1 z2 _ K R1 R2 R3) as Bills.
 destruct (lin3ex6u_c_x06_base.rises_keep n FbN tail true E2 g12 _ _ mid 12 15
   (Rooms 26 ltac:(clear;lia)) Bills Far) as (dst & Run & Far2).
 destruct (lin3h24_blank.first_full ka K (lin3h24_blank.ready_twelve ka tok z1 z2 _ K R1 R2 R3)) as [h Fu].
 exists h,dst. split;[exact Run|]. rewrite <-EE. split;[exact Far2|]. split;[exact Sc|].
 exact (both_carry ka tok d2 h _ ltac:(lia) eq_refl Fu eq_refl (Ca2 tok _ HP HQ Pr)).
Qed.
Lemma link_shape h tok t :
 let ds:=[rootD h; d2] in let rows:=[frame27; rowTwoState ka tok] in
 lin3h24_row.carries (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
 zoneT ds (cleared ds rows due27 t) [] =
 @lin3h15_e505_step.line true ka 28 (startRow 14 (@lin3h17_e512_turn.refund true ka 12)) [lin3e34_tr.lvOf C (rowTwoAfter ka t)].
Proof.
 intros ds rows Ca. unfold ds,rows. cbn [zoneT cleared].
 destruct (exit_root ka 12 27 14 _ h _ _ [lin3e34_tr.lvOf C (rowTwoAfter ka t)] eq_refl eq_refl ltac:(lia) Ca) as [T Eq].
 rewrite T. rewrite <-Eq. f_equal. f_equal.
 change (dP d2) with C. f_equal.
 change (callAmount ka 12 (@lin3h17_e512_turn.refund true ka 10)) with (callAmount ka (2*S 4+2) (@lin3h17_e512_turn.refund true ka (2*4+2))).
 rewrite (amount_call_at ka 4).
 unfold lin3e281_clear.empty_row,rowTwoState,rowTwoAfter. cbv zeta. unfold lin3e38_up.rsOf. cbn [fst].
 rewrite lin3h30_restart.newL_two. cbn [removelast]. reflexivity.
Qed.
Lemma amount_two h tok g v :
 let ds:=[rootD h; d2] in let rows:=[frame27; rowTwoState ka tok] in
 lin3h24_row.carries (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
 failT ds rows due27 (E2-2) g v=close28Z n tok g v.
Proof.
 intros ds rows Ca. unfold ds,rows,failT,close28Z.
 destruct (exit_root ka 12 27 14 _ h _ _ [] eq_refl eq_refl ltac:(lia) Ca) as [T _].
 change (callAmount ka 12 (@lin3h17_e512_turn.refund true ka 10)) with (callAmount ka (2*S 4+2) (@lin3h17_e512_turn.refund true ka (2*4+2))) in T.
 rewrite (amount_call_at ka 4) in T.
 pose proof (@lin3ex6u_c_h24_two.out_two true ka K (origin_five ka 27 K ltac:(clear;lia))) as O. cbv zeta in O.
 pose proof (lin3h24_nine.outR_three ka kc jc kk (@amountAt true ka 4) 2) as O3. rewrite O in O3.
 cbn [child_size]. change (dP d2) with C.
 destruct frame27 as [[[rs G] [g0|]] [gf|]] eqn:Fr;try (exfalso;exact Ca).
 unfold rowTwoState.
 cbn [leafReading leafMass leafData fst snd lin3e281_last.lastRow lin3e257_budget.brief length].
 cbn [lin3e257_budget.brief] in T. rewrite T. change (dP d2) with C.
 rewrite O3. reflexivity.
Qed.
Lemma link_exit Fb tail h tok p b c :
 let s1:=3+lin3e233_train.z3 (S (Pnx C)) p in
 lin3h24_row.carries (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
 scales3 (S (Pnx C)) p -> (32*p4 s1<=Z.of_nat b)%Z ->
 irrFar n Fb true (S (S p)) b tail 27 (zoneT [rootD h; d2] [frame27; rowTwoState ka tok] []) c ->
 exists dst (g' tk:nat), c -[tm]->* dst /\
  irrFar n Fb false s1 g' tail 28
    (@lin3h15_e505_step.line true ka 28 (startRow 14 (@lin3h17_e512_turn.refund true ka 12)) [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tk))]) dst /\
  g'<=b /\ (Z.of_nat b-16*p4 s1<=Z.of_nat g')%Z /\ strongPrice (S (lin3e233_train.z3 (S (Pnx C)) p)) tk.
Proof.
 intros s1 Ca Sc Pay Far.
 pose proof (lin3h12_token.exit_stepT n Fb 27 (rootD h) [d2] frame27 [rowTwoState ka tok] c p b tail) as X.
 cbv zeta in X. rewrite <-(lin3h30_exit.due_form ka 27) in X.
 change (child_size [rootD h; d2]) with (S (Pnx C)) in X.
 destruct (X eq_refl Sc Pay (Rooms 27 ltac:(clear;lia))
   (previous_short _ _ _ _ _ (carries_stops _ _ _ _ _ Ca)) Far) as (Pr2 & dst & Run & Far2 & G1 & G2).
 rewrite (link_shape h tok _ Ca) in Far2. rewrite <-(Z_nat_N (tokT _ _ _ _)) in Far2.
 eexists dst,_,_. split;[exact Run|]. split;[exact Far2|]. split;[exact G1|]. split;[exact G2|exact Pr2].
Qed.
(* a rear that closes at date 27 on the end of the level below: the amount is named *)
Theorem link_close FbN (g12 tok v:nat) (mid:Q*tape) :
 carryLaw n kc jc kk -> strongPrice (S (E-1+PEof C)) tok -> lin3e249_guard.scales5 E3 v ->
 (38*p4 E2<=Z.of_nat g12<=p4 (lin3e233_train.z3 (S (Pnx C)) (E2-2)))%Z ->
 irrFar n FbN true E2 g12 (lin3e52_even.fzV (S v) 0inf) 12 (twelveZone ka tok) mid ->
 let a:=close28 n tok g12 v in exists dst:Q*tape, (2<=a)%N /\ bandV (v+E3) a /\ mid -[tm]->+ dst /\
  farK n FbN lin3e626_kind.PlainB (v+E3) 28
   (@lin3h15_e505_step.line true ka 28 (startRow 14 (@lin3h17_e512_turn.refund true ka 12)) [lin3e34_tr.lvOf C (rowTwoAfter ka a)]) dst.
Proof.
 intros Ca2 Pr S5 [Lo Hi] Far a.
 destruct (link_twentyseven FbN _ g12 tok mid Ca2 Pr Far) as (h & c27 & Run2 & Far2 & Sc & Ca).
 pose proof (lin3e526_stop.previous_short _ _ _ _ _ (carries_stops _ _ _ _ _ Ca)) as Sh.
 pose proof (lin3e508_dist.quad_pos (E2-2)) as P0. pose proof (lin3e508_dist.quad_le (E2-2) E2 ltac:(clear;lia)) as P1.
 rewrite (lin3h30_exit.due_form ka 27) in Sh.
 destruct (exit_fail_exact n FbN 27 (rootD h) [d2] frame27 [rowTwoState ka tok] c27 (E2-2) g12 v
   eq_refl Sc S5 ltac:(split;[clear - P0 P1 Lo;lia|exact Hi]) (Rooms 27 ltac:(clear;lia)) Sh Far2)
   as (dst & A2' & Bd & Run & End).
 rewrite <-(lin3h30_exit.due_form ka 27) in A2',Bd,End. rewrite (amount_two h tok g12 v Ca) in A2',Bd,End. fold (close28 n tok g12 v) in A2',Bd,End. fold a in A2',Bd,End.
 exists dst. split;[exact A2'|]. split;[exact Bd|]. split;[exact (evstep_progress_trans _ _ _ _ Run2 Run)|].
 rewrite (link_shape h tok a Ca) in End.
 exact End.
Qed.
Lemma link_restart FbN tail (a:bool) (s g:nat) (mid:Q*tape) (z:list lev) :
 irrFar n FbN a s g tail 28 (@lin3h15_e505_step.line true ka 28 (startRow 14 (@lin3h17_e512_turn.refund true ka 12)) z) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN a s g tail 31 (rowAt ka 14 z) dst /\
  @lin3h18_cycle.rowReady true ka 14 (@lin3h17_e512_turn.refund true ka 12).
Proof.
 intros Far.
 pose proof (@lin3h18_call.refund_rich true ka 12 K (origin_five ka 27 K ltac:(clear;lia))) as Ri.
 destruct (@lin3h20_cycle.start_three true ka 14 _ z ltac:(lia) (origin_five ka 31 K ltac:(clear;lia)) (conj eq_refl eq_refl) Ri) as (B & Y).
 destruct (lin3ex6u_c_x06_base.rises_keep n FbN tail a s g _ _ mid 28 3
   (Rooms 30 ltac:(clear;lia)) B Far) as (dst & Run & Far2).
 exists dst. exact (conj Run (conj Far2 Y)).
Qed.
Theorem link_thirtyone FbN tail (f g12 tok res:nat) (mid:Q*tape) :
 carryLaw n kc jc kk -> creditAt res e f -> E3+3<=res ->
 strongPrice (S (E-1+PEof C)) tok ->
 irrFar n FbN true E2 g12 tail 12 (twelveZone ka tok) mid ->
 (Z.of_nat f-24*p4 E-24*p4 E2<=Z.of_nat g12)%Z -> g12<=f ->
 exists (g28 tok2:nat) (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN false E3 g28 tail 31 (rowAt ka 14 [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tok2))]) dst /\
  @lin3h18_cycle.rowReady true ka 14 (@lin3h17_e512_turn.refund true ka 12) /\
  strongPrice (S (lin3e233_train.z3 (S (Pnx C)) (E2-2))) tok2 /\
  (38*p4 E3<=Z.of_nat g28)%Z /\ (Z.of_nat f-24*p4 E-24*p4 E2-16*p4 E3<=Z.of_nat g28)%Z /\ g28<=f.
Proof.
 intros Ca2 Cr Fit Pr Far Lo Hi.
 pose proof (sizes_gap n) as SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (HP & HQ & _ & EE & E3e & LE & LE3).
 change (e+S C+3) with E in HP,HQ,EE,E3e,LE,LE3.
 change (S (4*C+8)) with (S (Pnx C)) in E3e.
 assert (Res:(38*p4 (S E3)<=Z.of_nat f)%Z) by (apply (lin3h12_join.credit_reserve res e (S E3) f);[lia|lia|exact Cr]).
 rewrite fourS in Res.
 pose proof (lin3e508_dist.quad_pos E) as PE. pose proof (lin3e508_dist.quad_le E E2 LE) as L1.
 pose proof (lin3e508_dist.quad_le E2 E3 ltac:(lia)) as L2.
 assert (Pay:(32*p4 E3<=Z.of_nat g12)%Z) by (clear - PE L1 L2 Res Lo;lia).
 destruct (link_twentyseven FbN tail g12 tok mid Ca2 Pr Far) as (h & c27 & Run2 & Far2 & Sc & Ca).
 destruct (link_exit FbN tail h tok (E2-2) g12 c27 Ca Sc Pay Far2) as (c28 & g28 & tok2 & Run3 & Far3 & G1 & G2 & Pr2).
 assert (G38':(38*p4 E3<=Z.of_nat g28)%Z) by (clear - PE L1 L2 Res Lo G2;lia).
 destruct (link_restart FbN tail false E3 g28 c28 _ Far3)
   as (c31 & Run4 & Far4 & Rd).
 exists g28,tok2,c31.
 split;[exact (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ Run2 Run3) Run4)|].
 split;[exact Far4|]. split;[exact Rd|].
 split;[exact Pr2|]. split;[exact G38'|]. split;[clear - Lo G2;lia|clear - G1 Hi;lia].
Qed.
(* the third row's birth, dates 31 to 47 *)
Lemma fifth_row U Kk : rectLaw n kc jc kk U Kk -> 12<=U -> 6<=Kk ->
 [@amountAt true ka 4;(4*@amountAt true ka 4-3*@amountAt true ka 3)%Z]=lin3e570_row.rowList d2 (@amountAt true ka 0) 5.
Proof.
 intros R HU HK. set (rs4:=[@amountAt true ka 4;(4*@amountAt true ka 4-3*@amountAt true ka 3)%Z]).
 apply (lin3ex6u_c_h50_bridge.ladder_ledger d2 _ (fun u=>@amountAt true ka u) U Kk R 4 rs4);[|reflexivity].
 exact (lin3h46_bridge.ladder_bridge ka 4 rs4 0 ltac:(unfold rs4;cbn [length];lia) (lin3h30_seg.after_ladder ka ltac:(lia))).
Qed.
End Link.
Local Notation am k u := (@lin3h22_values.amountAt true k u).
Local Notation tollL := lin3e227_upper.tollL.
Local Notation eOf n := (lin3e226_space.exitSize n).
Local Notation CC n := (Pnx (upperP (level n))).
Local Notation E2 n := (lin3e242_limit.finalSize (PEof (CC n)) (eOf n+third (level n)+3-1)).
Local Notation zE n := (S (lin3e233_train.z3 (S (Pnx (CC n))) (E2 n-2))).
Local Notation E3 n := (3+lin3e233_train.z3 (S (Pnx (CC n))) (E2 n-2)).
Local Opaque lin3h22_values.amountAt.
Lemma link_size n : farX (eOf n) (CC n) 1=E3 n.
Proof.
 pose proof (entry_big n) as E2'. revert E2'.
 unfold farX,farE,exitOf,touchOf,rowP,lin3e242_limit.finalSize,lin3e233_train.z3,PEof,Pnx. change (third (level n)) with (S (CC n)). unfold Pnx. generalize (eOf n). intros e0 H. lia.
Qed.
Theorem link_grown n kc jc kk U K dsc FbN tail (g28 tok:nat) mid : let ka:=level n in
 5<=ka -> rectLaw n kc jc kk U K -> 12<=U -> 6<=K ->
 lin3e560_gap.strongPrice (zE n) tok -> (38*p4 (E3 n)<=Z.of_nat g28)%Z ->
 @lin3h18_cycle.rowReady true ka 14 (@lin3h17_e512_turn.refund true ka (14-2)) ->
 lin3h09_side.irrFar n FbN false (E3 n) g28 tail 31 (lin3h20_cycle.rowAt ka 14 [lin3e34_tr.lvOf (CC n) (lin3h30_restart.rowTwoAfter ka (N.of_nat tok))]) mid ->
 exists dst,mid -[tm]->* dst /\ lin3i27_grow.irrGrown n (lin3e41_fin.d3K ka kc jc kk) dsc FbN tail 0 g28 dst.
Proof.
 intros KA; subst KA; intros K5 R HU HK Pr G38 Y Far. pose proof (fun Q (H:Q<=48)=>link_room true n Q K5 H) as Room. pose proof R as (LD & RA & _).
 set (d2:=lin3e41_fin.d3K (level n) kc jc kk) in *.
 pose proof (lin3h56_blank.sizes_gap20 n) as SG. change (third (level n)) with (S (CC n)) in SG.
 destruct (lin3h24_blank.exit_sizes (eOf n) (CC n) ltac:(lia)) as (_ & _ & _ & _ & E3e & _ & _).
 change (eOf n+S (CC n)+3) with (eOf n+third (level n)+3) in E3e. change (S (4*CC n+8)) with (S (Pnx (CC n))) in E3e.
 set (C:=CC n) in *. set (zt:=lin3e233_train.z3 (S (Pnx C)) (E2 n-2)) in *. set (G:=(N.of_nat tok-2)%N).
 pose proof (lin3e299_loose.toll_room (Pnx C) (proj2 (proj2 RA))) as TR.
 pose proof Pr as [Lp _].
 change (3+zt=eOf n+7*C+21) in E3e. change (p4 (S (S zt))<=Z.of_nat tok)%Z in Lp.
 pose proof (lin3h12_route.four_le (S (Pnx C)+3) (S (S zt)) ltac:(unfold Pnx;lia)) as F4.
 rewrite lin3e214_end.p4plus in F4. change (p4 3) with 64%Z in F4.
 pose proof (lin3h12_route.four_le (C+C+6) (S (S zt)) ltac:(lia)) as F6. rewrite !lin3e214_end.p4plus in F6. change (p4 6) with 4096%Z in F6.
 assert (HG:(tollL (Pnx C)+4100+9*p4 (S (Pnx C))<=Z.of_N G)%Z) by (unfold G;lia).
 assert (HB:(2048*(p4 C*p4 C)<=Z.of_N G)%Z) by (unfold G;lia).
 pose proof (lin3ex6u_c_h50_bridge.rect_paid d2 _ (fun x=>am (level n) x) U K R 0 ltac:(lia) ltac:(lia)) as P0.
 destruct (lin3i33_row.long_gate d2 (am (level n) 0) G RA P0 HG) as (G0 & Toll & _).
 assert (Sl:lin3e570_lift.emptySlots d2 (am (level n) 0) 5 G [lin3e34_tr.lvOf C (lin3h30_restart.rowTwoAfter (level n) (N.of_nat tok))] []).
 { unfold lin3h30_restart.rowTwoAfter. cbv zeta. rewrite (fifth_row n kc jc kk K5 U K R HU HK).
   apply (lin3h52_entry.rect_slots d2 _ (fun x=>am (level n) x) U K R 5 2 G [] eq_refl ltac:(lia) ltac:(lia)).
   exact (lin3e227_room.large_B0 (dP d2) (dM d2) G RA (lin3e288_class.max_width d2 LD) HB). }
 destruct (lin3i32_birth.birth_longD d2 (am (level n) 0) G _ false (E3 n) g28 RA G0 Toll Sl) as (z & Act & E9).
 destruct (lin3h52_chain.root_runG n FbN tail 4 (lin3e570_row.rowIn d2 (am (level n) 0)) 5 14 false (E3 n) g28 _ false (E3 n) g28 z mid K5
   (fun _=>Room 46 ltac:(lia)) ltac:(lia) (origin_five (level n) 47 K5 ltac:(lia)) Y
   ltac:(intros i Hi;rewrite (lin3i32_exit.two_amount (level n) d2 _ U K (5+i) R ltac:(lia));f_equal;lia) Act G38 Far) as (dst & Run & F2 & Y2 & _).
 assert (Sp:lin3e521_scale.spacing (Pnx C) (S zt)) by (clear - E3e SG;unfold lin3e521_scale.spacing,PEof,Pnx;clearbody zt C;lia).
 assert (Sq:S (Pnx C)+2<=S zt) by (clear - E3e SG;unfold Pnx;clearbody zt C;lia).
 destruct (lin3h56_five.route_narrowD d2 (am (level n) 0) (zE n) tok RA
   Sp Sq Pr P0) as (_ & NS).
 replace (N.of_nat (tok-2)) with G in NS by (unfold G;lia).
 assert (EX:farX (eOf n) C 1=E3 n) by exact (link_size n).
 exists dst. split;[exact Run|]. unfold lin3i27_grow.irrGrown. cbv zeta.
 exists z. eexists _,_. split;[|split;[|split;[|split;[|exact Y2]]]].
 - fold C. rewrite EX. exact F2.
 - unfold lin3e570_chain.overRow. change (3*4^0-3) with 0.
   rewrite <-(lin3e570_block.kept_gap d2 (am (level n) 0) 0 (lin3h52_entry.rect_lam d2 _ (fun x=>am (level n) x) U K R)). exact E9.
 - reflexivity.
 - exact NS.
Qed.
Theorem open_to_grown n kc jc kk k2 j2 q2 (dsc:nat->ldat) FbN tail (y f res U Kk:nat) (mid:Q*tape) :
 let ka:=level n in let e:=lin3e226_space.exitSize n in let C:=Pnx (upperP ka) in
 5<=ka ->
 carryLaw n kc jc kk -> rectLaw n k2 j2 q2 U Kk -> 12<=U -> 6<=Kk ->
 (p4 e<=Z.of_nat y<=16*p4 e)%Z -> creditAt res e f -> farX e C 1+3<=res ->
 irrFar n FbN true e f tail 0 (zStart ka y) mid ->
 exists (g:nat) (dst:Q*tape), mid -[tm]->* dst /\
  irrGrown n (lin3e41_fin.d3K ka k2 j2 q2) dsc FbN tail 0 g dst /\ gapOK n f 0 g.
Proof.
 intros ka e C K Ca Re HU HK Y Cr Fit Far.
 pose proof (link_size n) as EX. fold ka e C in EX.
 pose proof (sizes_gap n) as SG. fold ka e in SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (_ & _ & _ & EE & E3e & LE & LE3).
 change (S (4*C+8)) with (S (Pnx C)) in E3e.
 change (e+S C+3) with (e+third ka+3) in EE,E3e,LE,LE3.
 rewrite EX in Fit.
 destruct (link_eleven n K FbN tail y f res mid Y Cr ltac:(fold ka e C;clear - Fit E3e LE LE3;lia) Far)
   as (c11 & Run1 & SP & Far1 & Lo1 & Hi1).
 destruct (link_twelve n K FbN tail f res _ _ c11 Cr SP Far1 Lo1 Hi1 ltac:(fold ka e C;clear - Fit E3e LE LE3;lia))
   as (c12 & Run2 & Pr & Far2 & Lo2 & Hi2).
 destruct (link_thirtyone n kc jc kk K FbN tail f _ _ res c12 Ca Cr Fit Pr Far2 Lo2 Hi2)
   as (g28 & tok2 & c31 & Run3 & Far3 & Rd & Pr2 & G38 & Lo3 & Hi3).
 destruct (link_grown n k2 j2 q2 U Kk dsc FbN tail g28 tok2 c31 K Re HU HK Pr2 G38 Rd Far3) as (dst & Run4 & Gr).
 exists g28,dst.
 split;[exact (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ Run1 Run2) Run3) Run4)|].
 split;[exact Gr|].
 unfold gapOK. fold ka e C. rewrite EX. split;[|exact Hi3].
 pose proof (lin3e508_dist.quad_pos (e+third ka+3)) as PE.
 pose proof (lin3e508_dist.quad_le (S (e+third ka+3)) (finalSize (PEof C) (e+third ka+3-1)) ltac:(unfold finalSize;lia)) as L1.
 pose proof (lin3e508_dist.quad_le (S (finalSize (PEof C) (e+third ka+3-1)))
   (3+lin3e233_train.z3 (S (Pnx C)) (finalSize (PEof C) (e+third ka+3-1)-2)) ltac:(unfold lin3e233_train.z3;clear - EE;lia)) as L2.
 rewrite fourS in L1,L2. fold ka e C in Lo3. clear - PE L1 L2 Lo3. lia.
Qed.
End lin3i28_link.

Module lin3c5_born.
(* The contact row forms directly above the second row.
   From root date 47 the proof uses the common ten visits. *)
Import Individual62.
Section Birth.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e93_sweep lin3e512_turn.
Local Open Scope nat_scope.
Local Notation farK := lin3h61_kind.farK.
Local Notation singleton := lin3e572_start.singleton.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation sentAt := lin3e570_slots.sentAt.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation am k u := (@lin3h22_values.amountAt true k u).
Local Notation ref k D := (@lin3h17_e512_turn.refund true k D).
Local Notation line k := (@lin3h15_e505_step.line true k).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (ref ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Section Born.
Variables (n kc jc kk U K:nat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation r2 := (am (level n) 0).
Hypothesis K5 : 5<=ka.
Hypothesis R : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u=>am ka u) U K.
Hypothesis HU : 12<=U.
Hypothesis HK : 6<=K.
Hypothesis Room : forall Q,Q<=46 -> lin3h05_origin.roomAtO true n Q.
Lemma limit_low Q : Q<=199 -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intro H. exact (lin3h17_limit.origin_five ka Q K5 H). Qed.
Theorem restart_kind FbN sk pk z c :
 farK n FbN sk pk 28 (line ka 28 (startRow 14 (ref ka 12)) z) c ->
 exists dst,c -[tm]->* dst /\ farK n FbN sk pk 31 (rowK ka 14 z) dst /\ readyK ka 14.
Proof.
 intro F. assert (Od:lin3h15_e505_clock.ordinary (2*14) (startRow 14 (ref ka 12))) by (split;reflexivity).
 pose proof (@lin3h18_call.refund_rich true ka 12 K5 (limit_low 27 ltac:(lia))) as Ri.
 destruct (@lin3h20_cycle.start_three true ka 14 (ref ka 12) z ltac:(lia) (limit_low 31 ltac:(lia)) Od Ri) as (B & Y).
 pose proof (@lin3h52_root.bills_routeD true ka 3 _ _ _ true 0 0 B) as T.
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lin3e227_relay.balanceAt ka (17+8*J) (2+2*J)) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) T)) as T'.
 destruct (lin3h61_kind.near_kind n FbN sk pk 28 3 true 0 _ true _ c ltac:(change (lin3e368_origin.origin true) with 1;lia) (Room 30 ltac:(lia)) T' F) as (dst & Run & F2).
 exists dst. split;[exact Run|]. split;[|exact Y]. rewrite (@lin3h52_chain.rowD_eq true). exact F2.
Qed.
Theorem born (dsc:nat->ldat) FbN kd sk pk t e1 (a:N) c :
 lin3e38_sz.RegSz (Pnx C) -> Pnx C+Pnx C+7<=t ->
 lin3h62_rows.kindCase kd sk pk t e1 -> (2<=a)%N ->
 (p4 t<=Z.of_N (a-2))%Z -> (Z.of_N a<=64*p4 t)%Z ->
 farK n FbN sk pk 28 (line ka 28 (startRow 14 (ref ka 12)) [lin3e34_tr.lvOf C (lin3h30_restart.rowTwoAfter ka a)]) c ->
 exists dst,c -[tm]->* dst /\ lin3i33_ten.irrBornK n d2 dsc FbN 0 kd e1 dst.
Proof.
 intros RS T1 KC A2 B1 B2 F. pose proof R as (LD & RA & _).
 pose proof (lin3e299_loose.toll_room (Pnx C) RS) as TR.
 pose proof (proj2 (lin3e297_threshold.costs_positive (Pnx C) RS)) as TP.
 pose proof (lin3h12_route.four_le (S (Pnx C)+3) t ltac:(unfold Pnx in *;lia)) as F4.
 rewrite lin3e214_end.p4plus in F4. change (p4 3) with 64%Z in F4.
 pose proof (lin3h12_route.four_le C (S (Pnx C)) ltac:(unfold Pnx;lia)) as F5.
 assert (Ri:(4096*(p4 C*p4 C)<=Z.of_N (a-2))%Z).
 { pose proof (lin3h12_route.four_le (C+C+6) t ltac:(unfold Pnx in *;lia)) as F6. rewrite !lin3e214_end.p4plus in F6. change (p4 6) with 4096%Z in F6. lia. }
 assert (HG:(tollL (Pnx C)+4100+9*p4 (S (Pnx C))<=Z.of_N (a-2))%Z) by lia.
 assert (HB:(2048*(p4 C*p4 C)<=Z.of_N (a-2))%Z) by lia.
 pose proof (lin3ex6u_c_h50_bridge.rect_paid d2 _ (fun x=>am ka x) U K R 0 ltac:(lia) ltac:(lia)) as P0. cbv beta in P0.
 destruct (lin3i33_row.long_gate d2 r2 (a-2)%N RA P0 HG) as (G0 & Toll & Band).
 destruct (restart_kind FbN sk pk _ c F) as (c1 & Run1 & F1 & Y1).
 assert (Sl:lin3e570_lift.emptySlots d2 r2 5 (a-2)%N [lin3e34_tr.lvOf C (lin3h30_restart.rowTwoAfter ka a)] []).
 { unfold lin3h30_restart.rowTwoAfter. cbv zeta. rewrite (lin3i28_link.fifth_row n kc jc kk K5 U K R HU HK).
   apply (lin3h52_entry.rect_slots d2 _ (fun x=>am ka x) U K R 5 2 (a-2)%N [] eq_refl ltac:(lia) ltac:(lia)).
   exact (lin3e227_room.large_B0 (dP d2) (dM d2) (a-2)%N RA (lin3e288_class.max_width d2 LD) HB). }
 destruct (lin3i32_birth.birth_longD d2 r2 (a-2)%N _ true 0 0 RA G0 Toll Sl) as (z & Act & E9).
 destruct (lin3i32_kind.root_runK n FbN sk pk 4 (rowIn d2 r2) 5 14 true 0 0 _ z c1 K5 (Room 46 ltac:(lia)) ltac:(lia) (limit_low 47 ltac:(lia)) Y1
   ltac:(intros i Hi;rewrite (lin3i32_exit.two_amount ka d2 _ U K (5+i) R ltac:(lia));f_equal;lia) Act F1) as (dst & Run2 & F2 & Y2).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|].
 set (u:=sentAt d2 r2 5 (a-2)%N) in *.
 exists sk,pk,t,a,z. exists (singleton (Pnx C) u). exists u.
 split;[exact F2|]. split;[exact KC|]. split;[exact A2|]. split;[lia|].
 split;[exact Band|]. split;[|exact (conj eq_refl Y2)].
 change (overRow d2 r2 0 z (singleton (Pnx C) u)).
 unfold lin3e570_chain.overRow. rewrite <-(lin3e570_block.kept_gap d2 r2 0 (lin3h52_entry.rect_lam d2 _ (fun x=>am ka x) U K R)). exact E9.
Qed.
End Born.
End Birth.
End lin3c5_born.

Module lin3h22_four.
Import lin3e8_arith Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e503_direct lin3e40_l3 lin3e41_fin lin3e20_zone
 lin3e514_deficit lin3e34_tr lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick lin3h22_values lin3h22_rises.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due lin3e39_inst.lam3.
Lemma newL_two P r a b : newL P r [a;b]=[r;4*r-3*a;4*(4*r-3*a)-3*b].
Proof. unfold newL. cbn [map trR]. unfold gOut. f_equal. f_equal;[lia|]. f_equal. lia. Qed.
Import lin3e39_inst.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma mixed_good ka U u : (5<=ka)%nat -> (S (S u)<=U)%nat -> rootLimit ka (4*S (S (S u))+3) ->
 lin3ex6u_c_h22_general.goodValue ka U (4*amountAt ka (S u)-3*amountAt ka u).
Proof.
 intros K HU L. exists (4*wt (S u)-3*wt u). split;[exact (lin3ex6u_c_h22_values.mixed_value ka u K L)|].
 split;[|exact (lin3x17_row.occurs_mixed u)].
 pose proof (wt_mono 0 (S u) ltac:(lia)). pose proof (wt_mono u (S u) ltac:(lia)).
 pose proof (wt_quad (S u)). pose proof (wt_mono (S (S u)) U ltac:(lia)). pose proof (wt_pos u). lia.
Qed.
Theorem fourth_tests ka : (5<=ka)%nat -> rootLimit ka 48 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 let d:=d3K ka 0 0 0 in let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in let x4:=amountAt ka 4 in
 budgeted d x4 [x3;4*x3-3*x2] /\
 lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2) /\
 merge_test (dP d) (dD0 d) (4*(4*x4-3*x3)-3*(4*x3-3*x2)).
Proof.
 intros K H Hd d x2 x3 x4.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (PL:forall Q, (Q<=48)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q 48 ltac:(lia) HQ H)).
 assert (V:forall v, lin3ex6u_c_h22_general.goodValue ka 6 v -> lo3K ka<=v<=M3K ka /\ lin3e15_ucls.LandG (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (Z.to_N v) /\
   merge_test (dP d) (dD0 d) v) by (intros v Gv;exact (lin3ex6u_c_h22_general.value_tests_at ka 6 v ltac:(lia) (PL (4*6+24)%nat ltac:(lia)) Hd Gv)).
 pose proof (lin3ex6u_c_h22_general.amount_good ka 6 3 ltac:(lia) ltac:(lia) (PL (4*S (S 3)+3)%nat ltac:(lia))) as A3.
 pose proof (lin3ex6u_c_h22_general.amount_good ka 6 4 ltac:(lia) ltac:(lia) (PL (4*S (S 4)+3)%nat ltac:(lia))) as A4.
 pose proof (mixed_good ka 6 2 ltac:(lia) ltac:(lia) (PL (4*S (S (S 2))+3)%nat ltac:(lia))) as A23.
 pose proof (mixed_good ka 6 3 ltac:(lia) ltac:(lia) (PL (4*S (S (S 3))+3)%nat ltac:(lia))) as A34.
 assert (A234:lin3ex6u_c_h22_general.goodValue ka 6 (4*(4*x4-3*x3)-3*(4*x3-3*x2))).
 { exists (4*(4*wt 4-3*wt 3)-3*(4*wt 3-3*wt 2)).
   pose proof (lin3ex6u_c_h22_values.mixed_value ka 3 ltac:(lia) (PL (4*S (S (S 3))+3)%nat ltac:(lia))) as M34.
   pose proof (lin3ex6u_c_h22_values.mixed_value ka 2 ltac:(lia) (PL (4*S (S (S 2))+3)%nat ltac:(lia))) as M23.
   fold x2 x3 x4 in M34,M23. split;[unfold vL in *;lia|]. split.
   - pose proof (wt_quad 2). pose proof (wt_quad 3). pose proof (wt_quad 4). pose proof (wt_quad 5).
     pose proof (wt_mono 0 4 ltac:(lia)). pose proof (wt_pos 2). lia.
   - exists 4%nat,2%nat. split;[lia|]. rewrite (lin3h32_rows.cf_coef 4 2 ltac:(lia)). pose proof (lin3h30_ladder.wt_add 0 2) as W2e. pose proof (lin3h30_ladder.wt_add 0 3) as W3e. pose proof (lin3h30_ladder.wt_add 0 4) as W4e. cbn [Nat.add] in W2e,W3e,W4e. rewrite W2e,W3e,W4e. unfold lin3h32_line.cfL. change (Z.of_nat (4-2)) with 2. change (Z.of_nat 2) with 2. change (Z.of_nat 3) with 3. change (Z.of_nat 4) with 4. generalize (wt 0). generalize lam3. clear. intros l w. unfold muL. ring. }
 fold x2 x3 x4 in A3,A4,A23,A34.
 assert (E:lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2)).
 { unfold lastPaid. rewrite newL_two. reflexivity. }
 split;[|split;[exact E|exact (proj2 (proj2 (V _ A234)))]].
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 split.
 - constructor;[exact (proj1 (V _ A3))|]. constructor;[exact (proj1 (V _ A23))|constructor].
 - change (dP d) with (upstairs ka). rewrite newL_two.
   constructor;[destruct (V _ A4) as (X & Y & _);exact (conj X Y)|].
   constructor;[destruct (V _ A34) as (X & Y & _);exact (conj X Y)|].
   constructor;[destruct (V _ A234) as (X & Y & _);exact (conj X Y)|constructor].
Qed.
End Line.
Import Znumtheory Zpow_facts lin3h17_limit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due.
Theorem origin_fourth ka : (5<=ka)%nat ->
 let d:=d3K ka 0 0 0 in
 let x2:=@amountAt true ka 2 in let x3:=@amountAt true ka 3 in let x4:=@amountAt true ka 4 in
 budgeted d x4 [x3;4*x3-3*x2] /\
 lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2) /\
 merge_test (dP d) (dD0 d) (4*(4*x4-3*x3)-3*(4*x3-3*x2)).
Proof.
 intro K.
 exact (@lin3h22_four.fourth_tests true ka ltac:(lia) (lin3h17_limit.origin_five ka 48 ltac:(lia) ltac:(lia))
   (lin3h20_admt.origin_digit ka ltac:(lia))).
Qed.
Local Opaque lin3h22_values.amountAt.
Theorem origin_ranges ka : (5<=ka)%nat ->
 let x:=@amountAt true ka in let c:=4*x 3%nat-3*x 2%nat in let good:=fun v=>lo3K ka<=v<=M3K ka in
 0<=lo3K ka /\ 4*M3K ka<=4^Z.of_nat (Pnx (lin3e223_place.upperP ka)) /\
 good (x 0%nat) /\ good (x 1%nat) /\ good (4*x 2%nat-3*x 1%nat) /\ good c /\ good (4*(4*x 4%nat-3*x 3%nat)-3*c).
Proof.
 intro K. cbv zeta beta.
 pose proof (lin3h17_limit.origin_five ka 48 K ltac:(lia)) as H48. pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (PL:forall Q, (Q<=48)%nat -> @rootLimit true ka Q)
   by (intros Q HQ;exact (@lin3h17_e546_cut.prior_limit true ka Q 48 ltac:(lia) HQ H48)).
 assert (D:lin3e41_tow.LvD (d3K ka 0 0 0)) by exact (lin3e41_fin.lvg3_T ka ltac:(lia)).
 pose proof (lin3e288_class.max_width _ D) as MW. change (4*M3K ka<=4^Z.of_nat (Pnx (lin3e223_place.upperP ka))) in MW.
 assert (L0:0<=lo3K ka) by (destruct D as (_ & _ & _ & X & _);exact X).
 assert (V:forall v, @lin3ex6u_c_h22_general.goodValue true ka 6 v -> lo3K ka<=v<=M3K ka)
   by (intros v Gv;exact (proj1 (@lin3ex6u_c_h22_general.value_tests_at true ka 6 v ltac:(lia) (PL (4*6+24)%nat ltac:(lia)) Hd Gv))).
 pose proof (fun u H H2=>V _ (@lin3ex6u_c_h22_general.amount_good true ka 6 u K H2 (PL (4*S (S u)+3)%nat H))) as A.
 pose proof (fun u H H2=>V _ (@lin3h22_four.mixed_good true ka 6 u K H2 (PL (4*S (S (S u))+3)%nat H))) as M.
 destruct (lin3h22_four.origin_fourth ka K) as ((_ & _ & (_ & Fa)) & _). rewrite newL_two in Fa.
 inversion Fa as [|? ? _ Fb]. inversion Fb as [|? ? _ Fc]. inversion Fc as [|? ? Fd _].
 exact (conj L0 (conj MW (conj (A 0%nat ltac:(lia) ltac:(lia)) (conj (A 1%nat ltac:(lia) ltac:(lia)) (conj (M 1%nat ltac:(lia) ltac:(lia)) (conj (M 2%nat ltac:(lia) ltac:(lia)) (proj1 Fd))))))).
Qed.
End lin3h22_four.

Module lin3i31_laws.
Import Znumtheory Zpow_facts lin3e28_cert lin3e221_loop lin3e93_sweep lin3e560_gap lin3h17_limit lin3e41_tow lin3e526_scan lin3e288_reserve lin3h22_four
 lin3e40_l3 lin3e39_inst lin3e508_dist lin3e20_zone lin3e514_deficit lin3e223_place lin3e27_geo lin3h17_e546_cut lin3h17_e546_gate lin3e41_fin lin3e42_fast
 lin3e229_hit lin3h22_values lin3h22_rises lin3h24_row lin3h24_nine lin3e213_train.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Theorem carries_at ka j tok p :
 let C:=upstairs ka in
 (5<=ka)%nat -> lin3x17_hit.hitCert ka 2 1 j ->
 (2*C+6<=p)%nat -> (p+4<=4*C+9)%nat -> strongPrice p tok ->
 carries (d3K ka j j 0) [] (rowTwoState ka tok) [] (@amountAt true ka 4).
Proof.
 intros C K Cert HP HQ [Lo Hi].
 pose proof (lin3h17_limit.origin_five ka 48 ltac:(lia) ltac:(lia)) as H48.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (PL:forall Q, (Q<=48)%nat -> @rootLimit true ka Q)
   by (intros Q HQ0;exact (@lin3h17_e546_cut.prior_limit true ka Q 48 ltac:(lia) HQ0 H48)).
 set (x1:=@amountAt true ka 1). set (x2:=@amountAt true ka 2). set (x3:=@amountAt true ka 3). set (x4:=@amountAt true ka 4).
 set (b:=4*x2-3*x1). set (c:=4*x3-3*x2). set (G:=N.of_nat (tok-2)).
 set (e:=d3K ka j j 0).
 assert (D:LvD e) by exact (lvg3_T ka ltac:(lia)).
 assert (R:RegA C) by exact (regA_PL ka 2 ltac:(lia)).
 destruct (lin3h22_four.origin_ranges ka K) as (L0 & MW & _ & B1 & Bb & Bc & Bd). change (Pnx (upperP ka)) with C in MW.
 fold x1 x2 b in B1,Bb. fold x2 x3 c in Bc. fold x2 x3 x4 c in Bd. cbv beta in B1,Bb,Bc,Bd.
 destruct (lin3h22_four.origin_fourth ka ltac:(clear - Hd K;lia)) as (Bu & El & Mt). fold x2 x3 x4 c in Bu,El,Mt.
 change (dP (d3K ka 0 0 0)) with C in El,Mt.
 set (d:=4*(4*x4-3*x3)-3*c) in *.
 fold d in Bd.
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 1 ltac:(lia) (PL (4*S (S (S 1))+3)%nat ltac:(lia))) as Mb. fold x1 x2 b in Mb.
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 2 ltac:(clear - K;lia) (PL (4*S (S (S 2))+3)%nat ltac:(clear;lia))) as Mc. fold x2 x3 c in Mc.
 pose proof (@lin3ex6u_c_h22_values.mixed_value true ka 3 ltac:(clear - Hd K;lia) (PL (4*S (S (S 3))+3)%nat ltac:(clear - Hd;lia))) as M34. fold x3 x4 in M34.
 pose proof (@lin3ex6u_c_h24_two.mass_sign true ka ltac:(clear - Hd K;lia) (PL 40%nat ltac:(clear - Hd;lia))) as Ms.
 assert (O:b<=d).
 { pose proof lam3_ge as Lg. pose proof (wt_quad 3) as Q3. pose proof (wt_pos 1). pose proof (wt_pos 2). pose proof (wt_pos 3).
   apply (Z.mul_le_mono_pos_l _ _ (lam3-1));[(clear - Hd Lg; lia)|].
   assert (Md:vL lam3 (kap3K ka) d=4*vL lam3 (kap3K ka) (4*x4-3*x3)-3*vL lam3 (kap3K ka) c) by (unfold d,vL;ring).
   rewrite M34,Mc in Md. unfold vL in Mb at 1. unfold vL in Md at 1.
   match type of Ms with 0<= ?f0 * ?m0 => revert Mb Md Ms;generalize m0;generalize f0 end. intros f m Mb Md Ms.
   assert (X:0<=(16*wt 4-24*wt 3+5*wt 2+3*wt 1)*(f*m)) by (apply Z.mul_nonneg_nonneg;[(clear - H H0 H1 Hd Q3; lia)|exact Ms]).
   replace ((lam3-1)*d) with ((lam3-1)*d+kap3K ka-kap3K ka) by ring. rewrite Md.
   replace ((lam3-1)*b) with ((lam3-1)*b+kap3K ka-kap3K ka) by ring. rewrite Mb.
   apply Z.le_0_sub. match goal with |- 0 <= ?e0 => replace e0 with ((16*wt 4-24*wt 3+5*wt 2+3*wt 1)*(f*m)) by ring end. exact X. }
 assert (P2:(2<=C)%nat) by (unfold C,upstairs,Pnx;clear;lia).
 pose proof (hit_bounds C b c d P2 ltac:(clear - Bb Hd L0 b;lia) ltac:(clear - Bc Hd L0 c;lia) ltac:(clear - Bd C Hd MW O b d;lia) ltac:(clear - Bc C Hd MW c;lia) O ltac:(clear - Bd C Hd MW d;lia)) as Y0.
 assert (W:winC (2*S C+2) j j 0 (Z.to_N (hitY C b c d) mod 4^N.of_nat (S j))=true).
 { exact (lin3x17_row.hit_mixed ka 1 j b c d Cert Mb Mc Y0). }
 assert (Sc:scanned e x4 [x3;c]).
 { split;[exact Bu|]. split;[change (dP e) with C;change (dD0 e) with (dD0 (d3K ka 0 0 0));rewrite El;exact Mt|].
   change (dP e) with C. rewrite El. unfold e. rewrite (lin3h24_nine.outR_three ka j j 0 x4 (length [x3;c])). cbn [length]. symmetry.
   exact (@lin3ex6u_c_h24_two.out_two true ka ltac:(lia) (PL (4*S (S 4)+3)%nat ltac:(lia))). }
 assert (Ri:rich C G).
 { unfold rich,G. rewrite nat_N_Z.
   pose proof (quad_le (S (S (S (S (S (S (S (C+C)))))))) (S p) ltac:(lia)) as A.
   rewrite !fourS,quad_plus in A. pose proof (quad_pos C) as B.
   assert (X:1<=p4 C*p4 C) by (apply (Z.mul_le_mono_nonneg 1 _ 1);(clear - B C Hd;lia)).
   rewrite fourS in Lo. revert A X Lo. generalize (p4 C*p4 C). generalize (p4 p). clear. intros a q A X Lo. lia. }
 pose proof (second_full e G x1 b c x4 [x3;c] D R Sc Ri) as SF. cbv zeta in SF. change (dP e) with C in SF. rewrite El in SF.
 destruct (SF ltac:((clear - B1 Hd L0 x1; lia)) ltac:((clear - Bb Hd L0 b; lia)) ltac:((clear - Bd C Hd MW O b d; lia)) ltac:((clear - Bc Hd L0 c; lia)) ltac:((clear - Bc C Hd MW c; lia)) O ltac:((clear - Bd C Hd MW d; lia)) W) as (Fu & Sh).
 change (dP e) with C in Fu,Sh.
 unfold rowTwoState. fold C x1 x2 x3 b c G. cbn [carries]. split;[reflexivity|]. split;[exact Fu|].
 split;[unfold C,upstairs,Pnx;change (dP e) with (Pnx (upperP ka));unfold Pnx;(clear - Hd;lia)|].
 change (dP e) with C. rewrite El. apply (short_last C G x1 b _ _ R);[(clear - B1 Hd L0 x1;lia)|(clear - Bb Hd L0 b;lia)|(clear - Bd C Hd MW O b d;lia)|exact Sh|].
 unfold G. rewrite nat_N_Z.
 pose proof (quad_le (p+4) (S (Pnx C)) ltac:(unfold Pnx;(clear - C HQ Hd;lia))) as A. rewrite quad_plus in A. change (p4 4) with 256 in A.
 pose proof (quad_le C p ltac:(lia)) as A2. rewrite <-p4_eq in MW. pose proof (quad_pos C) as Qp.
 revert A A2 Hi MW Qp. destruct B1 as [_ B1]. revert B1. generalize (M3K ka),(p4 p),(p4 C),(p4 (S (Pnx C))). clear. intros. lia.
Qed.
Theorem carry_law n : (5<=level n)%nat -> exists j, lin3i28_link.carryLaw n j j 0.
Proof.
 intro K. destruct (lin3x17_hit.hit_cert (level n) 2 1 ltac:(clear - K;lia) ltac:(clear;lia)) as [j Cert]. exists j. intros tok p HP HQ Pr.
 exact (carries_at (level n) j tok p K Cert HP HQ Pr).
Qed.
End lin3i31_laws.
