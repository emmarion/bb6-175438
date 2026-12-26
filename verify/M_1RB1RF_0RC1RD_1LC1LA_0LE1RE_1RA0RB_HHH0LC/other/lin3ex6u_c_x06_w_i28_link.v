From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e226_space lin3e227_start lin3e230_fire lin3e233_mark lin3e233_train lin3e240_guard lin3e242_fall lin3e242_limit lin3e255_tick lin3e271_full lin3e279_rows lin3e281_clear lin3e288_reserve lin3e299_loose lin3e306_contact lin3e306_descend lin3e306_gap lin3e34_tr lin3e35_kap lin3e38_up lin3e41_fin lin3e41_tow lin3e42_fast lin3e508_dist lin3e512_turn lin3e514_deficit lin3e520_gaps lin3e521_scale lin3e525_tick lin3e532_budget lin3e560_gap lin3e570_block lin3e570_chain lin3e570_row lin3e570_slots lin3e582_path lin3e92_crossz lin3e93_sweep lin3ex6_far lin3ex6u_c_h18_call lin3ex6u_c_h24_two lin3ex6u_c_h30_ladder lin3ex6u_c_h50_bridge lin3ex6u_c_h52_entry lin3ex6u_c_i28_link lin3ex6u_c_x03_u_h18_cycle lin3ex6u_c_x06_base lin3ex6u_c_x06_w_h16_open lin3ex6u_c_x06_w_h16_stop lin3ex6u_c_x06_w_h17_prefix lin3ex6u_c_x06_w_h18_touch lin3ex6u_c_x06_w_h18_twelve lin3ex6u_c_x06_w_h20_adm lin3ex6u_c_x06_w_h20_cycle lin3ex6u_c_x06_w_h22_cycle lin3ex6u_c_x06_w_h24_blank lin3ex6u_c_x06_w_h30_seg lin3ex6u_c_x06_w_h31_seg lin3h05_origin lin3h09_down lin3h09_side lin3h11_token lin3h12_join lin3h12_route lin3h13_price lin3h13_start lin3h13_zone lin3h14_open lin3h15_e504_hist lin3h15_e505_step lin3h16_e512_turn lin3h16_e526_test lin3h16_exact lin3h16_open lin3h17_e512_turn lin3h17_e513_gap lin3h17_e546_cut lin3h17_e546_gate lin3h17_eleven lin3h17_limit lin3h17_prefix lin3h18_cycle lin3h18_room lin3h18_touch lin3h18_twelve lin3h20_admt lin3h20_cycle lin3h22_blank lin3h22_cycle lin3h22_values lin3h24_blank lin3h24_exit lin3h24_nine lin3h24_row lin3h30_exit lin3h30_ladder lin3h30_restart lin3h30_seg lin3h41_mass lin3h46_bridge lin3h56_blank lin3h56_five lin3i25_sizes lin3i27_grow lin3i28_link lin3r_rules lin3x03_pay lin3x03_u_h20_cycle lin3x06_base lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_up.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3e93_sweep lin3e227_start lin3h05_origin lin3h09_side lin3h12_route lin3e230_fire lin3e137_cnt lin3e92_crossz lin3e560_gap lin3e582_path lin3e512_turn lin3h15_e505_step lin3h17_limit lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows lin3h09_down lin3h11_token lin3h13_zone lin3h13_start lin3h13_price lin3h14_open lin3h16_open lin3h16_exact.
Import ListNotations.
From L3 Require Import lin3e521_scale lin3e306_gap lin3e240_guard lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3h17_prefix lin3h18_touch lin3h12_join lin3h17_eleven lin3h18_twelve lin3e288_reserve lin3e42_fast lin3h22_cycle lin3h24_row lin3h24_nine lin3h30_ladder lin3e508_dist lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3h15_e504_hist lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e299_loose lin3e213_train lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e42_fast.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h41_mass lin3e570_row lin3e570_slots lin3e570_chain lin3e570_block lin3h46_bridge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h16_exact lin3h16_open lin3h17_eleven lin3h17_prefix lin3h18_twelve lin3h18_touch lin3h13_price lin3h20_cycle lin3h22_cycle lin3h22_blank lin3h24_blank lin3h24_exit lin3h24_nine lin3h30_exit lin3h30_restart lin3h30_seg lin3e137_cnt lin3e92_crossz lin3h18_room lin3i25_sizes lin3i27_grow.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation irrFar := lin3h09_side.irrFar.
From L3 Require Import lin3i28_link.
Local Open Scope nat_scope.
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma link_room o n Q : 9<=level n<=level n -> Q<=48 -> roomAtO o n Q.
Proof.
 intros K HQ. apply lin3h18_room.exact_roomO.
 - lia.
 - rewrite lin3e92_crossz.pK_l. pose proof (lin3e35_kap.lK_4 (level n) ltac:(lia)) as L4.
   pose proof (lin3ex6_far.far_big (level n) ltac:(lia)) as P. rewrite <-L4 in P.
   revert P. generalize (lK (level n)). intros l P. lia.
 - destruct (lin3e137_cnt.kL_form (S n)) as (q & r & Hq & Em & Hr & Ek). unfold level in K.
   destruct (Nat.even (S n));lia.
Qed.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque tokT gapT rest4 credit4.
Section Link.
Variable n:nat.
Local Notation birthLaw := (lin3i28_link.birthLaw n).
Local Notation ka := (level n).
Local Notation e := (lin3e226_space.exitSize n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation E := (lin3e226_space.exitSize n+third (level n)+3).
Local Notation E2 := (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)).
Local Notation d0 := (@lin3h16_e526_test.descriptor true (level n)).
Hypothesis K : 9<=ka<=ka.
Lemma link_wide Q : Q<=48 -> roomAtO true n Q.
Proof. intro H. exact (link_room true n Q K H). Qed.
Theorem link_eleven FbN tail (y f res:nat) (mid:Q*tape) :
 lin3ex6u_c_x06_base.openLevel ka -> (p4 e<=Z.of_nat y<=16*p4 e)%Z -> creditAt res e f -> E+2<=res ->
 irrFar n FbN true e f tail 0 (zStart ka y) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\
  strongPrice (S (e+third ka)) (exitTok ka y d0 e) /\
  irrFar n FbN false E (exitGap ka y d0 e f) tail 11 (elevenZone ka (exitTok ka y d0 e)) dst /\
  (Z.of_nat f-24*p4 E<=Z.of_nat (exitGap ka y d0 e f))%Z /\ exitGap ka y d0 e f<=f.
Proof.
 intros Op Y Cr Fit Far.
 pose proof (lin3ex6u_c_x06_w_h16_stop.origin_stops n y K Y) as St.
 pose proof (lin3x06_base.stop_three n y f d0 St) as T4.
 assert (Res:(38*p4 E<=Z.of_nat f)%Z) by (apply (credit_reserve res e E f);[lia|exact Fit|exact Cr]).
 destruct St as [Hd Stp].
 pose proof (open_scales n) as Sc.
 assert (J:child_size [d0]=third ka) by (cbn [child_size];rewrite Hd;reflexivity).
 assert (E2':12<=e) by (unfold scales3 in Sc;lia).
 pose proof (quad_pos E) as PE. pose proof (quad_le e E ltac:(lia)) as LE.
 destruct (lin3ex6u_c_x06_w_h16_open.open_rises ka y ltac:(lia) (entry_funds n y (proj1 Y))) as [B3 _].
 destruct (lin3ex6u_c_x06_base.rises_open n FbN tail true e f _ _ mid ltac:(lia) Op (link_wide 2 ltac:(lia)) B3
   ltac:(clear - PE LE Res;lia) Far) as (c3 & Run3 & Far3).
 assert (Far3':irrFar n FbN true (S (S (e-2))) f tail 3 (zoneT [d0] [exitRow ka y] []) c3).
 { replace (S (S (e-2))) with e by (clear - E2';lia). cbn [zoneT]. rewrite Hd. exact Far3. }
 assert (F0:3+z3 (child_size [d0]) (e-2)=E) by (rewrite J;unfold z3;clear - E2';lia).
 assert (High:(16*p4 (3+z3 (child_size [d0]) (e-2))<=Z.of_nat f)%Z) by (rewrite F0;clear - PE Res;lia).
 assert (Paid:paidG (e-2)<=f).
 { pose proof (paidG_eq (e-2)) as Pd. pose proof (quad_le (e-2) E ltac:(lia)) as Mo. clear - Pd Mo PE Res. lia. }
 assert (SP:strongPrice (S (e+third ka)) (exitTok ka y d0 e)).
 { destruct (exit_priced n FbN 3 d0 [] (exitRow ka y) [] c3 (e-2) f tail Hd
     ltac:(rewrite J;exact Sc) Paid High ltac:(pose proof I;lia) (link_wide 3 ltac:(lia))
     (previous_short _ _ _ _ _ Stp) Far3') as [SP _].
   unfold exitTok.
   rewrite J in SP. replace (z3 (third ka) (e-2)) with (e+third ka) in SP by (unfold z3;clear - E2';lia).
   exact SP. }
 pose proof (token_loaded ka e _ ltac:(clear - E2';lia) SP) as L.
 pose proof (bills_testsF ka 7 4 _ _ false E (exitGap ka y d0 e f) (lin3ex6u_c_x06_w_h17_prefix.origin_prefix ka _ K L)) as T7.
 rewrite (exit_line ka y d0 e ltac:(lia) Hd) in T4.
 fold (exitTok ka y d0 e) in T4.
 pose proof (tests_app _ _ 1 7 3 _ _ _ _ _ _ _ _ _ _ _ _ T4 T7) as T.
 destruct (scheduleY n FbN tail 8 3 true e f _ false E _ _ c3
   ltac:(pose proof I;lia) ltac:(intros _;apply link_wide;lia)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ T) Res Far3) as (dst & Run2 & Far2 & Inv & Le2).
 exists dst.
 split;[exact (evstep_trans _ _ _ _ Run3 Run2)|]. split;[exact SP|]. split;[exact Far2|]. split;[exact Inv|exact Le2].
Qed.
Theorem link_twelve FbN tail (y f res:nat) (mid:Q*tape) :
 creditAt res e f ->
 strongPrice (S (e+third ka)) (exitTok ka y d0 e) ->
 irrFar n FbN false E (exitGap ka y d0 e f) tail 11 (elevenZone ka (exitTok ka y d0 e)) mid ->
 (Z.of_nat f-24*p4 E<=Z.of_nat (exitGap ka y d0 e f))%Z -> exitGap ka y d0 e f<=f ->
 E2+3<=res ->
 exists (g12 tok:nat) (dst:Q*tape), mid -[tm]->* dst /\
  strongPrice (S (E-1+PEof C)) tok /\
  irrFar n FbN true E2 g12 tail 12 (twelveZone ka tok) dst /\
  (Z.of_nat f-24*p4 E-24*p4 E2<=Z.of_nat g12)%Z /\ g12<=f.
Proof.
 intros Cr SP Far Lo Hi Fit.
 pose proof (lin3ex6u_c_x06_w_h20_adm.top_adm ka K) as Adm.
 assert (EE:E2=E+PEof C+1) by (unfold finalSize;lia).
 set (tok0:=exitTok ka y d0 e) in *. set (g11:=exitGap ka y d0 e f) in *.
 pose proof (open_scales n) as Sc3.
 assert (E2':12<=e) by (unfold scales3 in Sc3;lia).
 pose proof (sizes_gap n) as SG.
 assert (TC:third ka=S C) by reflexivity.
 pose proof (token_loaded ka e _ ltac:(lia) SP) as L.
 pose proof (lin3ex6u_c_x06_w_h18_twelve.prefix_ordinary ka tok0 K L) as O.
 assert (S2:lin3x15_pay.anyDate ka 2) by (exact I).
 assert (S4:lin3x15_pay.anyDate ka 4) by (exact I).
 pose proof (@lin3ex6u_c_h18_call.refund_rich true ka 2 ltac:(lia) S2 (origin_small ka 7 ltac:(lia) ltac:(lia))) as Ri.
 set (v:=@lin3h17_e513_gap.rest true ka 2 tok0) in *.
 assert (Sh:lin3e306_gap.short_gap C v).
 { destruct (@lin3ex6u_c_h18_call.short_rest true ka 2 (S (e+third ka)) tok0 ltac:(lia) S2 (origin_small ka 7 ltac:(lia) ltac:(lia))
     ltac:(unfold spacing,PEof;lia) ltac:(lia) SP) as [A B].
   fold v in A,B. split;[exact A|]. clear - A B. lia. }
 assert (Sc:scales4 (PEof C) (E-1)) by (unfold scales4,PEof;lia).
 destruct (lin3ex6u_c_x06_w_h18_touch.call_touch ka 4 (@refund true ka 2) (d3K ka 0 0 0) v (E-1) g11 ltac:(lia) S4
   (origin_small ka 11 ltac:(lia) ltac:(lia)) Ri O eq_refl Adm Sh Sc) as (dd & Hd0 & De & Te).
 cbv zeta in Te.
 set (x:=callAmount ka 4 (@refund true ka 2)) in *.
 set (g12:=Z.to_nat (rest4 (PEof C) (E-1) (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v)) g11)) in *.
 set (tok:=Z.to_nat (credit4 (PEof C) (E-1) (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v)) (contact_mass C x (lin3e306_descend.left_gap C v)))) in *.
 replace (S (E-1)) with E in Te by lia.
 pose proof (quad_pos E) as PE. pose proof (quad_pos E2) as PE2.
 pose proof (quad_le E E2 ltac:(lia)) as LE.
 assert (Res:(38*p4 (S E2)<=Z.of_nat f)%Z) by (apply (credit_reserve res e (S E2) f);[lia|lia|exact Cr]).
 rewrite fourS in Res.
 assert (Room:roomAtO true n 11) by (apply link_wide;lia).
 destruct (scheduleY n FbN tail 1 11 false E g11 (elevenZone ka tok0) true E2 g12 (twelveZone ka tok) mid
   ltac:(pose proof I;lia) ltac:(intros _;exact Room)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ (tests_snoc (upperP ka) (fun J=>lineT ka J) 0 11 _ _ _ _ _ _ _ _ _ _ _ _
      (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) Te))
   ltac:(clear - PE PE2 LE Res Lo;lia) Far) as (dst & Run2 & Far2 & Inv & Le2).
 assert (Pr:strongPrice (S (E-1+PEof C)) tok).
 { refine (frozen_priced n FbN g11 tail 11 [dd] _ C x v mid (E-1)
     ltac:(pose proof I;lia) Room Sc _ De _).
   - clear - PE PE2 LE Res Lo. lia.
   - replace (S (E-1)) with E by lia. cbn [zoneT]. rewrite Hd0. exact Far. }
 exists g12,tok,dst.
 split;[exact Run2|].
 split;[exact Pr|]. split;[exact Far2|].
 split;[clear - PE PE2 LE Inv Lo;lia|clear - Le2 Hi;lia].
Qed.
Theorem link_three FbN tail (g12 tok:nat) (mid:Q*tape) (z1 z2 z3:list lev) :
 irrFar n FbN true E2 g12 tail 12 (twelveZone ka tok) mid ->
 (38*p4 E2<=Z.of_nat g12)%Z ->
 Rise C (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise C (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise C (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN true E2 g12 tail 27 (rowAt ka 12 z3) dst.
Proof.
 intros Far Res R1 R2 R3.
 pose proof (lin3ex6u_c_x06_w_h20_cycle.twentyseven_tests ka tok z1 z2 z3 true E2 g12 K R1 R2 R3) as U3.
 destruct (scheduleY n FbN tail 15 12 true E2 g12 _ true E2 g12 _ mid
   ltac:(pose proof I;lia) ltac:(intros _;apply link_wide;lia)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ U3) Res Far) as (dst & Run & Far2 & _).
 exists dst. split;[exact Run|exact Far2].
Qed.
Variables kc jc kk:nat.
Local Notation carryLaw := (lin3i28_link.carryLaw n kc jc kk).
Local Notation rectLaw := (lin3ex6u_c_i28_link.rectLaw n kc jc kk).
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation E3 := (3+lin3e233_train.z3 (S (Pnx (Pnx (upperP (level n)))))
  (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)-2)).
Local Notation rowAt := lin3h20_cycle.rowAt.
Local Notation carriesR := lin3h24_row.carries.
Local Notation rootD h := (lin3e255_tick.root (level n) h h 3).
Local Notation frame27 := (@frame true (level n) 27 (@lin3h16_e512_turn.lastRow true (level n) 12 (@lin3h17_e512_turn.refund true (level n) 10))).
Local Notation due27 := (@lin3h15_e504_hist.due true (level n) 27).
Lemma link_zone h tok :
 rowAt ka 12 [lin3e34_tr.lvOf C (rowTwoState ka tok)]=zoneT [rootD h; d2] [frame27; rowTwoState ka tok] [].
Proof. reflexivity. Qed.
Lemma link_child h : child_size [rootD h; d2]=S (Pnx C).
Proof. reflexivity. Qed.
Lemma link_exit Fb tail h tok p b c :
 let s1:=3+lin3e233_train.z3 (S (Pnx C)) p in
 let ds:=[rootD h; d2] in let rows:=[frame27; rowTwoState ka tok] in
 carriesR (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
 lin3e233_mark.scales3 (S (Pnx C)) p -> (32*p4 s1<=Z.of_nat b)%Z ->
 irrFar n Fb true (S (S p)) b tail 27 (rowAt ka 12 [lin3e34_tr.lvOf C (rowTwoState ka tok)]) c ->
 exists dst, c -[tm]->* dst /\
  irrFar n Fb false s1 (gapT ds rows due27 p b) tail 28
    (zoneT ds (cleared ds rows due27 (Z.to_N (tokT ds rows due27 p))) []) dst /\
  gapT ds rows due27 p b<=b /\ (Z.of_nat b-16*p4 s1<=Z.of_nat (gapT ds rows due27 p b))%Z /\
  strongPrice (S (lin3e233_train.z3 (S (Pnx C)) p)) (Z.to_nat (tokT ds rows due27 p)).
Proof.
 intros s1 ds rows Ca Sc Pay Far.
 rewrite (link_zone h tok) in Far.
 unfold ds,rows in *. rewrite (lin3h30_exit.due_form ka 27) in *.
 pose proof (exit_far n Fb tail 27 (rootD h) [d2] frame27 [rowTwoState ka tok] p b c) as X.
 cbv zeta in X. rewrite (link_child h) in X.
 exact (X ltac:(lia) (link_wide 27 ltac:(lia)) eq_refl Ca Sc Pay Far).
Qed.
Lemma link_shape h tok t :
 let ds:=[rootD h; d2] in let rows:=[frame27; rowTwoState ka tok] in
 carriesR (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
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
Lemma link_exit_line Fb tail h tok p b c :
 let s1:=3+lin3e233_train.z3 (S (Pnx C)) p in
 carriesR (rootD h) [d2] frame27 [rowTwoState ka tok] due27 ->
 lin3e233_mark.scales3 (S (Pnx C)) p -> (32*p4 s1<=Z.of_nat b)%Z ->
 irrFar n Fb true (S (S p)) b tail 27 (rowAt ka 12 [lin3e34_tr.lvOf C (rowTwoState ka tok)]) c ->
 exists dst (g' tk:nat), c -[tm]->* dst /\
  irrFar n Fb false s1 g' tail 28
    (@lin3h15_e505_step.line true ka 28 (startRow 14 (@lin3h17_e512_turn.refund true ka 12)) [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tk))]) dst /\
  g'<=b /\ (Z.of_nat b-16*p4 s1<=Z.of_nat g')%Z /\
  strongPrice (S (lin3e233_train.z3 (S (Pnx C)) p)) tk.
Proof.
 intros s1 Ca Sc Pay Far.
 destruct (link_exit Fb tail h tok p b c Ca Sc Pay Far) as (dst & Run & Far2 & G1 & G2 & Pr2).
 rewrite (link_shape h tok _ Ca) in Far2.
 rewrite <-(Z_nat_N (tokT _ _ _ _)) in Far2.
 eexists dst,_,_. split;[exact Run|]. split;[exact Far2|]. split;[exact G1|]. split;[exact G2|exact Pr2].
Qed.
Theorem link_restart FbN tail (a:bool) (s g D Qd D0 v:nat) (mid:Q*tape) (z:list lev) :
 Qd=2*D -> D0=D-2 -> D=2*v -> 3<=D -> 2*D+3<=48 ->
 (38*p4 s<=Z.of_nat g)%Z ->
 irrFar n FbN a s g tail Qd (@lin3h15_e505_step.line true ka Qd (startRow D (@lin3h17_e512_turn.refund true ka D0)) z) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN a s g tail (2*D+3) (rowAt ka D z) dst /\
  @lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2)).
Proof.
 intros -> -> Ev D3 Room Res Far.
 pose proof (lin3h17_limit.origin_small ka (2*D+3) ltac:(lia) ltac:(lia)) as L.
 assert (M4:(2*D) mod 4=0) by (subst D;replace (2*(2*v)) with (v*4) by lia;apply Nat.Div0.mod_mul).
 assert (M2:(2*D+1)/2=D) by (replace (2*D+1) with (1+D*2) by lia;rewrite Nat.div_add by lia;reflexivity).
 pose proof (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia)) as ML.
 assert (L0:@lin3h17_e546_gate.rootLimit true ka (2*(D-2)+3))
   by exact (@lin3h17_e546_cut.prior_limit true ka (2*(D-2)+3) (2*D+3) ltac:(lia) ltac:(lia) L).
 pose proof (@lin3ex6u_c_h18_call.refund_rich true ka (D-2) ltac:(lia) (lin3ex6u_c_x06_w_h22_cycle.origin_span ka (D-2) ltac:(lia) ltac:(lia)) L0) as Ri.
 destruct (@lin3x03_u_h20_cycle.start_three true ka D _ z ltac:(lia) ML L ltac:(split;[change (0=(2*D) mod 4);lia|change (D=2-2+(2*D+1)/2);lia]) Ri) as (B & Y).
 pose proof (bills_testsF ka 3 (2*D) _ _ a s g B) as T.
 destruct (scheduleY n FbN tail 3 (2*D) a s g _ a s g _ mid
   ltac:(pose proof I;lia) ltac:(intros _;apply link_wide;lia)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ T) Res Far) as (dst & Run & Far2 & _).
 exists dst. split;[exact Run|]. split;[|exact Y].
 unfold lin3h20_cycle.rowAt. exact Far2.
Qed.
Local Notation readyK D := (@lin3h18_cycle.rowReady true (level n) D (@lin3h17_e512_turn.refund true (level n) (D-2))).
Local Notation amt u := (@lin3h22_values.amountAt true (level n) u).
Local Notation up := (lin3e514_deficit.upstairs (level n)).
Local Notation d9 := (lin3e41_fin.d3K (level n) 0 0 0).
Theorem link_cycle FbN tail (a:bool) (s g D:nat) (mid:Q*tape) (z z':list lev) :
 2<=D -> 2*D+7<=48 ->
 readyK D -> (38*p4 s<=Z.of_nat g)%Z ->
 irrFar n FbN a s g tail (2*D+3) (rowAt ka D z) mid ->
 Rise C (callAmount ka D (@lin3h17_e512_turn.refund true ka (D-2))) z z' ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN a s g tail (2*(D+2)+3) (rowAt ka (D+2) z') dst /\
  readyK (D+2).
Proof.
 intros D2 Room Y Res Far R.
 pose proof (lin3h17_limit.origin_small ka (2*D+7) ltac:(lia) ltac:(lia)) as L.
 pose proof (lin3ex6u_c_x06_base.mature_origin ka ltac:(lia)) as ML.
 rewrite call_amount in R.
 destruct (@lin3ex6u_c_x03_u_h18_cycle.cycle_rise true ka D _ _ z' ltac:(lia) ML (lin3ex6u_c_x06_w_h22_cycle.origin_span ka D ltac:(lia) ltac:(lia)) L Y R) as (B & Y').
 pose proof (bills_testsF ka 4 (2*D+3) _ _ a s g B) as T.
 destruct (scheduleY n FbN tail 4 (2*D+3) a s g _ a s g _ mid
   ltac:(pose proof I;lia) ltac:(intros _;apply link_wide;lia)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ T) Res Far) as (dst & Run & Far2 & _).
 exists dst. split;[exact Run|].
 replace (D+2-2) with D by lia. split;[|exact Y'].
 unfold lin3h20_cycle.rowAt. replace (D+2-2) with D by lia.
 replace (2*(D+2)+3) with (2*D+7) by lia. replace (2*D+3+4) with (2*D+7) in Far2 by lia. exact Far2.
Qed.
Theorem link_cycles FbN tail (a:bool) (s g:nat) (q:nat) : forall (zs:nat->list lev) (D:nat) (mid:Q*tape),
 2<=D -> 2*(D+2*q)+3<=48 ->
 readyK D -> (38*p4 s<=Z.of_nat g)%Z ->
 irrFar n FbN a s g tail (2*D+3) (rowAt ka D (zs 0)) mid ->
 (forall i, i<q -> Rise C
    (callAmount ka (D+2*i) (@lin3h17_e512_turn.refund true ka (D+2*i-2))) (zs i) (zs (S i))) ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN a s g tail (2*(D+2*q)+3) (rowAt ka (D+2*q) (zs q)) dst /\
  readyK (D+2*q).
Proof.
 induction q as [|q IH];intros zs D mid D2 Room Y Res Far Rs.
 - exists mid. replace (D+2*0) with D by lia. split;[constructor|]. exact (conj Far Y).
 - pose proof (Rs 0 ltac:(lia)) as R0. replace (D+2*0) with D in R0 by lia.
   destruct (link_cycle FbN tail a s g D mid (zs 0) (zs 1) D2 ltac:(lia) Y Res Far R0)
     as (c1 & Run1 & Far1 & Y1).
   destruct (IH (fun i=>zs (S i)) (D+2) c1 ltac:(lia) ltac:(lia) Y1 Res Far1) as (dst & Run2 & Far2 & Y2).
   { intros i Hi. pose proof (Rs (S i) ltac:(lia)) as R. replace (D+2*S i) with (D+2+2*i) in R by lia. exact R. }
   exists dst. replace (D+2*S q) with (D+2+2*q) by lia.
   split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. exact (conj Far2 Y2).
Qed.
Theorem link_quarter FbN tail (a:bool) (s g u:nat) rs G t (mid:Q*tape) :
 let x1:=amt (S u) in let x2:=amt (S (S u)) in let x3:=amt (S (S (S u))) in
 let rs1:=newL up x1 rs in let pa:=lastPaid up x1 rs in
 let rs2:=removelast (newL up x2 rs1) in let pb:=lastPaid up x2 rs1 in
 let rs3:=newL up x3 rs2 in let pc:=lastPaid up x3 rs2 in
 let row3:=(rs3,lin3e525_tick.sixGap up,Some (lin3e271_full.train_cost up pb pc),Some (save up G pa pb)) in
 @ladder true ka u 0 rs -> 3*length rs<=2*u+3 -> 2*(2*u+6+2*3)+3<=48 -> 4*(u+length rs+4)+24<=811 ->
 lin3e525_tick.readyGap d9 (rs,G,None,None) ->
 readyK (2*u+6) -> (38*p4 s<=Z.of_nat g)%Z ->
 irrFar n FbN a s g tail (2*(2*u+6)+3) (rowAt ka (2*u+6) (lin3e34_tr.lvOf up (rs,G,None,None)::t)) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN a s g tail (2*(2*u+6+2*3)+3) (rowAt ka (2*u+6+2*3) (lin3e34_tr.lvOf up row3::t)) dst /\
  readyK (2*u+6+2*3) /\
  lin3e525_tick.readyGap d9 row3 /\ @ladder true ka (S (S (S u))) 0 rs3 /\ length rs3=S (S (length rs)).
Proof.
 intros x1 x2 x3 rs1 pa rs2 pb rs3 pc row3 L Hn Room HU G0 Y Res Far.
 assert (S2:lin3x15_pay.anyDate ka 2) by (exact I).
 pose proof (lin3h17_limit.origin_small ka (4*(u+length rs+4)+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 destruct (@lin3ex6u_c_h30_ladder.quarter_states true ka (u+length rs+4) u rs G t ltac:(lia) S2 H Hd L Hn ltac:(lia) G0)
   as (z1 & z2 & R1 & R2 & R3 & G3 & L3 & N3).
 fold x1 x2 x3 in R1,R2,R3,G3,L3,N3. fold rs1 pa in R2,R3,G3,L3,N3. fold rs2 pb in R3,G3,L3,N3. fold rs3 pc in R3,G3,L3,N3.
 fold row3 in R3,G3.
 unfold x1 in R1. unfold x2 in R2. unfold x3 in R3.
 rewrite <-(amount_call_at ka (S u)) in R1. rewrite <-(amount_call_at ka (S (S u))) in R2.
 rewrite <-(amount_call_at ka (S (S (S u)))) in R3.
 set (z0:=lin3e34_tr.lvOf up (rs,G,None,None)::t) in *. set (z3':=lin3e34_tr.lvOf up row3::t) in *.
 destruct (link_cycles FbN tail a s g 3 (fun i=>match i with 0=>z0 | 1=>z1 | 2=>z2 | _=>z3' end) (2*u+6) mid
   ltac:(lia) ltac:(lia) Y Res Far) as (dst & Run & Far2 & Y2).
 - intros i Hi. destruct i as [|[|[|i]]];[| | |lia].
   + replace (2*u+6+2*0) with (2*S (S u)+2) by lia. replace (2*S (S u)+2-2) with (2*S u+2) by lia. exact R1.
   + replace (2*u+6+2*1) with (2*S (S (S u))+2) by lia. replace (2*S (S (S u))+2-2) with (2*S (S u)+2) by lia. exact R2.
   + replace (2*u+6+2*2) with (2*S (S (S (S u)))+2) by lia. replace (2*S (S (S (S u)))+2-2) with (2*S (S (S u))+2) by lia. exact R3.
 - exists dst. split;[exact Run|]. split;[exact Far2|]. split;[exact Y2|]. split;[exact G3|]. split;[exact L3|exact N3].
Qed.
Theorem link_thirtyone FbN tail (f g12 tok res:nat) (mid:Q*tape) :
 carryLaw -> creditAt res e f -> E3+3<=res ->
 strongPrice (S (E-1+PEof C)) tok ->
 irrFar n FbN true E2 g12 tail 12 (twelveZone ka tok) mid ->
 (Z.of_nat f-24*p4 E-24*p4 E2<=Z.of_nat g12)%Z -> g12<=f ->
 exists (g28 tok2:nat) (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN false E3 g28 tail 31 (rowAt ka 14 [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tok2))]) dst /\
  readyK 14 /\
  strongPrice (S (lin3e233_train.z3 (S (Pnx C)) (E2-2))) tok2 /\
  (38*p4 E3<=Z.of_nat g28)%Z /\ (Z.of_nat f-24*p4 E-24*p4 E2-16*p4 E3<=Z.of_nat g28)%Z /\ g28<=f.
Proof.
 intros Ca2 Cr Fit Pr Far Lo Hi.
 pose proof (sizes_gap n) as SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (HP & HQ & Sc & EE & E3e & LE & LE3).
 change (e+S C+3) with E in HP,HQ,Sc,EE,E3e,LE,LE3.
 change (S (4*C+8)) with (S (Pnx C)) in Sc,E3e.
 assert (S2:lin3x15_pay.anyDate ka 2) by (exact I).
 pose proof (lin3h17_limit.origin_small ka 40 ltac:(lia) ltac:(lia)) as H40.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as D.
 destruct (@lin3ex6u_c_h24_two.three_states true ka _ ltac:(lia) S2 H40 D (fresh_ready ka (S (E-1+PEof C)) tok ltac:(lia) ltac:(clear - HP;lia) Pr))
   as (z1 & z2 & R1 & R2 & R3 & _).
 cbv zeta in R3. rewrite (lin3h24_blank.two_state ka tok) in R3.
 destruct (amount_calls ka) as (A1 & A2 & A3). rewrite <-A1 in R1. rewrite <-A2 in R2. rewrite <-A3 in R3.
 change (lin3e514_deficit.upstairs ka) with C in R1,R2,R3.
 assert (Res:(38*p4 (S E3)<=Z.of_nat f)%Z) by (apply (lin3h12_join.credit_reserve res e (S E3) f);[lia|lia|exact Cr]).
 rewrite fourS in Res.
 pose proof (lin3e508_dist.quad_pos E) as PE. pose proof (lin3e508_dist.quad_le E E2 LE) as L1.
 pose proof (lin3e508_dist.quad_le E2 E3 ltac:(lia)) as L2.
 assert (G38:(38*p4 E2<=Z.of_nat g12)%Z) by (clear - PE L1 L2 Res Lo;lia).
 assert (Pay:(32*p4 E3<=Z.of_nat g12)%Z) by (clear - PE L1 L2 Res Lo;lia).
 destruct (link_three FbN tail g12 tok mid z1 z2 _ Far G38 R1 R2 R3) as (c27 & Run2 & Far2).
 pose proof (lin3ex6u_c_x06_w_h24_blank.ready_twelve ka tok z1 z2 _ K R1 R2 R3) as RR.
 destruct (lin3ex6u_c_x06_w_h24_blank.first_full ka K RR) as [h Fu].
 pose proof (Ca2 tok _ HP HQ Pr) as C2.
 pose proof (both_carry ka tok d2 h _ ltac:(lia) eq_refl Fu eq_refl C2) as Ca.
 revert Far2. rewrite EE at 1. intro Far2.
 destruct (link_exit_line FbN tail h tok (E2-2) g12 c27 Ca Sc Pay Far2) as (c28 & g28 & tok2 & Run3 & Far3 & G1 & G2 & Pr2).
 assert (G38':(38*p4 E3<=Z.of_nat g28)%Z) by (clear - PE L1 L2 Res Lo G2;lia).
 destruct (link_restart FbN tail false E3 g28 14 28 12 7 c28 _ eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) G38' Far3)
   as (c31 & Run4 & Far4 & Rd).
 exists g28,tok2,c31.
 split;[exact (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ Run2 Run3) Run4)|].
 split;[exact Far4|]. split;[exact Rd|].
 split;[exact Pr2|]. split;[exact G38'|]. split;[clear - Lo G2;lia|clear - G1 Hi;lia].
Qed.
Local Notation xf := (fun u:nat=>@lin3h22_values.amountAt true (level n) u).
Local Notation rs4 := [amt 4;(4*amt 4-3*amt 3)%Z].
Local Notation zE := (S (lin3e233_train.z3 (S (Pnx (Pnx (upperP (level n)))))
  (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)-2))).
Theorem link_birth FbN tail (g28 tok2:nat) (mid:Q*tape) :
 let G:=(N.of_nat tok2-2)%N in
 birthLaw -> readyK 14 -> strongPrice zE tok2 -> (38*p4 E3<=Z.of_nat g28)%Z ->
 irrFar n FbN false E3 g28 tail 31 (rowAt ka 14 [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tok2))]) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN false E3 g28 tail 47
   (rowAt ka 22 [lin3e34_tr.lvOf up (crsR d2 xf 4 rs4 G,cGR d2 xf 4 rs4 G,None,None);
                 lin3e299_loose.loose (Pnx up) (cvR d2 xf 4 rs4 G)]) dst /\
  readyK 22 /\ lin3e525_tick.readyGap d9 (crsR d2 xf 4 rs4 G,cGR d2 xf 4 rs4 G,None,None) /\
  @ladder true ka 8 0 (crsR d2 xf 4 rs4 G) /\ length (crsR d2 xf 4 rs4 G)=4.
Proof.
 intros G Bl Rd Pr G38 Far.
 pose proof (sizes_gap n) as SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (_ & _ & _ & _ & E3e & _ & _).
 change (e+S C+3) with E in E3e. change (S (4*C+8)) with (S (Pnx C)) in E3e.
 pose proof (after_ready ka zE tok2 ltac:(lia) ltac:(clear - E3e;lia) Pr) as G0.
 unfold rowTwoAfter in G0.
 change [lin3e34_tr.lvOf C (rowTwoAfter ka (N.of_nat tok2))] with [lin3e34_tr.lvOf up (rs4,G,None,None)] in Far.
 destruct (link_quarter FbN tail false E3 g28 4 rs4 G [] mid (lin3ex6u_c_x06_w_h30_seg.after_ladder ka ltac:(lia)) ltac:(cbn [length];lia)
   ltac:(lia) ltac:(cbn [length];lia) G0 Rd G38 Far) as (c43 & Run1 & Far1 & Rd1 & G3 & L3 & N3).
 destruct (lin3ex6u_c_x06_w_h31_seg.price_room ka zE tok2 K ltac:(change up with C;unfold Pnx in *;clear - E3e;lia) Pr) as (Ri & HG).
 destruct (Bl G Ri G3 HG) as (R & G4r & Ri4 & L4 & N4 & Bv).
 match type of R with Rise _ _ ?z0 ?z1 => destruct (link_cycle FbN tail false E3 g28 20 c43 z0 z1 ltac:(lia) ltac:(lia) Rd1 G38 Far1) as (dst & Run2 & Far2 & Rd2) end.
 - change (callAmount ka 20 (@lin3h17_e512_turn.refund true ka (20-2))) with (callAmount ka (2*S 8+2) (@lin3h17_e512_turn.refund true ka (2*8+2))).
   rewrite (amount_call_at ka 8). exact R.
 - exists dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|].
   split;[exact Far2|]. split;[exact Rd2|]. split;[exact G4r|]. split;[exact L4|exact N4].
Qed.
Lemma link_sizes : farX e C 1=E3 /\ rowP C 1=Pnx C.
Proof.
 split;[|reflexivity].
 pose proof (open_scales n) as Sc. assert (E2':12<=e) by (unfold scales3 in Sc;lia). clear Sc. revert E2'.
 unfold farX,farE,exitOf,touchOf,rowP,lin3e242_limit.finalSize,lin3e233_train.z3,PEof,Pnx. change (third ka) with (S C). unfold Pnx. generalize e. intros e0 H. lia.
Qed.
Theorem link_grown (dsc:nat->ldat) FbN tail (g28 tok2 U Kk:nat) (dst:Q*tape) :
 let G:=(N.of_nat tok2-2)%N in
 rectLaw U Kk -> 9<=U -> 4<=Kk -> strongPrice zE tok2 ->
 irrFar n FbN false E3 g28 tail 47
   (rowAt ka 22 [lin3e34_tr.lvOf up (crsR d2 xf 4 rs4 G,cGR d2 xf 4 rs4 G,None,None);
                 lin3e299_loose.loose (Pnx up) (cvR d2 xf 4 rs4 G)]) dst ->
 readyK 22 -> lin3e525_tick.readyGap d9 (crsR d2 xf 4 rs4 G,cGR d2 xf 4 rs4 G,None,None) ->
 irrGrown n d2 dsc FbN tail 0 g28 dst.
Proof.
 intros G R HU HK Pr Far Rd G4r.
 pose proof (lin3h56_blank.sizes_gap20 n) as SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (_ & _ & _ & _ & E3e & _ & _).
 change (e+S C+3) with E in E3e. change (S (4*C+8)) with (S (Pnx C)) in E3e.
 destruct link_sizes as (EX & EP).
 assert (L5:rs4=rowList d2 (amt 0) 5).
 { apply (lin3ex6u_c_h50_bridge.ladder_ledger d2 _ xf U Kk R 4 rs4);[|reflexivity].
   exact (lin3h46_bridge.ladder_bridge ka 4 rs4 0 ltac:(cbn [length];lia) (lin3ex6u_c_x06_w_h30_seg.after_ladder ka ltac:(lia))). }
 destruct (lin3ex6u_c_h52_entry.rect_closed d2 _ xf U Kk R 4 2 G eq_refl ltac:(lia)) as (_ & C1 & C2 & C4).
 rewrite <-L5 in C1,C2,C4.
 rewrite C1,C2,C4 in Far. rewrite C1,C2 in G4r.
 assert (RA:RegA (dP d2)) by exact (regA_PL ka 2 ltac:(lia)).
 pose proof (lin3ex6u_c_h50_bridge.rect_paid d2 _ xf U Kk R 0 ltac:(lia) ltac:(lia)) as P0.
 destruct (lin3h56_five.route_narrowD d2 (amt 0) zE tok2 RA
   ltac:(change (dP d2) with C;unfold lin3e521_scale.spacing,PEof,Pnx in *;unfold lin3e233_train.z3 in *;clear - E3e SG;lia)
   ltac:(change (dP d2) with C;unfold Pnx in *;unfold lin3e233_train.z3 in *;clear - E3e SG;lia) Pr P0) as (_ & NS).
 change (N.of_nat (tok2-2)) with (N.of_nat (tok2-2)) in NS.
 replace (N.of_nat (tok2-2)) with G in NS by (unfold G;lia).
 unfold lin3e525_tick.readyGap,lin3e34_tr.GI in G4r.
 assert (O:overRow d2 (amt 0) 0
   (lin3e34_tr.lvOf up (rowList d2 (amt 0) 9,lin3e570_slots.keptAt d2 (amt 0) 5,None,None)::
      [lin3e299_loose.loose (Pnx up) (lin3e570_slots.sentAt d2 (amt 0) 5 G)])
   [lin3e299_loose.loose (Pnx up) (lin3e570_slots.sentAt d2 (amt 0) 5 G)]).
 { unfold lin3e570_chain.overRow.
   rewrite <-(lin3e570_block.kept_gap d2 (amt 0) 0 (lin3ex6u_c_h52_entry.rect_lam d2 _ xf U Kk R)).
   exact (lin3ex6u_c_h52_entry.rect_slots d2 _ xf U Kk R 9 4 _ _ eq_refl ltac:(lia) ltac:(lia) G4r). }
 unfold irrGrown. cbv zeta.
 eexists _,_,_. split;[|split;[exact O|split;[|split;[|exact Rd]]]].
 - rewrite EX. exact Far.
 - rewrite EP. reflexivity.
 - rewrite EP. exact NS.
Qed.
End Link.
Theorem open_to_grown n kc jc kk k2 j2 q2 (dsc:nat->ldat) FbN tail (y f res U Kk:nat) (mid:Q*tape) :
 let ka:=level n in let e:=lin3e226_space.exitSize n in let C:=Pnx (upperP ka) in
 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka ->
 carryLaw n kc jc kk -> birthLaw n -> lin3ex6u_c_i28_link.rectLaw n k2 j2 q2 U Kk -> 9<=U -> 4<=Kk ->
 (p4 e<=Z.of_nat y<=16*p4 e)%Z -> creditAt res e f -> farX e C 1+3<=res ->
 irrFar n FbN true e f tail 0 (zStart ka y) mid ->
 exists (g:nat) (dst:Q*tape), mid -[tm]->* dst /\
  irrGrown n (lin3e41_fin.d3K ka k2 j2 q2) dsc FbN tail 0 g dst /\ gapOK n f 0 g.
Proof.
 intros ka e C K Op Ca Bi Re HU HK Y Cr Fit Far.
 destruct (link_sizes n K) as (EX & _). fold ka e C in EX.
 pose proof (sizes_gap n) as SG. fold ka e in SG. change (third ka) with (S C) in SG.
 destruct (lin3h24_blank.exit_sizes e C ltac:(lia)) as (_ & _ & _ & EE & E3e & LE & LE3).
 change (S (4*C+8)) with (S (Pnx C)) in E3e.
 change (e+S C+3) with (e+third ka+3) in EE,E3e,LE,LE3.
 rewrite EX in Fit.
 destruct (link_eleven n K FbN tail y f res mid Op Y Cr ltac:(fold ka e C;clear - Fit E3e LE LE3;lia) Far)
   as (c11 & Run1 & SP & Far1 & Lo1 & Hi1).
 destruct (link_twelve n K FbN tail y f res c11 Cr SP Far1 Lo1 Hi1 ltac:(fold ka e C;clear - Fit E3e LE LE3;lia))
   as (g12 & tok & c12 & Run2 & Pr & Far2 & Lo2 & Hi2).
 destruct (link_thirtyone n K kc jc kk FbN tail f g12 tok res c12 Ca Cr Fit Pr Far2 Lo2 Hi2)
   as (g28 & tok2 & c31 & Run3 & Far3 & Rd & Pr2 & G38 & Lo3 & Hi3).
 destruct (link_birth n K k2 j2 q2 FbN tail g28 tok2 c31 Bi Rd Pr2 G38 Far3)
   as (dst & Run4 & Far4 & Rd4 & G4r & _ & _).
 exists g28,dst.
 split;[exact (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ (evstep_trans _ _ _ _ Run1 Run2) Run3) Run4)|].
 split;[exact (link_grown n K k2 j2 q2 dsc FbN tail g28 tok2 U Kk dst Re HU HK Pr2 Far4 Rd4 G4r)|].
 unfold gapOK. fold ka e C. rewrite EX. split;[|exact Hi3].
 pose proof (lin3e508_dist.quad_pos (e+third ka+3)) as PE.
 pose proof (lin3e508_dist.quad_le (S (e+third ka+3)) (finalSize (PEof C) (e+third ka+3-1)) ltac:(unfold finalSize;lia)) as L1.
 pose proof (lin3e508_dist.quad_le (S (finalSize (PEof C) (e+third ka+3-1)))
   (3+lin3e233_train.z3 (S (Pnx C)) (finalSize (PEof C) (e+third ka+3-1)-2)) ltac:(unfold lin3e233_train.z3;clear - EE;lia)) as L2.
 rewrite fourS in L1,L2. fold ka e C in Lo3. clear - PE L1 L2 Lo3. lia.
Qed.
