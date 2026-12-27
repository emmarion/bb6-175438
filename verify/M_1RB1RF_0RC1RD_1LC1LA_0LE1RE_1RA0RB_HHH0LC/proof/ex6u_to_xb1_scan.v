(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_z09_fold c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret e103_to_xv8_ftr
 e105_to_e707_train e106_to_e194_cut e110_to_h08_path e115_to_e362_gate e116_to_e208_marker e131_to_e197_turn e17_to_f74_low e184_to_e227_upper
 e185_to_e650_third e197_to_e213_contact e208_to_e371_end e20_to_ex5_tie e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child
 e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e22_to_e55_even e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start
 e246_to_h10_exit e246_to_h81_walk e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e279_to_h90_tick e27_to_e38_up e27_to_xv8_fall
 e308_factor_to_test e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e33_to_e115_p10 e343_to_e695_law e36_to_e78_old e372_to_e595_return
 e38_to_e579_speed e395_to_e761_measure e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e477_to_f03_head e491_to_e706_join
 e499_to_e512_hit e522_to_e566_weight e52_to_e53_q3 e536_to_e564_small e547_to_h17_limit e557_to_e557_band e558_to_h89_step e565_to_exv_law
 e570_to_e617_path e577_to_h36_gate e586_to_e762_edge e610_to_h07_all e629_to_e636_short e630_to_e674_lift e639_to_h12_origin e645_to_x17_dig
 e648_to_x93_return e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_h22_four e703_balance_to_balance e714_to_x04_gap e725_space_to_space
 e732_to_v12_mid e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e774_to_xf2_cut e82_to_e90_run e83_to_e89_tokj
 e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life ex6_to_h24_blank ex6u_to_i31_tower f17_to_h93_rows
 h09_to_h50_depth h10_to_h24_exit h17_to_h17_e595_range h18_to_h32_touch h20_to_h30_restart h23_to_h61_band h32_to_x21_row h92_to_x75_band
 h94_to_x28_fser i24_to_x05_three m1_to_m2_reent v04_band_to_bsite.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.

Module lin3h67_far.
Import Znumtheory Zpow_facts lin3h12_route lin3e233_train lin3e20_zone lin3e242_limit.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Opaque lin3e227_relay.balanceAt.
Lemma route_stillD P r a s g z b e h w : routeAtD P r a s g z b e h w -> s=e ->
 lin3e577_tick.goesUp P r z w /\ a=b /\ g=h.
Proof.
 intros H E. pose proof (lin3h12_route.route_orderD _ _ _ _ _ _ _ _ _ _ H) as [(_ & Eg & Ea)|(L & _)];[|exfalso;lia].
 split;[|exact (conj Ea Eg)].
 destruct H as [death s0 g0 z0 w0 U|d ds row ss p b0 j E0 H0 S0a|ds ss C x v p g0 q D B Dr Sc].
 - exact U.
 - exfalso. unfold lin3e233_train.z3 in E. lia.
 - exfalso. unfold finalSize in E. lia.
Qed.
Lemma still_actions P f k : forall u a s g z w (b:bool) (p:nat),
 routeActionsD P f u k a s g z a s g w -> lin3e583_pass.routeActions P f u k b p z b p w.
Proof.
 induction k as [|k IH];intros u a s g z w b p T.
 - destruct T as (_ & _ & _ & ->). repeat split.
 - destruct T as (a1 & s1 & g1 & z1 & St & T).
   pose proof (lin3h12_route.actions_orderD _ _ _ _ _ _ _ _ _ _ _ _ T) as O1.
   pose proof (lin3h12_route.route_orderD _ _ _ _ _ _ _ _ _ _ St) as [(E & _)|(L & _)];[|exfalso;lia].
   destruct (route_stillD _ _ _ _ _ _ _ _ _ _ St E) as (U & Ea & Eg). subst a1 s1 g1.
   exists b,p,z1. split;[exact (lin3e582_flow.ascendAt _ _ b p z z1 U)|exact (IH _ _ _ _ _ _ b p T)].
Qed.
End lin3h67_far.

Module lin3ex6u_c_x06_w_i27_grow.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3e221_loop lin3e532_budget lin3e93_sweep lin3h12_route lin3e560_gap lin3e233_train lin3e41_tow
 lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3h30_ladder lin3e537_cross
 lin3e508_dist lin3e20_zone lin3e223_place lin3h17_e512_turn lin3h22_values lin3e583_four lin3e570_row lin3e565_seed lin3h53_stack lin3i25_sizes
 lin3i25_band lin3i27_grow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT lin3h22_values.amountAt.
Section Tower.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation baseT := (lin3i27_grow.baseT n d2 dsc).
Local Notation rowsUp := (lin3i27_grow.rowsUp n d2 dsc).
Local Notation rows_cnt := (lin3i27_grow.rows_cnt n d2 dsc).
Local Notation rows_moved := (lin3i27_grow.rows_moved n d2 dsc).
Local Notation irrGrown := (lin3i27_grow.irrGrown n d2 dsc).
Local Notation irrTouched := (lin3i27_grow.irrTouched n d2 dsc).
Local Notation towerOK := (lin3ex6u_c_i27_grow.towerOK n d2 dsc).
Local Notation tower_linked := (lin3i27_grow.tower_linked n d2 dsc).
Local Notation linkedC_less := (lin3i27_grow.linkedC_less dsc).
Local Notation tower_bottom := (lin3i27_grow.tower_bottom n d2 dsc).
Local Notation tower_clock := (lin3i27_grow.tower_clock n d2 dsc).
Local Notation gapOK := (lin3i27_grow.gapOK n).
Local Notation pay_step := (lin3i27_grow.pay_step n dsc).
Theorem irr_grow FbN tail m y (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (3*4^m-3) (9*4^m) -> towerOK m -> S m+5<=5*P0K ka ->
 (38*p4 (farX e C (S (S m)))<=Z.of_nat y)%Z ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrGrown FbN tail (S m) g dst /\
  (Z.of_nat y-24*p4 (farX e C (S (S m)))<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros L T HJ Pay (z & y0 & v & Far & O & St & NS & Rd).
 pose proof (proj1 (level_rows n (S m) HJ)) as Sp.
 destruct T as (T & LA & IB). pose proof (conj T (conj LA IB)) as T'.
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 rewrite <-Ep in Far. rewrite <-EP in St,NS,Sp.
 assert (EN:cnt (rowsUp 0 m) 9=9*4^m) by (rewrite rows_cnt;lia).
 pose proof (far_life e C (S m) p Ep) as EF. rewrite <-EP in EF.
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (lin3i27_life.irr_life n d2 W U K FbN tail (rowsUp 0 m) (dsc m) (baseT m) (3*4^m-3) z y0 p y v mid
   ltac:(rewrite EN;exact (conj K7 (conj Room (conj Lim (conj EP2 (conj R (conj HU HK)))))))
   Rd O St (tower_linked m T' m 0 ltac:(lia)) (tower_bottom m T' EP2)
   ltac:(rewrite EN;exact (tower_clock m T')) RA Sp LA IB (Pay0 0 ltac:(lia)) NS
   ltac:(rewrite EF;exact Pay) Far) as (w & y1 & u & g & dst & Run & Far2 & O2 & St2 & NS2 & Rd2 & Lo & Hi).
 rewrite EF in Far2,Lo. rewrite EN in Far2,O2,Rd2.
 pose proof (rows_moved m 0) as RM. change (0+m) with m in RM. rewrite RM in St2.
 rewrite EP in St2,NS2. change (Pnx (rowP C (S m))) with (rowP C (S (S m))) in St2,NS2.
 pose proof (pow4_pos m) as Pm.
 assert (Eh:3*4^m-3+9*4^m=3*4^S m-3) by (rewrite (Nat.pow_succ_r' 4 m);lia).
 assert (ED:2*S (thirdDate (3*4^m-3))+2+8*(9*4^m)=2*S (thirdDate (3*4^S m-3))+2)
   by (rewrite <-Eh;unfold thirdDate;(clear;lia)).
 rewrite Eh in O2. rewrite ED in Far2,Rd2.
 exists g,dst. split;[exact Run|]. split;[|exact (conj Lo Hi)].
 exists w,y1,u. exact (conj Far2 (conj O2 (conj St2 (conj NS2 Rd2)))).
Qed.
Theorem irr_grow_run FbN tail res f k : forall m y (mid:Q*tape),
 (forall j, m<=j<m+k -> lin3i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ towerOK j) -> m+k+5<=5*P0K ka ->
 creditAt res e f -> farX e C (S (m+k))+3<=res -> gapOK f m y ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrGrown FbN tail (m+k) g dst /\ gapOK f (m+k) g.
Proof.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 induction k as [|k IH];intros m y mid H HJ Cr Rs (Lo & Hi) G.
 - rewrite Nat.add_0_r. exists y,mid. split;[apply evstep_refl|]. exact (conj G (conj Lo Hi)).
 - destruct (H m ltac:(lia)) as (L & T).
   pose proof (farX_up e C (S m) ltac:(clear - E10;lia)) as Up.
   pose proof (farX_le e C (S (S m)) k ltac:(lia)) as Le.
   replace (S (S m)+k) with (S (m+S k)) in Le by lia.
   assert (X0:exitSize n<=farX e C (S m)).
   { rewrite (farX_step e C (S m) ltac:(lia)). pose proof (farE_low e C (S m)). lia. }
   destruct (pay_step res f _ _ y X0 Up ltac:(lia) Cr Lo) as (PS & PS2).
   pose proof (lin3e508_dist.quad_pos (farX e C (S (S m)))) as PP.
   destruct (irr_grow FbN tail m y mid L T ltac:(lia) ltac:(lia) G) as (g & c1 & Run1 & G1 & Lo1 & Hi1).
   destruct (IH (S m) g c1 ltac:(intros j Hj;apply H;(clear - Hj;lia)) ltac:(clear - HJ;lia) Cr
     ltac:(replace (S m+k) with (m+S k) by (clear;lia);exact Rs) ltac:(split;(clear - Hi Hi1 Lo1 PS2;lia)) G1) as (g2 & dst & Run2 & G2 & GO).
   replace (S m+k) with (m+S k) in G2,GO by lia.
   exists g2,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact (conj G2 GO)].
Qed.
Theorem irr_touch_top FbN tail m y (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (3*4^m-3) (4^m) -> towerOK m -> S m+5<=5*P0K ka ->
 (38*p4 (farE e C (S (S m)))<=Z.of_nat y)%Z ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrTouched FbN tail m g dst /\
  (Z.of_nat y-24*p4 (farE e C (S (S m)))<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros L T HJ Pay (z & y0 & v & Far & O & St & NS & Rd).
 pose proof (proj1 (level_rows n (S m) HJ)) as Sp.
 destruct T as (T & LA & IB). pose proof (conj T (conj LA IB)) as T'.
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 rewrite <-Ep in Far. rewrite <-EP in St,NS,Sp.
 assert (EN:cnt (rowsUp 0 m) 1=4^m) by (rewrite rows_cnt;lia).
 pose proof (far_touch e C (S m) p Ep) as EF. rewrite <-EP in EF.
 pose proof (pow4_pos m) as Pm.
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (lin3i27_life.irr_touch n d2 W U K FbN tail (rowsUp 0 m) (dsc m) (baseT m) (3*4^m-3) z y0 p y v mid
   ltac:(rewrite EN;exact (conj K7 (conj Room (conj Lim (conj EP2 (conj R (conj HU HK)))))))
   Rd O St (linkedC_less _ _ _ _ 9 1 ltac:(clear;lia) (tower_linked m T' m 0 ltac:(clear;lia))) (tower_bottom m T' EP2)
   ltac:(rewrite EN;intros i Hi;apply (tower_clock m T');(clear - Hi Pm;lia)) RA Sp LA NS
   ltac:(rewrite EF;exact Pay) Far) as (w & y1 & g & dst & Run & Far2 & O2 & St2 & Pr & Pres & Rd2 & Lo & Hi).
 rewrite EF in Far2,Lo. rewrite EN in Far2,O2,Rd2.
 assert (EH:dbHeight (dP (dsc m)) p=farE e C (S (S m))-1).
 { rewrite <-EF. unfold dbHeight,lin3e371_end.endHeight,lin3e242_limit.finalSize. lia. }
 rewrite EH in Pr.
 assert (ED:2*S (thirdDate (3*4^m-3))+2+8*4^m=2*S (thirdDate (3*4^m-3+4^m))+2) by (unfold thirdDate;lia).
 rewrite ED in Far2,Rd2.
 exists g,dst. split;[exact Run|]. split;[|exact (conj Lo Hi)].
 exists w,y1. eexists. exact (conj Far2 (conj O2 (conj St2 (conj Pr (conj Pres Rd2))))).
Qed.
Theorem irr_growth FbN tail res f m0 y (mid:Q*tape) :
 let M:=ka-6 in
 m0<=M -> (forall j, m0<=j<M -> lin3i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ towerOK j) ->
 lin3i27_life.lineOK n d2 W U K (3*4^M-3) (4^M) -> towerOK M -> ka<=5*P0K ka ->
 creditAt res e f -> irrBand n res -> gapOK f m0 y ->
 irrGrown FbN tail m0 y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrTouched FbN tail M g dst /\
  (Z.of_nat f-32*p4 (farE e C (ka-4))<=Z.of_nat g)%Z /\ g<=f.
Proof.
 intros M HM H LM TM HP Cr Band GO G.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 assert (K7:7<=ka) by exact (proj1 LM).
 assert (EM:ka-4=S (S M)) by (unfold M;lia).
 unfold irrBand in Band. rewrite EM in Band. rewrite EM.
 pose proof (farE_step e C (S M) ltac:(lia)) as FS. pose proof (farX_step e C (S M) ltac:(lia)) as XS.
 destruct (irr_grow_run FbN tail res f (M-m0) m0 y mid
   ltac:(intros j Hj;apply H;(clear - HM Hj K7 M;lia)) ltac:(unfold M;(clear - HM HP K7 M;lia)) Cr
   ltac:(replace (m0+(M-m0)) with M by (clear - HM K7 M;lia);(clear - Band FS K7 M XS;lia)) GO G) as (g1 & c1 & Run1 & G1 & (Lo1 & Hi1)).
 replace (m0+(M-m0)) with M in G1,Lo1 by lia.
 assert (X0:exitSize n<=farX e C (S M)) by (pose proof (farE_low e C (S M));lia).
 destruct (pay_step res f _ (farE e C (S (S M))) g1 X0 ltac:(lia) Band Cr Lo1) as (PS & PS2).
 destruct (irr_touch_top FbN tail M g1 c1 LM TM ltac:(unfold M;(clear - HP K7;lia)) PS G1) as (g & dst & Run2 & G2 & Lo & Hi).
 exists g,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact G2|]. lia.
Qed.
End Tower.
End lin3ex6u_c_x06_w_i27_grow.

Module lin3h29_fail.
Import Individual62 lin3m2_ahalf lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e224_rear lin3e227_relay lin3e281_clear lin3e279_rows
 lin3e197_span lin3b2_rle lin3c3_marker lin3h05_origin lin3h07_young lin3e233_train lin3e233_mark lin3e216_room lin3h09_side lin3e93_sweep
 lin3e249_guard lin3h21_fail lin3h09_frozen lin3e242_limit lin3h25_failb lin3h12_token lin3h29_band lin3h23_blank lin3h25_all lin3e582_path.
Theorem return_hitB2 n Fb Q ds ss rr u x p b v c :
 let ka:=level n in let e:=finalSize (3+z3 (child_size ds) p) v in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss rr ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x ->
 hittenB_any ds ss rr u x (freeLeftT n Fb Q) p b v c ->
 exists y R dst, (p4 e<=Z.of_nat y<=11*p4 e)%Z /\
 mk6 *> lin3e197_span.behind e 0 0inf=den R 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb R (S Q) (zoneT ds (cleared ds ss rr (N.of_nat y)) []) dst.
Proof.
 intros ka e Young Room A K Bd Cap Carry Fall.
 destruct (restore_hitB2 _ _ _ _ _ _ _ _ _ _ A K Bd Cap Fall) as (y & Bs & Band & Ge & -> & Gap).
 fold e in Band |- *. pose proof (proj1 Band) as Low.
 destruct (store_death e 0 0inf fin_blank) as (R & U).
 exists y,R.
 assert (Y:3<=y).
 { assert (E1:1<=e) by (unfold e;unfold finalSize;exact (Nat.le_trans 1 2 _ (le_S _ _ (le_n 1)) (Nat.le_add_r 2 _))).
   pose proof (compare_p4 1 e E1) as U1.
   change (4<=p4 e)%Z in U1. pose proof (Z.le_trans _ _ _ U1 Low) as U2. clear - U2. lia. }
 specialize (Gap (y-2) R (upperP ka)). rewrite <-U in Gap.
 replace (y-2+2) with y in Gap by (clear - Y;lia).
 destruct (shift_tokenT n Fb Q u x Bs y (lin3e197_span.behind e 0 0inf) R _ Young Room Carry Ge Y Gap)
   as (dst & Path & Out).
 exists dst. exact (conj Band (conj U (conj Path Out))).
Qed.
Theorem exit_fail_B2 n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let e:=finalSize f v in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b (lin3m2_ahalf.WOv (S v) *> 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists y dst, (p4 e<=Z.of_nat y<=11*p4 e)%Z /\ c -[tm]->+ dst /\
 farBlank n Fb true e (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat y)) []) dst.
Proof.
 intros ka rr f e E Size K Band Young Room H Cap (F & R & Far & Free).
 destruct (exit_failB_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (return_hitB2 n Fb Q _ _ _ u x p b v mid Young Room Size K Band Cap Carry Fall)
   as (y & R' & dst & Bd & Keep & Move & A).
 exists y,dst.
 refine (conj Bd (conj (progress_trans _ _ _ _ Path Move) _)).
 intro g. apply (irr_blank n Fb true e 0 g). refine (conj fin_blank _).
 exists R'. exact (conj Keep A).
Qed.
End lin3h29_fail.

Module lin3h62_tband.
Import Individual62 lin3e214_end lin3e233_word lin3e107_cfold lin3e194_cut lin3e190_merge lin3e82_tok lin3e82_word lin3d25_train lin3e257_gate
 lin3b1_jump lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3r_rules
 lin3e221_loop lin3e223_place lin3e41_tow lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3e197_span
 lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e233_middle lin3e13_turn lin3e25_body lin3h05_origin lin3h07_all lin3h08_path lin3e233_pass
 lin3e233_train lin3e233_mark lin3e216_room lin3e213_train lin3e38_lvk lin3h09_down lin3h09_side lin3e93_sweep lin3h10_exit lin3e247_paid
 lin3e247_value lin3e249_guard lin3e52_even lin3e213_contact lin3e42_fast lin3e229_hit lin3e230_cost lin3e529_amount lin3e582_path lin3h12_token
 lin3e351_mass lin3e239_cells lin3h25_dead lin3h26_deadv lin3h61_kind lin3e626_kind lin3d27_death lin3e51_wake.
Definition hitT2 q p (b:nat) v dst l Bs (s m G:N) :=
 let I:=atOdd q s G in let f:=3+z3 q p in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 let V:=trainOut f (S v) (debt5 q p I b) in
 lin3e233_middle.middle q I /\
 exists w X amount,
 Rep (lin3e233_word.firstOdd q I) X (N.of_nat h) /\
 amount=(B-(cellsFN F j+h))+clS (lin3e233_word.firstOdd q I) X+h+olen1 (lastObj p (paidG p))+(b-paidG p) /\
 (Z.of_nat (S w)+4*Z.of_nat (sizeT q p v)=Z.of_nat (amount+trainMass (S v)+length (endc true))+64*V+80)%Z /\
 dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT q p v) 0inf).
Local Transparent after_any.
Theorem hit_tailT2 q p b v c l Bs s m G :
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ hitT2 q p b v dst l Bs s m G.
Proof.
 intros A K T (M & _ & W & Z & u & X0 & RX0 & R0 & -> & Balance).
 destruct (contact5 q p _ b W Z u (ls l (btoks Bs)) (trainR (dts (S v)) (Ddeath *> 0inf)) A M T R0) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 set (f:=3+z3 q p) in *. change (size5 q p) with f in *.
 assert (K0:=K). destruct K0 as ((V10 & Flo & Fhi) & Big). destruct Band as (Lo & _).
 pose proof (p4_lin f ltac:(lia)) as Lf. rewrite <-p4_eq in Lf.
 pose proof (p4_lin v ltac:(lia)) as Lv. rewrite <-p4_eq in Lv.
 pose proof (four_pos v) as Pv. pose proof (gapZ v) as Gz. rewrite !fourS in Gz.
 assert (Inv:PairInv f (S v) (debt5 q p (atOdd q s G) b) (full KE [] W u (N.to_nat Z+(b-paid4 p))) (ls l (btoks Bs)) (Ddeath *> 0inf)
   (point f (debt5 q p (atOdd q s G) b) (full KE [] W u (N.to_nat Z+(b-paid4 p))) (ls l (btoks Bs)) (trainR (dts (S v)) (Ddeath *> 0inf)))).
 { split;[|split;[exact Ready|reflexivity]]. split;[lia|]. rewrite fourS. lia. }
 destruct (across_train _ _ _ _ _ _ _ Inv ltac:(lia)) as (mid & last & R1 & _ & R2 & Tail).
 pose proof (evstep_trans _ _ _ _ Step (evstep_trans _ _ _ _ R1 R2)) as Run.
 destruct Tail as (R & U & X & n & L & E & Mm & ->).
 set (V:=trainOut f (S v) (debt5 q p (atOdd q s G) b)) in *.
 pose proof (four_pos 0) as P0.
 assert (RX:Rep (KE,[],S v+f,V) X 2).
 { split;[intro F;rewrite F in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. clear - E V;lia. }
 pose proof (lin3e107_cfold.vendC_ok _ _ _ _ (vend_even (S v+f) V R ltac:(lia))) as St.
 destruct (lin3e136_fs.freeze_V_blank _ _ _ (3+(S v+f)) _ ltac:(lia) St ltac:(lia) X 2%N RX (ls l (btoks Bs)) [] n)
   as (Zc & Fr & Eq).
 destruct Zc as [|w];[exfalso;(clear - Eq Flo P0 U V V10 f;lia)|].
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Run Fr)|].
 split;[exact M|]. exists w,X0,(full KE [] W u (N.to_nat Z+(b-paidG p))).
 split;[exact RX0|]. split.
 { unfold full. rewrite Nat.add_assoc. exact (f_equal (fun x=>x+(b-paidG p)) Balance). }
 split;[|reflexivity].
 change (clS (KE,[],S v+f,V) X) with (cl KE [] X) in Eq.
 change (paid4 p) with (paidG p) in Mm.
 unfold sizeT. fold f. clear - Eq Mm. lia.
Qed.
Local Opaque after_any.
Lemma tband_num a F I V amt tm len q' tok :
 (1048576<=a -> 1024*a<=F -> F<=3*I -> 16*I<=31*F -> 15*V=60*a*(I+2)-128*a*a-22 ->
 0<=amt<=9000*F -> 0<=tm<=16*a+4*q' -> 0<=len<=100 -> 0<=q' -> 100*q'<=a+F+400 ->
 tok+4*q'=amt+tm+len+64*V+80 -> 64*(a*F)<=tok+1 /\ tok+1<=704*(a*F))%Z.
Proof.
 intros A B C D E Am Tm Ln Q0 Q T.
 assert (X1:(a*F<=a*(3*I))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X2:(a*(16*I)<=a*(31*F))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X3:(a*(1024*a)<=a*F)%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X4:(1048576*F<=a*F)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (X5:(0<=a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (E':(15*V=60*(a*I)+120*a-128*(a*a)-22)%Z) by (rewrite E;ring).
 replace (a*(3*I))%Z with (3*(a*I))%Z in X1 by ring.
 replace (a*(16*I))%Z with (16*(a*I))%Z in X2 by ring.
 replace (a*(31*F))%Z with (31*(a*F))%Z in X2 by ring.
 replace (a*(1024*a))%Z with (1024*(a*a))%Z in X3 by ring.
 clear E. revert X1 X2 X3 X4 X5 E'. generalize (a*F)%Z,(a*I)%Z,(a*a)%Z. intros x y z X1 X2 X3 X4 X5 E. lia.
Qed.
Lemma trainMass_le p : (Z.of_nat (trainMass p)<=4*p4 p+4*Z.of_nat p)%Z.
Proof.
 induction p as [|p IH];[cbn;lia|].
 rewrite trainMassS,!Nat2Z.inj_add,gapZ,!fourS. pose proof (four_pos p). lia.
Qed.
Definition bandT z (w:nat) := (p4 (z+3)<=Z.of_nat w<=11*p4 (z+3))%Z.
Local Transparent hitT2.
Lemma hitT_upper P x g gf p b v dst l Bs u m :
 let q:=S (Pnx P) in let f:=3+z3 q p in
 RegA P -> (4*x<=4^Z.of_nat P)%Z -> (0<=hitValue P x (Z.of_N g))%Z -> (thirdGap P gf<=p4 q)%Z ->
 measured_child P x g u m ->
 scales3 q p -> scales5 f v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 hitT2 q p b v dst l Bs u m (Z.to_N (thirdGap P gf)) ->
 exists w, bandT (v+f) (w+2) /\
 dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT q p v) 0inf).
Proof.
 intros q f R Xb Hit Gap Meas A K T (M & w & X & amount & RX & Am & Eq & ->).
 exists w. split;[|reflexivity].
 pose proof (stop_cap _ _ _ _ _ _ R Xb Hit Meas Gap) as Cap. cbv zeta in Cap. fold q in Cap.
 destruct (stop_numbers P x g gf u m Meas) as [_ E]. fold q in E. rewrite <-E in Cap.
 pose proof (fits_stop (FO q t1) u (N.to_nat m) (N.to_nat (Z.to_N (thirdGap P gf))) (or_intror eq_refl) (proj1 Meas)) as Fit.
 cbv zeta in Fit.
 pose proof (object_bound q p _ X _ (paidG p) A RX) as Ob.
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 change (size5 q p) with f in Band.
 assert (E2:p4 f=(64*p4 (z3 q p))%Z).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p))%Z. rewrite !fourS. ring. }
 pose proof (compare_p4 q (z3 q p) ltac:(unfold z3;lia)) as C1.
 pose proof (compare_p4 p (z3 q p) ltac:(unfold z3;lia)) as C2.
 pose proof (four_pos q). pose proof (four_pos (z3 q p)). pose proof (paidG_eq p) as PG.
 assert (S1:(0<=Z.of_nat amount<=9000*p4 f)%Z) by lia.
 fold f in Eq. unfold trainOut in Eq.
 pose proof (trv_formula (S v) (value f (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))) as TF.
 rewrite fourS in TF.
 destruct K as ((V10 & Flo & Fhi) & Big). destruct Band as (Lo & Hi).
 pose proof (trainMass_le (S v)) as TM. rewrite fourS in TM.
 pose proof (p4_lin f ltac:(lia)) as Lf. rewrite <-p4_eq in Lf.
 pose proof (p4_lin v ltac:(lia)) as Lv. rewrite <-p4_eq in Lv.
 pose proof (compare_p4 10 v V10) as C10. change (p4 10) with 1048576%Z in C10.
 unfold bandT. replace (v+f+3) with (S (S (S (v+f)))) by lia. rewrite !fourS,p4plus.
 assert (LN:length (endc true)<=100) by (cbn;lia).
 unfold sizeT in Eq. fold f in Eq.
 pose proof (tband_num (p4 v) (p4 f) _ (lin3e116_abs.trv (S v) (value f (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))) (Z.of_nat amount) (Z.of_nat (trainMass (S v))) (Z.of_nat (length (endc true)))
   (Z.of_nat (3+(S v+f))) (Z.of_nat (S w)) C10 Big Lo Hi ltac:(rewrite TF;ring)) as N.
 clear - N TF S1 TM LN Lf Lv Eq. lia.
Qed.
Local Opaque hitT2.
Fixpoint hittenT2 ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ hitT2 (S (Pnx P)) p b v0 dst l Bs u m (Z.to_N (thirdGap P gf))
    | _::_=>hittenT2 tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_hitT2 ds ss r s n l p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 crossed_any ds ss r s n l p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c ->
 exists dst, c -[tm]->+ dst /\ hittenT2 ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H K B T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (hit_tailT2 (S (Pnx (dP d))) p b v c _ _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Theorem rows_tailT2 ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf))=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ hittenT2 ds ss r s n l p b v dst.
Proof.
 intros A K Band E T.
 pose proof (paidG_eq p) as U. pose proof (four_pos p) as P4.
 assert (Paid:paidG p<=b) by (clear - U P4 Band;lia).
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf))=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 destruct (rows_any ds ss r s n l Rt p (paidG p) _ c A (Z.eq_le_incl _ _ (eq_sym U)) E' T)
   as (mid & Run & Rows).
 destruct (rows_hitT2 ds ss r s n l p b v mid A K Band Rows) as (dst & Path & Sent).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|exact Sent].
Qed.
Theorem restore_hitT2 ds : forall ss r s n l p b v0 dst,
 let f:=3+z3 (child_size ds) p in
 scales3 (child_size ds) p -> scales5 f v0 ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss r ->
 hittenT2 ds ss r s n l p b v0 dst ->
 exists w Bs, bandT (v0+f) (w+2) /\ ge2 Bs /\
 dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT (child_size ds) p v0) 0inf) /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 induction ds as [|d t IH];intros ss r s n l p b v0 dst f A K Bd Cap T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f0 t].
 - destruct T as (-> & Hb). destruct Cap as (R0 & Xb & Hit & Gap).
   cbn [child_size] in *.
   destruct (hitT_upper _ _ _ _ p b v0 dst l Bs a m R0 Xb Hit Gap M A K Bd Hb) as (w & Band & ->).
   exists w,Bs. refine (conj Band (conj Y (conj eq_refl _))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by (clear;lia).
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) p b v0 dst A K Bd Cap T) as (w & Us & Band & Ge & Run & A1).
   exists w,(Us++Bs). split;[exact Band|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A1 v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f0::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Theorem exit_fail_T2 n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf)) Q (zoneT (d::ds) (row::t) []) c ->
 exists w dst, bandT (v+f) (w+2) /\ c -[tm]->+ dst /\
 farK n Fb FrozenV (2+v+f) (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat (w+2))) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H Cap (F & R & Far & Free).
 destruct (path_stopT n Fb R Q d ds row t c E H Free) as (mid0 & Path0 & u & x & Carry & Stop).
 destruct (rows_tailT2 _ _ _ _ _ _ R p b v mid0 Size K Band Far Stop) as (mid & Run0 & Fall).
 pose proof (progress_trans _ _ _ _ Path0 Run0) as Path.
 destruct (restore_hitT2 _ _ _ _ _ _ _ _ _ _ Size K Band Cap Fall) as (w & Bs & Bd & Ge & -> & Gap).
 fold f in Bd.
 set (q':=sizeT (child_size (d::ds)) p v) in *.
 assert (Z1:Fin (lin3e52_even.fzV q' 0inf)) by exact (lin3f07_parent.Fin_endTail (KV,[],q',0%Z)).
 destruct Z1 as (R' & U).
 exists w.
 specialize (Gap w R' (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep w (lin3e52_even.fzV q' 0inf)) in Gap.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S w)) (lin3e52_even.fzV q' 0inf) R' _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A).
 exists last. rewrite left_true,free_true in *.
 refine (conj Bd (conj (progress_trans _ _ _ _ Path Move) _)).
 apply free_violet with (R:=R');[|exact A].
 rewrite <-U. unfold q'. rewrite sizeT_eq. fold f. reflexivity.
Qed.
Theorem exit_fail_K1b n Fb Q d ds row t c p b v g :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat (S b)<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b (rs [T1;T0] (lin3e197_span.behind (S v) g 0inf)) Q (zoneT (d::ds) (row::t) []) c ->
 exists w dst, bandT (v+f) (w+2) /\ c -[tm]->+ dst /\
 farK n Fb FrozenV (2+v+f) (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat (w+2))) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H Cap Far.
 pose proof (irr_dead _ _ _ _ _ _ _ _ _ Far) as Far2.
 rewrite (death_dts (S v) g 0inf ltac:(destruct K as ((V10 & _) & _);lia)),lin3e44_reach.zeros_blank in Far2.
 exact (exit_fail_T2 n Fb Q d ds row t c p (S b) v E Size K Band Young Room H Cap Far2).
Qed.
End lin3h62_tband.

Module lin3i32_fail.
Import Znumtheory Zpow_facts lin3r_rules lin3f07_parent lin3e221_loop lin3e93_sweep lin3e227_relay lin3h05_origin lin3h09_side lin3e582_path
 lin3e233_mark lin3e233_train lin3e41_tow lin3e281_clear lin3e279_rows lin3h13_zone lin3e223_place lin3e216_room.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales5 := lin3e249_guard.scales5.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Theorem fail_shortK n Fb Q d ds row t c p b v r0 X kd hd bb st :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let j:=child_size (d::ds) in let f:=3+z3 j p in let e1:=2+v+f in
 let zone:=fun a=>zoneT (d::ds) (cleared (d::ds) (row::t) rr a) [] in
 3<=ka -> dP d=upperP ka -> scales3 j p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b /\ Z.of_nat b<p4 (z3 j p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrFar n Fb true (S (S p)) b (lin3f07_parent.endTail st) Q (zoneT (d::ds) (row::t) []) c ->
 exists sk pk tt (a:N) dst, (2<=a)%N /\ (p4 tt<=Z.of_N a<=11*p4 tt)%Z /\ c -[tm]->+ dst /\
  farK n Fb sk pk (S Q) (zone a) dst /\ kindCase kd sk pk tt e1.
Proof.
 intros ka rr j f e1 zone K3 E Sc K5 Band Young Room St Mg Kn Far.
 assert (V1:2<=S v) by (destruct K5 as ((V10 & _) & _);clear - V10;lia).
 assert (Cap:lin3h12_token.capT (d::ds) (row::t) rr)
   by exact (lin3h13_zone.short_cap ka K3 ds d row t rr 1 (eq_trans E (lin3h13_zone.upper_row ka)) St).
 assert (Band2:(2*p4 p<=Z.of_nat b<=p4 (z3 j p))%Z) by (clear - Band;lia).
 destruct (lin3h26_three.exit_fail_three n Fb Q d ds row t c p b v r0 X kd hd bb st E Sc K5 Band
   Young Room St Mg Kn Far) as [(EK & _)|[(EK & _)|(EK & _)]];subst kd.
 - destruct (lin3h23_blank.tail_table9 r0 X KVk hd (S v) bb st 0 V1 Mg Kn) as [(_ & _ & Tl)|[(D0 & _)|(D0 & _)]];try discriminate.
   rewrite Tl in Far.
   pose proof (lin3h61_band.exit_fail_V2 n Fb Q d ds row t c p b v E Sc K5 Band2 Young Room St Cap Far) as B2.
   cbv zeta in B2. fold ka rr j in B2. fold f in B2.
   destruct B2 as (a & dst & A2 & BdV & RunE & A).
   destruct (lin3h61_band.band_grid _ _ BdV) as (tt & Tr & Bt).
   exists lin3e626_kind.PlainB,(v+f),tt,a,dst. split;[exact A2|]. split;[exact Bt|]. split;[exact RunE|].
   split;[exact (lin3h61_kind.blank_plain n Fb (v+f) _ _ _ A)|].
   left. unfold e1. clear - Tr. repeat split;lia.
 - destruct (lin3h23_blank.tail_table9 r0 X KEk hd (S v) bb st 0 V1 Mg Kn) as [(D0 & _)|[(D0 & _)|(_ & _ & Tl)]];try discriminate.
   rewrite Tl in Far.
   pose proof (lin3h29_fail.exit_fail_B2 n Fb Q d ds row t c p b v E Sc K5 Band2 Young Room St Cap Far) as B2.
   cbv zeta in B2. fold ka rr j in B2. fold f in B2. rewrite (lin3h25_failb.final_size f v) in B2. fold e1 in B2.
   destruct B2 as (y & dst & Bd & RunE & A).
   exists lin3e626_kind.DeathTrain,(v+f),e1,(N.of_nat y),dst.
   pose proof (lin3e216_room.compare_p4 1 e1 ltac:(unfold e1;clear;lia)) as C1. change (p4 1) with 4%Z in C1.
   split;[clear - C1 Bd;lia|]. split;[rewrite nat_N_Z;exact Bd|]. split;[exact RunE|].
   split;[exact (lin3h61_kind.blank_death n Fb (v+f) _ _ _ A)|].
   right. left. unfold e1. clear. repeat split;lia.
 - destruct (lin3h23_blank.tail_table9 r0 X K1k hd (S v) bb st 0 V1 Mg Kn) as [(D0 & _)|[(_ & _ & Tl)|(D0 & _)]];try discriminate.
   rewrite Tl in Far.
   pose proof (lin3h62_tband.exit_fail_K1b n Fb Q d ds row t c p b v 0 E Sc K5
     ltac:(clear - Band;unfold j in Band;lia) Young Room St Cap Far) as B2.
   cbv zeta in B2. fold ka rr j in B2. fold f in B2.
   destruct B2 as (w & dst & Bd & RunE & A).
   exists lin3e626_kind.FrozenV,e1,(e1+1),(N.of_nat (w+2)),dst.
   split;[clear;lia|]. split.
   { rewrite nat_N_Z. unfold lin3h62_tband.bandT in Bd. replace (e1+1) with (v+f+3) by (unfold e1;clear;lia). exact Bd. }
   split;[exact RunE|]. split;[exact A|].
   right. right. repeat split;reflexivity.
Qed.
End lin3i32_fail.

Module lin3i32_exit.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3e227_relay lin3h12_route
 lin3e582_path lin3e512_turn lin3h15_base lin3h15_e505_step lin3e233_train lin3e41_tow lin3e281_clear lin3h14_open lin3e521_scale lin3e242_limit
 lin3e520_gaps lin3e226_space lin3h12_join lin3e288_class lin3e508_dist lin3e20_zone lin3e223_place lin3e34_tr lin3h16_e511_scale lin3h17_e512_turn
 lin3h17_e546_cut lin3e525_tick lin3h22_values lin3e213_train lin3e42_fast lin3e570_row lin3e570_slots lin3e570_lift lin3e570_chain lin3e570_ready
 lin3e565_seed lin3e551_read lin3e558_quiet lin3h50_bridge lin3h50_lift lin3h53_stack lin3h56_stack lin3i25_sizes lin3i25_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Import lin3i27_grow lin3e570_quiet lin3e564_small lin3e572_short lin3e560_bank lin3e552_scan lin3i32_tok lin3i32_fail.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Lemma pow4_pos c : 1<=4^c.
Proof. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Local Opaque lin3h22_values.amountAt.
Section Fail.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Definition irrFailed (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=8*4^m-3 in let D:=2*S (thirdDate h)+2 in
 exists sk pk tt (a:N) z y1 w,
  farK n FbN sk pk (2*D+3) (rowK ka D z) c /\ kindCase kd sk pk tt e1 /\
  (2<=a)%N /\ (p4 tt<=Z.of_N a<=11*p4 tt)%Z /\
  overRow d2 (amK ka) h z y1 /\ stackOver (moved (rU 0 m) 5) y1 w /\
  emptySlots (dsc m) (bT m) 5 (a-2) w [] /\ readyK ka D.
End Fail.
Import lin3h12_route lin3e560_gap lin3e233_mark lin3e279_rows lin3e536_flow lin3e306_gap lin3e242_fall lin3e306_contact lin3h30_ladder lin3e537_cross
 lin3e20_zone lin3h17_e546_gate lin3e583_four lin3e572_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Lemma two_amount ka (d2:ldat) W U K u : rowRect d2 W (amF ka) U K -> u<=U ->
 rowIn d2 (amK ka) u=@lin3h52_chain.amtD true ka (2*S u+2).
Proof.
 intros R H. rewrite lin3h52_tower.amt_call. symmetry.
 exact (lin3ex6u_c_h50_bridge.rect_input _ _ _ _ _ R u H).
Qed.
Import lin3e221_loop lin3h12_route lin3e512_turn lin3h15_e505_step lin3e306_contact lin3e20_zone lin3h17_e512_turn lin3e213_train lin3h53_stack
 lin3i27_grow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation scales5 := lin3e249_guard.scales5.
Section Fail.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrFailed := (lin3i32_exit.irrFailed n d2 dsc).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Theorem irr_fail FbN m g (mid:Q*tape) v r0 X kd hd bb st :
 let E:=farE e C (S (S m)) in let f:=farX e C (S (S m)) in
 lin3i27_life.lineOK n d2 W U K (3*4^m-3+4^m) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> S m+5<=5*P0K ka ->
 scales5 f v -> (38*p4 E<=Z.of_nat g)%Z -> (Z.of_nat g<p4 (f-3))%Z ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrTouched n d2 dsc FbN (lin3f07_parent.endTail st) m g mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN m kd (2+v+f) dst.
Proof.
 intros E f L T HJ K5 Res Top Mg Kn (z & y1 & tok & Far & O & St & Pr & Pres & Rd).
 pose proof (pow4_pos m) as Pm.
 pose proof (level_rows n (S m) HJ) as (Sp & _ & Sc).
 pose proof T as T'. destruct T as (T & LA & IB).
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 assert (K6:6<=ka) by lia.
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 pose proof (far_touch e C (S m) p Ep) as EF. pose proof (far_life e C (S m) p Ep) as EL.
 fold E in EF,Sc. fold f in EL.
 change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in Sc. rewrite <-EP in EF,EL,Sp,Sc.
 set (dn:=dsc m) in *. set (rn:=bT m) in *. set (P:=dP dn) in *.
 assert (EH:dbHeight P p=E-1).
 { rewrite <-EF. unfold dbHeight,lin3e371_end.endHeight,lin3e242_limit.finalSize. clear - P p;lia. }
 assert (E2:E=S (S (E-2))) by (rewrite <-EF;unfold lin3e242_limit.finalSize;(clear - P p;lia)).
 assert (Ef:f=3+z3 (S (Pnx P)) (E-2)).
 { rewrite <-EL,<-EF. unfold lin3e242_limit.finalSize. f_equal. }
 fold E in Far,Pr. rewrite <-EH in Pr.
 assert (U5:5<=P) by (pose proof (proj1 (proj1 RA));lia).
 destruct IB as (F & Lr & B).
 destruct (row_three dn rn 1 (N.of_nat (tok-2)) (fresh tok) true E
    (fun u V=>F u ltac:(lia)) Pres eq_refl) as (s & Wa & J & Tl & D).
 rewrite (row_slots dn rn 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z9. rewrite Tl in Z9.
 set (s0:=(rowList dn rn 4,sixGap P,Some (feeAt dn rn 1),Some (savedAt dn rn 1 (N.of_nat (tok-2))))) in *.
 assert (Z0:s=[lvOf P s0]) by exact Z9. clear Z9.
 assert (C1:(4100<=feeAt dn rn 1)%N).
 { pose proof (proj2 J) as Ob. rewrite Z0 in Ob. apply read_stock in Ob. exact (proj2 Ob). }
 pose proof (row_slots_paid dn rn 4 (F 4 ltac:(lia))) as Qs.
 pose proof (proj1 (proj2 (proj1 (proj1 Qs)))) as M.
 pose proof (price_cap dn rn 1 (F 1 ltac:(clear;lia))) as Kc.
 pose proof (low_contact P p tok (rowPrice dn rn 1) (rowPrice dn rn 2) RA Sp Pr
    ltac:(unfold P;(clear - E E2 Kc dn rn; lia)) (price_cap dn rn 2 (F 2 ltac:((clear; lia))))) as Xc.
 pose proof (tok_top dn (rowIn dn rn 4) (rowList dn rn 4) (rowPrice dn rn 4)
    (feeAt dn rn 1) (savedAt dn rn 1 (N.of_nat (tok-2))) U5 Qs (proj1 (price_position dn rn 4 M))
    C1 Lr B Xc) as V0.
 fold P in V0. fold s0 in V0.
 pose proof (proj2 (rows_still _ _ _ _ _ _ _ _ _ g Wa)) as A3.
 pose proof (tower_linked n d2 dsc m T' m 0 ltac:(clear;lia)) as Lk9. fold dn rn P in Lk9.
 pose proof (tower_bottom n d2 dsc m T' EP2) as Bot. fold dn P in Bot.
 pose proof (tower_clock n d2 dsc m T') as Clk. fold dn rn in Clk.
 set (l0:=rU 0 m) in *.
 assert (Cn:forall q, cnt l0 q=4^m*q) by (intro q;unfold l0;apply rows_cnt).
 assert (RA2:RegA (dP d2)) by exact (proj1 (proj2 R)).
 remember (4^m) as q4 eqn:Eq4.
 set (ht:=3*q4-3+q4) in *.
 assert (Lk3:linked (moved l0 1) P (rowIn dn rn) 1 3).
 { apply (linked_moved l0 P (rowIn dn rn) 0 1 3). apply linkedC_linked.
   exact (linkedC_less dsc _ _ _ _ 9 4 ltac:(clear;lia) Lk9). }
 assert (Bot3:botP (moved l0 1) P=Pnx (dP d2)) by (rewrite botP_moved;exact Bot).
 pose proof (botU_moved l0 0 1) as BU1. change (0+1) with 1 in BU1.
 assert (Ein3:forall i, i<cnt (moved l0 1) 3 ->
   botF (moved l0 1) (rowIn dn rn) (botU (moved l0 1) 1+i)=childClock d2 (amK ka) (ht+i)).
 { intros i Hi. rewrite cnt_moved,Cn in Hi. rewrite botF_moved,BU1,Cn.
   replace (botU l0 0+q4*1+i) with (botU l0 0+(q4+i)) by (clear - l0;lia). rewrite Clk by (clear - Hi; lia). f_equal. unfold ht. clear;lia. }
 assert (L3:lin3i27_life.lineOK n d2 W U K ht (cnt (moved l0 1) 3)).
 { rewrite cnt_moved,Cn. split;[exact K7|]. split;[intros Q0 HQ;apply Room;(clear - HQ Pm ht;lia)|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;(clear - E E2 Pm ht;lia)|].
   split;[exact EP2|]. split;[exact R|]. (clear - HK HU Pm ht; lia). }
 destruct (lin3i27_life.irr_stackD n d2 W U K FbN _ (moved l0 1) P (rowIn dn rn) 1 ht 3 z y1 (fresh tok) true E g true E g s mid
   L3 Rd O St Lk3 Bot3 Ein3 A3 Res Far) as (w & y2 & c1 & Run1 & Far1 & O1 & St1 & Rd1 & _ & _).
 rewrite cnt_moved,Cn in Far1,O1,Rd1. rewrite moved_moved in St1. change (1+3) with 4 in St1.
 set (h3:=ht+q4*3) in *.
 assert (ED3:2*S (thirdDate ht)+2+8*(q4*3)=2*S (thirdDate h3)+2) by (unfold h3,thirdDate;(clear - ht;lia)).
 rewrite ED3 in Far1,Rd1.
 assert (Lk1:linked (moved l0 4) P (rowIn dn rn) 4 1).
 { apply (linked_moved l0 P (rowIn dn rn) 0 4 1). apply linkedC_linked.
   exact (linkedC_less dsc _ _ _ _ 9 5 ltac:(clear;lia) Lk9). }
 rewrite Z0 in St1.
 destruct (tok_stack (moved l0 4) true E g P (rowIn dn rn) 4 (S (Pnx P)) y2 [lvOf P s0] _ Lk1 St1 V0)
   as (s1 & wf1 & A4 & V4 & St4).
 pose proof (botU_moved l0 0 4) as BU4. change (0+4) with 4 in BU4.
 rewrite botP_moved,Bot,botF_moved,BU4,cnt_moved,!Cn in A4,V4.
 set (c1n:=q4*1-1) in *. assert (Ec:q4=S c1n) by (unfold c1n;(clear - E E2 Pm; lia)). clearbody c1n.
 assert (Ein4:forall i, i<=c1n -> botF l0 (rowIn dn rn) (botU l0 0+q4*4+i)=childClock d2 (amK ka) (h3+i)).
 { intros i Hi. replace (botU l0 0+q4*4+i) with (botU l0 0+(q4*4+i)) by (clear - l0;lia). rewrite Clk by (clear - Ec Hi h3 ht;lia).
   f_equal. unfold h3,ht. clear;lia. }
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) c1n _ h3 _ _ _ _ _ _ _ _
   (fun i Hi=>Ein4 i ltac:(clear - Hi;lia)) A4) as A4'.
 rewrite (Ein4 c1n (le_n _)) in V4.
 destruct (lin3h52_tower.tower_runG n FbN _ d2 W U K h3 c1n w y2 true E g true E g s1 c1 K7
   ltac:(intros _;apply Room;unfold thirdDate,h3,ht;(clear - E E2 Ec Eq4; lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate,h3,ht;(clear - Ec; lia))
   Rd1 EP2 R ltac:(unfold h3,ht;(clear - Ec HU ht; lia)) ltac:(unfold h3,ht;(clear - Ec HK ht; lia)) O1 A4' Res Far1)
   as (w2 & c2 & Run2 & Far2 & O2 & Rd2 & _ & _).
 set (h4:=h3+c1n) in *.
 assert (ED4:2*S (thirdDate h3)+2+8*c1n=2*S (thirdDate h4)+2) by (unfold h4,thirdDate;(clear - h3;lia)).
 rewrite ED4 in Far2,Rd2.
 destruct (tok_one d2 (amK ka) h4 w2 s1 (S (Pnx P)) wf1 true E g RA2
   (lin3h53_stack.rect_paidN d2 W (amF ka) U K (S h4) R ltac:(unfold h4,h3,ht;(clear - Ec HU ht; lia)) ltac:(unfold h4,h3,ht;(clear - Ec HK ht; lia)))
   O2 V4) as (s2 & wf2 & A5 & V5 & O5).
 rewrite EP2 in A5,V5.
 set (D4:=2*S (thirdDate h4)+2) in *.
 assert (Eamt:forall i, i<=3 -> rowIn d2 (amK ka) (thirdDate h4+i)=@lin3h52_chain.amtD true ka (D4+2*i)).
 { intros i Hi. rewrite (lin3i32_exit.two_amount ka d2 W U K (thirdDate h4+i) R ltac:(unfold thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 HU Hi h3 h4 ht; lia))).
   f_equal. unfold D4,thirdDate. clear - h4;lia. }
 destruct (lin3h52_chain.root_runG n FbN _ 3 (rowIn d2 (amK ka)) (thirdDate h4) D4 true E g w2 true E g s2 c2
   K7 ltac:(intros _;apply Room;unfold D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4 ht; lia)) ltac:(unfold D4;(clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia))
   Rd2 (fun i Hi=>Eamt i ltac:((clear - Hi; lia))) A5 Res Far2) as (c3 & Run3 & Far3 & Rd3 & _ & _).
 set (D5:=D4+2*3) in *.
 rewrite (Eamt 3 (le_n _)) in V5. fold D5 in V5. rewrite (@lin3h52_chain.amtD_eq true) in V5.
 destruct (@lin3i32_root.tok_root true ka D5 _ (S (Pnx P)) s2 wf2 ltac:((clear - K7; lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D5,D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia))
   Rd3 V5) as (V6 & Bl & Rd6).
 destruct V6 as (d & ds & row & ss & Ed & Sh & Ej & Ez & Ew).
 rewrite (@lin3h52_chain.rowD_eq true) in Far3. rewrite Ez in Far3.
 rewrite (lin3h52_chain.due_lineT ka) in Sh,Ew.
 set (Q5:=2*D5+3) in *.
 assert (Sh':shortPath d ds row ss (balanceAt ka (17+8*Q5) (2+2*Q5))) by exact Sh.
 assert (Ew':forall a, zoneT (d::ds) (cleared (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)) a) []=
   @lin3h15_e505_step.line true ka (2*(D5+2)) (startRow (D5+2) (@lin3h17_e512_turn.refund true ka D5)) (wf2 a))
   by (intro a;symmetry;exact (Ew a)).
 pose proof (fail_shortK n FbN Q5 d ds row ss c3 (E-2) g v r0 X kd hd bb st) as FS.
 cbv zeta in FS. rewrite Ej in FS. rewrite <-Ef in FS. rewrite <-E2 in FS.
 assert (Band:(2*p4 (E-2)<=Z.of_nat g /\ Z.of_nat g<p4 (z3 (S (Pnx P)) (E-2)))%Z).
 { split.
   - pose proof (lin3h12_route.four_le (E-2) E ltac:((clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia))). pose proof (lin3e508_dist.quad_pos E). (clear - D4 E E2 ED4 Ec Eq4 H Res h3 h4; lia).
   - replace (z3 (S (Pnx P)) (E-2)) with (f-3) by (rewrite Ef;(clear - D4 E E2 ED4 Ec Eq4 P h3 h4; lia)). exact Top. }
 destruct (FS ltac:((clear - K6; lia)) Ed Sc K5 Band ltac:(intros _;unfold Q5;(clear - D4 D5; lia))
   ltac:(apply Room;unfold Q5,D5,D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia)) Sh' Mg Kn Far3)
   as (sk & pk & tt & a & c4 & A2 & Bt & Run4 & FK & KC).
 rewrite (Ew' a) in FK. replace (S Q5) with (2*(D5+2)) in FK by (unfold Q5;(clear - D5; lia)).
 pose proof (Bl a true 0 0) as B3.
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lineT ka J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) B3)) as B3'.
 destruct (lin3h61_kind.near_kind n FbN sk pk (2*(D5+2)) 3 true 0 _ true _ c4
   ltac:(change (lin3e368_origin.origin true) with 1;(clear - D4 D5; lia))
   ltac:(apply Room;unfold D5,D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4 ht; lia)) B3' FK) as (c5 & Run5 & FK5).
 exists c5. split.
 { apply (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run1 (evstep_trans _ _ _ _ Run2 Run3))).
   exact (progress_evstep_trans _ _ _ _ Run4 Run5). }
 assert (EDf:2*S (thirdDate (8*q4-3))+2=D5+2) by (unfold D5,D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4 ht; lia)).
 assert (Ehf:8*q4-3=S h4) by (unfold h4,h3,ht;(clear - D4 D5 E E2 EDf Ec Eq4 h3 h4 ht; lia)).
 set (wt:=[lvOf P (empty_row dn (rowIn dn rn 4) s0 a)]).
 exists sk,pk,tt,a. exists (wf2 a). exists (wf1 a). exists wt. cbv zeta. rewrite <-Eq4. rewrite EDf.
 split.
 { unfold lin3h52_chain.rowD. replace (D5+2-2) with D5 by (clear - D4 D5 E E2 ED3 ED4 EDf Ec Ehf Eq4 h3 h4 ht; lia).
   replace (2*(D5+2)+3) with (2*D5+7) in FK5 by (clear - D5; lia). replace (2*(D5+2)+3) with (2*D5+7) by (clear - D5; lia). exact FK5. }
 split;[exact KC|]. split;[exact A2|]. split;[exact Bt|].
 split;[rewrite Ehf;exact (O5 a)|].
 split.
 { pose proof (St4 a) as S5. rewrite moved_moved in S5. exact S5. }
 split.
 - assert (O2':observed P (rowIn dn rn 4) s wt).
   { rewrite Z0. eapply keeping;[reflexivity|exact (proj1 Qs)]. }
   assert (Tt:v+f<=tt).
   { destruct KC as [(_ & _ & H1 & H2)|[(_ & _ & H1 & H2)|(_ & _ & H1 & H2)]];(first [clear - D4 D5 E E2 ED4 EDf Ec Ehf Eq4 H1 H2 f h3 h4 ht; lia | clear - D4 D5 E E2 ED4 EDf Ec Ehf Eq4 H2 f h3 h4 ht; lia | clear - D4 D5 ED4 EDf Ec Ehf Eq4 H2 f h3 h4 ht; lia | lia]). }
   assert (Hs:stocked P (dM dn) wt).
   { pose proof (fresh_stock P (dM dn) (N.to_nat a) (tt-1) RA (max_width dn (proj1 (proj1 LA)))
       ltac:(rewrite Ef in Tt;unfold z3,Pnx in Tt;(clear - D4 D5 E E2 ED4 EDf Ec Ehf Eq4 P Tt U5 h3 h4 ht; lia))
       ltac:(replace (S (tt-1)) with tt by (rewrite Ef in Tt;unfold z3 in Tt;(clear - D4 D5 E E2 ED4 EDf Ec Ehf Eq4 P Tt h3 h4 ht; lia));(clear - Bt; lia))) as FS2.
     unfold stocked,wt,empty_row. rewrite visible_row.
     change (B0of P (dM dn)<=Z.of_N (a-2))%Z.
     change (B0of P (dM dn)<=Z.of_N (N.of_nat (N.to_nat a-2)))%Z in FS2. (clear - FS2 P dn; lia). }
   pose proof (hold_row dn rn 4 s wt (proj1 (proj2 (proj1 (proj1 LA)))) J O2' Hs) as P5.
   split;[exact P5|]. split;[|reflexivity].
   apply (row_clock _ _ _ _ _ P5). eexists. unfold wt,empty_row. rewrite visible_row. reflexivity.
 - replace (D5+2-2) with D5 by (clear - D4 D5 E E2 ED3 ED4 EDf Ec Ehf Eq4 h3 h4 ht; lia). exact Rd6.
Qed.
Theorem irr_fail_credit FbN m res fc g (mid:Q*tape) v r0 X kd hd bb st :
 let E:=farE e C (S (S m)) in let f:=farX e C (S (S m)) in
 lin3i27_life.lineOK n d2 W U K (3*4^m-3+4^m) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> S m+5<=5*P0K ka ->
 scales5 f v -> creditAt res e fc -> E+3<=res ->
 (Z.of_nat fc-32*p4 E<=Z.of_nat g)%Z -> g<=fc -> (Z.of_nat fc<p4 (f-3))%Z ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrTouched n d2 dsc FbN (lin3f07_parent.endTail st) m g mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN m kd (2+v+f) dst.
Proof.
 intros E f L T HJ K5 Cr Band Lo Hi Top Mg Kn G.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 assert (EL0:e+9<=E).
 { unfold E. rewrite (farE_step e C (S m) ltac:(lia)). pose proof (farE_low e C (S m)). lia. }
 pose proof (lin3h12_join.credit_reserve res e (S E) fc ltac:(lia) ltac:(lia) Cr) as Rv.
 rewrite fourS in Rv. pose proof (lin3e508_dist.quad_pos E) as PE. unfold E,f in *.
 exact (irr_fail FbN m g mid v r0 X kd hd bb st L T HJ K5 ltac:(lia) ltac:(lia) Mg Kn G).
Qed.
Theorem irr_to_fail FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st :
 let M:=ka-6 in let f:=farX e C (ka-4) in
 m0<=M ->
 (forall j, m0<=j<M -> lin3i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ lin3ex6u_c_i27_grow.towerOK n d2 dsc j) ->
 lin3i27_life.lineOK n d2 W U K (3*4^M-3) (5*4^M) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc M -> ka<=5*P0K ka ->
 creditAt res e fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> scales5 f v ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 irrGrown n d2 dsc FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN M kd (2+v+f) dst.
Proof.
 intros M f HM H LM TM HP Cr Band Top K5 Mg Kn GO G.
 destruct LM as (K7 & Room & Lim & EP2 & R & HU & HK).
 assert (K6:6<=ka) by lia. pose proof (pow4_pos M) as Pm.
 assert (EM:ka-4=S (S M)) by (unfold M;lia).
 assert (L1:lin3i27_life.lineOK n d2 W U K (3*4^M-3) (4^M)).
 { split;[exact K7|]. split;[intros Q0 HQ;apply Room;lia|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia|].
   split;[exact EP2|]. split;[exact R|]. lia. }
 assert (L2:lin3i27_life.lineOK n d2 W U K (3*4^M-3+4^M) (4*4^M)).
 { split;[exact K7|]. split;[intros Q0 HQ;apply Room;unfold thirdDate in *;lia|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia|].
   split;[exact EP2|]. split;[exact R|]. lia. }
 destruct (lin3ex6u_c_x06_w_i27_grow.irr_growth n d2 W U K dsc FbN _ res fc m0 y mid HM H L1 TM HP Cr Band GO G)
   as (g & c1 & Run1 & G1 & Lo & Hi).
 unfold irrBand in Band. unfold f in *. rewrite EM in Band,Lo,Top,K5 |- *.
 destruct (irr_fail_credit FbN M res fc g c1 v r0 X kd hd bb st L2 TM ltac:(unfold M;lia) K5 Cr Band Lo Hi Top
   Mg Kn G1) as (dst & Run2 & F2).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|exact F2].
Qed.
End Fail.
End lin3i32_exit.

Module lin3h39_touch.
Import Znumtheory Zpow_facts lin3e41_tow lin3e525_tick lin3h36_gate.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma forecast_furtherG d r rs G g gf : fullGate d r rs g gf ->
 lin3e258_forecast.forecast d r (lin3e257_budget.brief (rs,G,Some g,Some gf))=further (dP d) (lastPaid (dP d) r rs) g gf.
Proof.
 intros (S0 & _). rewrite (proj2 (proj2 S0)). reflexivity.
Qed.
End lin3h39_touch.

Module lin3h81_tick.
Import lin3e257_div lin3e255_tick lin3h15_e504_class Znumtheory Zpow_facts lin3e223_place lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist
 lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four lin3e20_zone
 lin3e34_tr lin3e525_tick lin3e257_gate lin3e259_index lin3e38_fin lin3h15_e505_pay lin3h15_e505_clock lin3h17_e515_fund lin3h17_e546_gate
 lin3h17_e546_cut lin3h17_e557_band lin3h18_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid token outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e227_relay.balanceAt exitPay due.
Local Transparent lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Theorem split_tick ka Q m G g gf (z':list lev) :
 6<=ka -> rootLimit ka Q -> ordinary Q (m,G,Some g,Some gf) -> fundsAt ka Q (m,G,Some g,Some gf) ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 fundsAt ka (S Q) (advance ka Q (m,G,Some g,Some gf)) /\
 lvOf (upperP ka) (afterCarry (upperP ka) (due ka Q) (writes ka Q m) g)::z'=line ka (S Q) (advance ka Q (m,G,Some g,Some gf)) z'.
Proof.
 intros K H O B (i & j & k & Pay).
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K H O) as [L F].
 assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
 pose proof (lvk2_K ka ltac:(lia)) as D. fold (upperP ka) in D.
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B);subst G.
 split.
 { destruct Pay as (_ & _ & U & J).
   change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
   change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
   change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
 unfold afterCarry. rewrite Y. unfold rs. unfold line. rewrite drop_row by assumption. reflexivity.
Qed.
End Line.
Import lin3e512_turn lin3h16_e512_turn lin3h17_e512_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e257_gate.outR lin3h15_e504_hist.due lin3h15_e505_pay.exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Notation rowReady := (@lin3h18_cycle.rowReady LINE_).
Theorem split_rise ka D G (z':list lev) :
 7<=ka -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 match lastRow ka D G with
 | (m,_,Some g,_) => lvOf (upperP ka) (afterCarry (upperP ka) (due ka (2*D+3)) (writes ka (2*D+3) m) g)::z'
     =line ka (2*(D+2)) (startRow (D+2) (refund ka D)) z'
 | _ => False end /\
 bills ka (2*(D+2)) 3 (line ka (2*(D+2)) (startRow (D+2) (refund ka D)) z') (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) z') /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K H (F & O & B). assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 destruct (regular_gate ka D G K (at_four ka D K6 H3) F) as (_ & h & Pay).
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 rewrite last_shape in O,B. rewrite last_shape.
 destruct (split_tick ka (2*D+3) _ _ _ _ z' K6 H3 O B
   ltac:(exists h,h,3;rewrite far_save;exact Pay)) as (B1 & Up).
 rewrite <-last_shape in Up,B1. rewrite restart_fields in Up,B1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in Up,B1,O1 by lia. replace (S (S D)) with (D+2) in Up,B1,O1 by lia.
 destruct (priced_bills ka (2*(D+2)) 3 _ z' _ z' K6 ltac:(replace (2*(D+2)+3) with (2*D+7) by lia;exact H) O1 B1
   (three_calls ka (D+2) (refund ka D) z')) as (T & O' & B').
 replace (2*(D+2)+3) with (2*D+7) in T,O',B' by lia.
 split;[cbv beta iota;replace (S (S D)) with (D+2) by lia;exact Up|]. split;[exact T|]. split;[exact (refund_rich ka D K H3)|].
 replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
End lin3h81_tick.

Module lin3x03_calls.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h07_free lin3h10_route
 lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3h14_open lin3e255_tick lin3e525_tick lin3h13_zone lin3h15_e505_step
 lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h17_prefix lin3h18_touch lin3h18_cycle lin3h20_cycle lin3h32_touch
 lin3h36_gate lin3h39_touch lin3h40_route.
Local Open Scope nat_scope.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Opaque lin3e227_relay.balanceAt.
Section Visit.
Variables (n:nat) (QM:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<=QM -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=QM -> lin3h05_origin.roomAtO true n Q.
Lemma root_payU (FbN:N) (R:list run) (D:nat) (w:list lev) (x:Z) (c:Q*tape) :
 2<=D -> ka<=8*D+11 -> 2*D+3<=QM -> @rowReady true ka D (rfd (D-2)) ->
 callAmount ka D (rfd (D-2))=x -> freeAtT n FbN R (2*D+3) (rowAt ka D w) c ->
 exists z, lin3h05_origin.freeAtO true n FbN R (2*D+3) z c /\
  lin3e661_stack.repaid 1 up (@due true ka (2*D+3)) z (Pnx up) x w [paidRoot D].
Proof.
 intros D1 HA HW3 Y EA Free.
 pose proof Y as (Ri0 & Or & _).
 assert (SD:ka+7<=@lin3h16_e511_scale.spanT true D) by (change (@lin3h16_e511_scale.spanT true D) with (18+8*D);clear - D1 HA;lia).
 destruct (@lin3h18_call.call_row true ka D _ ltac:(clear - K;lia)
   (Lim (2*D+3) HW3) Ri0 Or) as (h & F1).
 pose proof (lin3h36_gate.full_wide _ _ _ _ _ F1) as W1.
 pose proof (lin3h39_touch.forecast_furtherG _ _ _ (lin3e525_tick.sixGap up) _ _ W1) as C1.
 change (dP (lin3e255_tick.root ka h h 3)) with up in C1.
 rewrite (lin3h32_touch.root_amount ka D (rfd (D-2)) ltac:(clear - K;lia)) in C1.
 pose proof (lin3h40_route.full_route _ _ _ _ _ W1) as R1.
 rewrite EA in C1. clear W1 F1.
 unfold rowAt,lin3h15_e505_step.line in Free. rewrite (@lin3h16_e512_turn.last_shape true) in Free. cbn [lin3h15_e505_step.frame] in Free.
 pose proof (lin3h89_step.pay_one (lin3e255_tick.root ka h h 3) _ _ _ _ w x R1 C1) as Pd.
 clear R1 C1.
 change (dP (lin3e255_tick.root ka h h 3)) with up in Pd.
 rewrite <-lin3h07_all.free_true in Free.
 eexists. exact (conj Free Pd).
Qed.
Theorem root_carryU (FbN:N) (R T B:list run) (D:nat) (w pre post:list lev) (x:Z) (c:Q*tape) :
 2<=D -> ka<=8*D+11 -> 2*D+3<=QM -> @rowReady true ka D (rfd (D-2)) ->
 callAmount ka D (rfd (D-2))=x ->
 lin3e20_zone.runsZ (Pnx up) w R=lin3e20_zone.runsZ (Pnx up) pre B ->
 lin3e672_lean.walks (Pnx up) x pre B post T ->
 freeAtT n FbN R (2*D+3) (rowAt ka D w) c ->
 exists (dst:Q*tape), c -[tm]->+ dst /\ freeAtT n FbN T (S (2*D+3)) (paidRoot D::post) dst.
Proof.
 intros D1 HA HW3 Y EA Sp Wk Free.
 destruct (root_payU FbN R D w x c D1 HA HW3 Y EA Free) as (z & Fr0 & Pd).
 rewrite (@lin3h15_e525_plan.amount_at true) in Pd.
 destruct (lin3h81_walk.walk_paidO true n FbN (2*D+3) 1 _ R c (Pnx up) _ _ _ pre post B T
   ltac:(intros _;change (lin3e368_origin.origin true) with 1;clear;lia)
   (Room (2*D+3) HW3) Fr0 Pd Sp Wk)
   as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr. cbn [app] in Fr. rewrite <-(@lin3h15_e525_plan.amount_at true) in Fr.
 exists dst. exact (conj Run Fr).
Qed.
End Visit.
End lin3x03_calls.

Module lin3x03_quiet.
Import lin3e257_budget lin3e544_head lin3h15_e504_class lin3h15_e525_root Znumtheory Zpow_facts lin3e223_place lin3e512_turn lin3e505_clock
 lin3h15_base lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_depth lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3e34_tr
 lin3e525_tick lin3e259_index lin3h15_e505_clock lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3h18_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e227_relay.balanceAt lin3h15_e505_pay.exitPay due.
Local Transparent lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation rowReady := (@lin3h18_cycle.rowReady LINE_).
Local Notation solid := lin3e544_head.solid.
Fixpoint quietRow ka Q v (t:nat) : fields :=
 match t with 0 => v | S j => quietRow ka (S Q) (@advance LINE_ ka Q v) j end.
Lemma quiet_last ka : forall t Q v, quietRow ka Q v (S t)=@advance LINE_ ka (Q+t) (quietRow ka Q v t).
Proof.
 induction t as [|t IH];intros Q v.
 - cbn [quietRow]. rewrite Nat.add_0_r. reflexivity.
 - change (quietRow ka Q v (S (S t))) with (quietRow ka (S Q) (@advance LINE_ ka Q v) (S t)). rewrite IH.
   replace (S Q+t) with (Q+S t) by lia. reflexivity.
Qed.
Lemma quiet_one ka D G t (z:list lev) : t<3 ->
 call ka (2*(D+2)+t) (quietRow ka (2*(D+2)) (startRow (D+2) G) t) z z.
Proof.
 intro T. destruct t as [|[|[|t]]];[| | |exfalso;lia];rewrite ?Nat.add_0_r;reflexivity.
Qed.
Theorem quiet_bill ka D G (z':list lev) t :
 7<=ka -> ka+7<=spanT D -> t<=3 -> (forall Q,Q<2*(D+2)+t -> rootLimit ka Q) -> rowReady ka D G ->
 let Q:=2*(D+2)+t in let v0:=startRow (D+2) (refund ka D) in let v:=quietRow ka (2*(D+2)) v0 t in
 match lastRow ka D G with
 | (m,_,Some g,_) => lvOf (upperP ka) (afterCarry (upperP ka) (due ka (2*D+3)) (writes ka (2*D+3) m) g)::z'
     =line ka (2*(D+2)) v0 z'
 | _ => False end /\
 bills ka (2*(D+2)) t (line ka (2*(D+2)) v0 z') (line ka Q v z') /\
 ordinary Q v /\ fundsAt ka Q v /\ solid (upperP ka) (writes ka Q (markerAt 2 Q)).
Proof.
 intros K S0 T3 Hl (F & O & B). cbv zeta. assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by (apply Hl;lia).
 destruct (regular_gate ka D G K (at_four ka D K6 H3) F) as (_ & h & Pay).
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 pose proof O as Os. rewrite last_shape in O,B. rewrite last_shape.
 destruct (@lin3h81_tick.split_tick LINE_ ka (2*D+3) _ _ _ _ z' K6 H3 O B
   ltac:(exists h,h,3;rewrite far_save;exact Pay)) as (B1 & Up).
 rewrite <-last_shape in Up,B1. rewrite restart_fields in Up,B1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in Up,B1,O1 by lia. replace (S (S D)) with (D+2) in Up,B1,O1 by lia.
 split;[cbv beta iota;replace (S (S D)) with (D+2) by lia;exact Up|].
 set (v0:=startRow (D+2) (refund ka D)) in *.
 assert (S1:forall Q v,rootLimit ka Q -> ordinary Q v -> solid (upperP ka) (writes ka (S Q) (markerAt 2 (S Q)))).
 { intros Q [[[m5 G5] a5] b5] H O2.
   apply (lin3h90_tick.solid_less ka (S Q) (S m5));[|exact (lin3h90_tick.next_solid ka Q m5 G5 a5 b5 K6 H O2)].
   pose proof (proj2 O2) as X. change (m5=markerAt 2 Q) in X. rewrite X. unfold markerAt.
   pose proof (Nat.Div0.div_le_mono (S Q+1) (Q+1+2) 2 ltac:(lia)).
   replace (Q+1+2) with (1*2+(Q+1)) in * by lia. rewrite Nat.div_add_l in * by lia. lia. }
 assert (G0:forall t,t<=3 -> (forall Q,Q<2*(D+2)+t -> rootLimit ka Q) ->
   bills ka (2*(D+2)) t (line ka (2*(D+2)) v0 z') (line ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t) z') /\
   ordinary (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t) /\ fundsAt ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t)).
 { clear t T3 Hl. induction t as [|t IH];intros T3 Hl.
   - rewrite Nat.add_0_r. exact (conj eq_refl (conj O1 B1)).
   - destruct (IH ltac:(lia) (fun Q HQ=>Hl Q ltac:(lia))) as (A1 & A2 & A3).
     destruct (lin3h90_tick.last_tick ka (2*(D+2)+t) _ z' z' K6 (Hl (2*(D+2)+t) ltac:(lia)) A2 A3
       (quiet_one ka D (refund ka D) t z' ltac:(lia))) as (C1 & C2 & C3).
     rewrite quiet_last. replace (2*(D+2)+S t) with (S (2*(D+2)+t)) by lia.
     split;[|exact (conj C1 C2)].
     revert A1 C3. generalize (line ka (2*(D+2)) v0 z'). generalize (line ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t) z').
     generalize (line ka (S (2*(D+2)+t)) (@advance LINE_ ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t)) z').
     clear. generalize (2*(D+2)). revert t. induction t as [|t IH];intros Q x y z A (w & R & E).
     + change (z=y) in A. change (w=x) in E. rewrite Nat.add_0_r in R. exists w. rewrite A. exact (conj R E).
     + cbn [bills] in A. destruct A as (u & R1 & A). exists u. split;[exact R1|].
       apply (IH (S Q) x y u A). replace (S Q+t) with (Q+S t) by lia. exists w. exact (conj R E). }
 destruct (G0 t T3 Hl) as (A1 & A2 & A3).
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|].
 destruct t as [|t].
 - rewrite Nat.add_0_r. replace (2*(D+2)) with (S (2*D+3)) by lia. exact (S1 _ _ H3 Os).
 - replace (2*(D+2)+S t) with (S (2*(D+2)+t)) by lia.
   destruct (G0 t ltac:(lia) (fun Q HQ=>Hl Q ltac:(lia))) as (_ & B2 & _).
   exact (S1 _ _ (Hl (2*(D+2)+t) ltac:(lia)) B2).
Qed.
End Line.
End lin3x03_quiet.

Module lin3x03_root.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h07_free lin3h10_route lin3e512_turn
 lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3h14_open lin3e505_clock lin3e525_tick lin3h13_zone lin3h15_base
 lin3h15_e505_step lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h17_prefix lin3h18_touch lin3h18_cycle.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque lin3e227_relay.balanceAt.
Definition atRefusalV (n CR:nat) (v0:lin3e257_budget.fields) (FbN:N) (ws:list lin3f27_fold.rowD) (X:list run) (c:Q*tape) : Prop :=
 let d0:=lin3e257_measured.lowD (level n) 3 in let r0:=@lin3h15_e504_hist.due true (level n) 0 in let QL:=lastTurnL (level n) in
 exists (T:list run) (post:list lev),
  freeAtT n FbN T QL post c /\ lin3e664_solid.intact d0 r0 QL (wideMarker d0 r0 (QL-1)) /\
  runsZ (dP d0) post T=lin3e20_zone.trailRuns (lin3e594_prefix.passGaps d0 r0 QL (wideMarker d0 r0 (QL-1)))
   (rearAfter d0 r0 CR (markerAt 2 CR) (QL-CR) (slotRuns (dP d0) v0 (rowsRuns ws X))).
Section Root.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Local Notation DL := (2*m+4).
Variable t0 : nat.
Hypothesis T0 : t0<=3.
Hypothesis HD : ka<=16*m+43.
Local Notation CR := (2*(DL+2)+t0).
Local Notation rootRow := (@lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) t0).
Local Notation mR := (markerAt 2 CR).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<CR -> lin3h05_origin.roomAtO true n Q.
Lemma lim_call : forall Q, Q<=2*DL+3 -> @rootLimit true ka Q.
Proof. intros Q H. apply Lim. clear - H. lia. Qed.
Lemma room_call : forall Q, Q<=2*DL+3 -> lin3h05_origin.roomAtO true n Q.
Proof. intros Q H. apply Room. clear - H. lia. Qed.
Definition rootAtC (FbN:N) (T:list run) (post:list lev) (c:Q*tape) : Prop :=
  freeAtT n FbN T CR (@lin3h15_e505_step.line true ka CR rootRow post) c /\
  lin3e505_clock.ordinary CR rootRow /\ @lin3h15_e505_step.fundsAt true ka CR rootRow /\
  lin3e544_head.solid up (@lin3h15_e504_class.writes true ka CR mR).
Theorem root_quietC (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 @rowReady true ka DL (rfd (DL-2)) ->
 freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c ->
 exists dst, c -[tm]->* dst /\ rootAtC FbN T post dst.
Proof.
 intros Y Fr.
 assert (SD:ka+7<=@lin3h16_e511_scale.spanT true DL) by (change (@lin3h16_e511_scale.spanT true DL) with (18+8*DL);clear - HD;lia).
 destruct (@lin3x03_quiet.quiet_bill true ka DL _ post t0
   ltac:(clear - K;lia) SD T0 Lim Y) as (Up & Bl & O3 & B3 & So).
 rewrite (@lin3h16_e512_turn.last_shape true) in Up. cbv beta iota in Up.
 match type of Up with _ = ?z1 =>
   assert (Fr2:freeAtT n FbN T (2*(DL+2)) z1 c) end.
 { rewrite <-Up. replace (2*(DL+2)) with (S (2*DL+3)) by (clear;lia). exact Fr. }
 clear Fr Up.
 destruct (Nat.eq_dec t0 0) as [E0|E0].
 { revert Bl O3 B3 So. unfold rootAtC. rewrite E0. intros Bl O3 B3 So. exists c. split;[constructor|].
   split;[|exact (conj O3 (conj B3 So))].
   replace (2*(DL+2)+0) with (2*(DL+2)) by (clear;lia). exact Fr2. }
 pose proof (lin3h17_prefix.bills_testsF ka t0 (2*(DL+2)) _ _ true 0 0 Bl) as T1.
 pose proof (lin3h13_zone.tests_route _ _ _ _ _ _ _ _ _ _ _ _ T1) as T2. clear T1 Bl.
 rewrite <-lin3h07_all.free_true in Fr2.
 destruct (lin3h07_free.free_actionsF true n FbN T (fun J=>lineT ka J) (2*(DL+2)) t0 true 0 _ true _ c (lin3h10_route.lineT_point n)
   ltac:(change (lin3e368_origin.origin true) with 1;clear;lia) (Room (2*(DL+2)+t0-1) ltac:(clear - E0;lia))
   (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0 T2) Fr2) as (dst2 & Run2 & Far2).
 rewrite lin3h07_all.free_true in Far2.
 exists dst2. split;[exact Run2|]. split;[|exact (conj O3 (conj B3 So))]. exact Far2.
Qed.
Theorem last_callC d2 r2 (FbN:N) (T:list run) (post:list lev) (c:Q*tape) (sc:nat) (B:list run) :
 dP d2=Pnx up -> lin3e664_prefix.viable d2 r2 -> lin3e318_three.rapid d2 -> lin3e695_drop.linedUp d2 ->
 lin3e716_iter.canKeep d2 r2 m sc ->
 callAmount ka DL (rfd (DL-2))=lin3e570_row.rowIn d2 r2 m ->
 lin3i36_line.callV n FbN T m post c -> kept d2 r2 m sc T post B ->
 exists T' post' dst, c -[tm]->+ dst /\ freeAtT n FbN T' (S (2*DL+3)) (paidRoot DL::post') dst /\
  @rowReady true ka DL (rfd (DL-2)) /\
  kept d2 r2 (S m) (wideMarker d2 r2 m) T' post' (lin3e716_rear.putRear d2 r2 m sc B).
Proof.
 intros HP V Rap Li (M & J & F & Dg & P) EA [Far Y] Old.
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap Li P Old M J F Dg) as (Yw & pre & T1 & post1 & Eq & Act & End).
 rewrite HP in Eq,Act.
 destruct (lin3x03_calls.root_carryU n (2*DL+3) K lim_call room_call FbN T T1 Yw DL post pre post1 _ c ltac:(clear;lia) ltac:(clear - HD;lia) ltac:(clear;lia)
   Y EA Eq Act Far) as (dst & Run & Fr).
 exists T1,post1,dst. exact (conj Run (conj Fr (conj Y End))).
Qed.
End Root.
End lin3x03_root.

Module lin3x24_calls.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h07_free lin3h10_route
 lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3h14_open lin3e255_tick lin3e525_tick lin3h13_zone lin3h15_e505_step
 lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h17_prefix lin3h18_touch lin3h18_cycle lin3h20_cycle lin3h32_touch lin3h36_gate
 lin3h39_touch lin3h40_route.
Local Open Scope nat_scope.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Opaque lin3e227_relay.balanceAt.
Section VisitV.
Variables (n:nat) (QM:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<=QM -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=QM -> lin3h05_origin.roomAtO true n Q.
Lemma root_payU (FbN:N) (R:list run) (D:nat) (w:list lev) (x:Z) (c:Q*tape) :
 2<=D -> 2*D+3<=QM -> @rowReady true ka D (rfd (D-2)) ->
 callAmount ka D (rfd (D-2))=x -> freeAtT n FbN R (2*D+3) (rowAt ka D w) c ->
 exists z, lin3h05_origin.freeAtO true n FbN R (2*D+3) z c /\
  lin3e661_stack.repaid 1 up (@due true ka (2*D+3)) z (Pnx up) x w [paidRoot D].
Proof.
 intros D1 HW3 Y EA Free.
 pose proof Y as (Ri0 & Or & _).
  destruct (@lin3h18_call.call_row true ka D _ ltac:(clear - K;lia)
   (Lim (2*D+3) HW3) Ri0 Or) as (h & F1).
 pose proof (lin3h36_gate.full_wide _ _ _ _ _ F1) as W1.
 pose proof (lin3h39_touch.forecast_furtherG _ _ _ (lin3e525_tick.sixGap up) _ _ W1) as C1.
 change (dP (lin3e255_tick.root ka h h 3)) with up in C1.
 rewrite (lin3h32_touch.root_amount ka D (rfd (D-2)) ltac:(clear - K;lia)) in C1.
 pose proof (lin3h40_route.full_route _ _ _ _ _ W1) as R1.
 rewrite EA in C1. clear W1 F1.
 unfold rowAt,lin3h15_e505_step.line in Free. rewrite (@lin3h16_e512_turn.last_shape true) in Free. cbn [lin3h15_e505_step.frame] in Free.
 pose proof (lin3h89_step.pay_one (lin3e255_tick.root ka h h 3) _ _ _ _ w x R1 C1) as Pd.
 clear R1 C1.
 change (dP (lin3e255_tick.root ka h h 3)) with up in Pd.
 rewrite <-lin3h07_all.free_true in Free.
 eexists. exact (conj Free Pd).
Qed.
Theorem root_carryU (FbN:N) (R T B:list run) (D:nat) (w pre post:list lev) (x:Z) (c:Q*tape) :
 2<=D -> 2*D+3<=QM -> @rowReady true ka D (rfd (D-2)) ->
 callAmount ka D (rfd (D-2))=x ->
 lin3e20_zone.runsZ (Pnx up) w R=lin3e20_zone.runsZ (Pnx up) pre B ->
 lin3e672_lean.walks (Pnx up) x pre B post T ->
 freeAtT n FbN R (2*D+3) (rowAt ka D w) c ->
 exists (dst:Q*tape), c -[tm]->+ dst /\ freeAtT n FbN T (S (2*D+3)) (paidRoot D::post) dst.
Proof.
 intros D1 HW3 Y EA Sp Wk Free.
 destruct (root_payU FbN R D w x c D1 HW3 Y EA Free) as (z & Fr0 & Pd).
 rewrite (@lin3h15_e525_plan.amount_at true) in Pd.
 destruct (lin3h81_walk.walk_paidO true n FbN (2*D+3) 1 _ R c (Pnx up) _ _ _ pre post B T
   ltac:(intros _;change (lin3e368_origin.origin true) with 1;clear;lia)
   (Room (2*D+3) HW3) Fr0 Pd Sp Wk)
   as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr. cbn [app] in Fr. rewrite <-(@lin3h15_e525_plan.amount_at true) in Fr.
 exists dst. exact (conj Run Fr).
Qed.
Theorem root_billsU (FbN:N) (T:list run) (D:nat) (post:list lev) (c:Q*tape) :
 2<=D -> 2*D+7<=QM -> @rowReady true ka D (rfd (D-2)) ->
 freeAtT n FbN T (S (2*D+3)) (paidRoot D::post) c ->
 exists (dst:Q*tape), c -[tm]->* dst /\ freeAtT n FbN T (2*(D+2)+3) (rowAt ka (D+2) post) dst /\
  @rowReady true ka (D+2) (rfd D).
Proof.
 intros D1 HW Y Fr.
  destruct (@lin3h81_tick.split_rise true ka D _ post
   ltac:(clear - K;lia) (Lim (2*D+7) HW) Y) as (Up & Bl & Y').
 rewrite (@lin3h16_e512_turn.last_shape true) in Up. cbv beta iota in Up.
 match type of Up with _ = ?z1 =>
   assert (Fr2:freeAtT n FbN T (2*(D+2)) z1 c) end.
 { rewrite <-Up. replace (2*(D+2)) with (S (2*D+3)) by (clear;lia). exact Fr. }
 clear Fr Up.
 pose proof (lin3h17_prefix.bills_testsF ka 3 (2*(D+2)) _ _ true 0 0 Bl) as T1.
 pose proof (lin3h13_zone.tests_route _ _ _ _ _ _ _ _ _ _ _ _ T1) as T2. clear T1 Bl.
 rewrite <-lin3h07_all.free_true in Fr2.
 destruct (lin3h07_free.free_actionsF true n FbN T (fun J=>lineT ka J) (2*(D+2)) 3 true 0 _ true _ c (lin3h10_route.lineT_point n)
   ltac:(change (lin3e368_origin.origin true) with 1;clear;lia) (Room (2*(D+2)+3-1) ltac:(clear - HW;lia))
   (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0 T2) Fr2) as (dst2 & Run2 & Far2).
 rewrite lin3h07_all.free_true in Far2.
 exists dst2. split;[exact Run2|]. split;[|exact Y'].
 unfold rowAt. replace (D+2-2) with D by (clear;lia).
 replace (2*(D+2)+3) with (2*D+7) by (clear;lia). replace (2*(D+2)+3) with (2*D+7) in Far2 by (clear;lia). exact Far2.
Qed.
Lemma call_flexibleV (FbN:N) : lin3e666_tail.flexible (Pnx up) (lin3i36_line.callV n FbN).
Proof. intros R j z c T w H E. exact (lin3i36_line.call_flexible n FbN _ _ _ _ _ _ H E). Qed.
Theorem call_walkingV (FbN:N) (M:nat) : 4*M+11<=QM ->
 lin3e674_clock.walkingVisits (Pnx up) (lin3i36_line.callG n) M (lin3i36_line.callV n FbN).
Proof.
 intros HM R j t c v Tail Hj [Far Y] Wk.
 destruct (root_carryU FbN R Tail R (2*j+4) t t v ((lin3i36_line.callG n) j) c ltac:(clear;lia) ltac:(clear - HM Hj;lia)
   Y eq_refl eq_refl Wk Far) as (mid & Run & Fr).
 destruct (root_billsU FbN Tail (2*j+4) v mid ltac:(clear;lia) ltac:(clear - HM Hj;lia) Y Fr)
   as (dst & Run2 & Far2 & Y2).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run Run2)|].
 unfold lin3i36_line.callV. replace (2*S j+4) with (2*j+4+2) by (clear;lia).
 replace (2*j+4+2-2) with (2*j+4) by (clear;lia). exact (conj Far2 Y2).
Qed.
Theorem call_visitsV (FbN:N) (M:nat) : 4*M+11<=QM ->
 lin3i36_visit.visitsV (Pnx up) (lin3i36_line.callG n) M (lin3i36_line.callV n FbN).
Proof. intro HM. exact (lin3i36_visit.walking_visits _ _ _ _ (call_flexibleV FbN) (call_walkingV FbN M HM)). Qed.
End VisitV.
End lin3x24_calls.

Module lin3v20_room.
Import lin3e221_loop lin3e27_geo lin3e137_cnt lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3h94_tail lin3h94_fold
 lin3h05_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3f01_enter.trailIndex lin3e699_pin.measured.
Lemma pow_T r : exists t:Z, 256^Z.of_nat (S r)=255*(256*t+1)+1.
Proof.
 induction r as [|r [t E]].
 - exists 0. reflexivity.
 - exists (256*t+1). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite E. ring.
Qed.
Lemma pow_lin x : 262144*(1+Z.of_nat x)<=4^Z.of_nat (9+x).
Proof.
 induction x as [|x IH].
 - reflexivity.
 - replace (Z.of_nat (9+S x)) with (Z.succ (Z.of_nat (9+x))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma kl_even n : (level n mod 4=1)%nat -> Nat.even (S n)=true /\ Nat.even (lin3e137_cnt.kL (S n))=true.
Proof.
 intro H. assert (EL:level n=(n+4)%nat) by (unfold level;lia). rewrite EL in H.
 pose proof (Nat.div_mod (n+4) 4 ltac:(lia)) as D. rewrite H in D.
 set (r:=((n+4)/4)%nat) in *. clearbody r.
 assert (N:n=(4*(r-1)+1)%nat) by lia. assert (R:(1<=r)%nat) by lia. clear D H EL.
 set (s:=(r-1)%nat) in *. assert (Es:S n=(2*(2*s+1))%nat) by lia.
 assert (Ev:Nat.even (S n)=true) by (apply Nat.even_spec;exists (2*s+1)%nat;exact Es).
 split;[exact Ev|].
 pose proof (lin3e137_cnt.kL_closed (S n)) as C. rewrite Ev in C.
 replace (Z.of_nat (S n+2)) with (4*Z.of_nat (S s)) in C by lia.
 rewrite Z.pow_mul_r in C by lia. change (4^4) with 256 in C.
 destruct (pow_T s) as [t T]. rewrite T in C.
 revert C. generalize (lin3e137_cnt.kL (S n)). intros k C.
 destruct (Nat.even k) eqn:E;[reflexivity|exfalso].
 assert (O:Nat.odd k=true) by (unfold Nat.odd;rewrite E;reflexivity).
 apply Nat.odd_spec in O. destruct O as [x Ox]. clear E T Ev. lia.
Qed.
Lemma left_irr n : (level n mod 4=1)%nat -> Nat.even (S n)=true /\ lin3h94_tail.leftCountO true (S n)=1%nat.
Proof.
 intro H. destruct (kl_even n H) as (A & B). split;[exact A|]. exact (lin3h94_fold.left_line (S n) A B).
Qed.
Lemma lam_eight : 2^287<=lam2^8.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma last_small k : (3<=k)%nat -> 287*Z.of_nat (lin3h92_meter.lastTurnL k)<=8*lin3e83_law.pK k.
Proof.
 intro K.
 destruct (lin3e653_find.boundary_spec (lin3h92_meter.turnsOKL k) (P0K k)) as (_ & _ & B).
 fold (lin3h92_meter.lastTurnL k) in B.
 assert (P0:0<=lin3e83_law.pK k) by (unfold lin3e83_law.pK;lia).
 destruct (lin3h92_meter.lastTurnL k) as [|q];[lia|].
 pose proof (B q ltac:(lia)) as Ok. unfold lin3h92_meter.turnsOKL in Ok. apply Z.ltb_lt in Ok.
 unfold lin3h92_meter.chargeL,lin3h92_meter.measuredL in Ok.
 pose proof (lin3e92_inv.Yq_pos k K 17 4 ltac:(lia) ltac:(unfold expOK;lia)) as Y.
 revert Ok Y P0. generalize (lin3e83_law.pK k),(Yq k 17 4). intros p y Ok Y P0.
 set (Q:=Z.of_nat (S q)). assert (Q0:0<=Q) by (unfold Q;lia).
 assert (L0:0<lam2) by reflexivity.
 assert (Lq:lam2^Q<2^p).
 { replace (Z.of_nat (q+2)) with (Q+1) in Ok by (unfold Q;lia).
   rewrite Z.pow_add_r,Z.pow_1_r in Ok by lia.
   pose proof (Z.pow_pos_nonneg lam2 Q L0 Q0) as Pp. revert Ok Pp. generalize (lam2^Q),(2^p). intros a b Ok Pp.
   assert (a*1<=160*1021*256*1021*(y*(a*lam2))).
   { replace (160*1021*256*1021*(y*(a*lam2))) with (a*(160*1021*256*1021*y*lam2)) by ring.
     apply Z.mul_le_mono_nonneg_l;[lia|]. change lam2 with 68317413376. lia. }
   lia. }
 assert (A:(2^287)^Q<=(lam2^8)^Q) by (apply Z.pow_le_mono_l;split;[apply Z.pow_nonneg;lia|exact lam_eight]).
 assert (Bq:(lam2^Q)^8<(2^p)^8).
 { apply Z.pow_lt_mono_l;[(clear;lia)|]. split;[apply Z.pow_nonneg;lia|exact Lq]. }
 rewrite <-!Z.pow_mul_r in A,Bq by (clear - P0 Q Q0;lia). rewrite (Z.mul_comm Q 8) in Bq.
 assert (C:2^(287*Q)<2^(p*8)) by lia.
 apply (Z.pow_lt_mono_r_iff 2) in C;lia.
Qed.
Theorem line_room n : (level n mod 4=1)%nat -> (9<=level n)%nat ->
 let QL:=lin3h92_meter.lastTurnL (level n) in
 (8*QL+60<=lin3e137_cnt.kL (S n))%nat /\ (32*QL+200+4*level n<=P0K (level n))%nat.
Proof.
 intros H K QL.
 destruct (kl_even n H) as (Ev & _).
 pose proof (last_small (level n) ltac:(lia)) as Sm. fold QL in Sm.
 pose proof (lin3i31_line.pk_closed (level n) ltac:(lia)) as P.
 pose proof (lin3e137_cnt.kL_closed (S n)) as C. rewrite Ev in C.
 assert (EL:level n=(n+4)%nat) by (unfold level;(clear;lia)).
 pose proof (pow_lin (n-5)) as W.
 replace (Z.of_nat (9+(n-5))) with (Z.of_nat (level n)) in W by lia.
 replace (Z.of_nat (level n)) with (Z.succ (Z.of_nat (S n+2))) in P,W by lia.
 rewrite Z.pow_succ_r in P,W by lia.
 unfold lin3e83_law.pK in Sm,P.
 revert Sm P C W. generalize (4^Z.of_nat (S n+2)),(P0K (level n)),(lin3e137_cnt.kL (S n)),QL.
 intros w p k q Sm P C W. rewrite EL. clear - Sm P C W K EL. lia.
Qed.
Local Open Scope nat_scope.
Theorem stop_room n : level n mod 4=1 -> 9<=level n ->
 let ka:=level n in let QL:=lin3h92_meter.lastTurnL ka in let kk:=pairsO true QL in let hh:=S (S (S kk)) in
 Nat.even (S n)=true /\ leftCountO true (S n)=1 /\
 2*pairsO true (S QL)<=cntA (S n) true /\ 2*kk+12<=cntA (S n) true /\
 fitsK ka (pairBase ka true kk+10) /\ 4<=turnsLeftO true (S n) hh /\ 4<=turnsLeftO true (S n) kk /\
 4<=turnsLeftO true (S n) (S kk).
Proof.
 intros H K ka QL kk hh.
 destruct (left_irr n H) as (Ev & Lc). destruct (line_room n H K) as (R1 & R2). fold ka QL in R1,R2.
 assert (Cn:cntA (S n) true=lin3e137_cnt.kL (S n)-1) by (unfold cntA;rewrite Ev;reflexivity).
 assert (Ek:kk=16+4*QL) by (unfold kk,pairsO;cbn [origin];lia).
 split;[exact Ev|]. split;[exact Lc|].
 split;[exact (lin3h92_meter.count_gen true n QL ltac:(lia))|].
 split;[lia|]. split.
 - unfold fitsK,PbK,pairBase,firstIndex,i0K. cbn [origin].
   pose proof (Nat.Div0.mul_div_le ka 2). revert H0. generalize (ka/2). intros h H0. lia.
 - split.
   + destruct (turns_specO true (S n) hh ltac:(unfold hh;lia)) as (_ & E). rewrite Lc in E. unfold hh in *. lia.
   + split.
     * destruct (turns_specO true (S n) kk ltac:(lia)) as (_ & E). rewrite Lc in E. lia.
     * destruct (turns_specO true (S n) (S kk) ltac:(lia)) as (_ & E). rewrite Lc in E. lia.
Qed.
End lin3v20_room.

Module lin3x07_site.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e35_kap lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h15_e504_hist
 lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque lin3e227_relay.balanceAt.
Section V.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Definition passF (M:N->Z) (fr0:lin3f27_link.front) (qe:nat) : Prop :=
 forall (FbN:N) (Rr:list run) (c:Q*tape),
  lin3i39_tail.beforeShiftO true n FbN QL (den Rr 0inf) c ->
  exists (dst:Q*tape) c',c -[tm]->+ dst /\ (c'=3 \/ (fr0=lin3f27_link.F1 /\ c'=5)) /\
   lin3x03_tape.enteredF (M FbN) (S n) fr0 (qe+lin3x03_tape.slack fr0) c' Rr dst.
End V.
Definition rootDatesV n C : Prop :=
 (forall Q, Q<C -> @rootLimit true (level n) Q) /\ ~ @rootLimit true (level n) C /\
 lin3h68_root.rootFirstL true (level n) C /\ C<lastTurnL (level n).
End lin3x07_site.

Module lin3x07_short.
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Section Short.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition qeShort : nat := 3*PK ka+10+u2*(PK ka+3)+dd.
End Short.
End lin3x07_short.

Module lin3x08_tick.
Import lin3e223_place lin3e41_tow lin3e570_row lin3e257_budget lin3e42_fast lin3e257_measured lin3e9_unit lin3e103_asc lin3e323_land lin3e594_prefix
 lin3e664_solid lin3e669_align lin3e544_head lin3e525_tick lin3e577_tick lin3e8_arith lin3e34_tr lin3e672_lean lin3e15_ucls lin3e9_inv lin3e11_inv
 lin3e530_ledger lin3e259_index lin3e573_order lin3e288_reserve lin3e772_bounds lin3v12_slot.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT
 lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e642_pay.visits_left
 lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX
 lin3e653_start.horizonY rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg KR AP afterLean behindLean lin3e675_turn.canTurn
 lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation firstOverL := lin3h68_root.firstOverL.
Lemma bottom_landL (b:lin3h15_base.Line) k C Q i :
 let d:=lowD k 3 in let r:=dueL b k 0 in
 7<=k -> firstOverL b k C -> C<=Q -> i<=markerAt 2 Q ->
 (dlo d<=valueAt d r Q i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r Q i)).
Proof.
 intros d r K F L J B.
 pose proof (lin3h70_root.bottom_ageL b k C K F). pose proof (Nat.Div0.mul_div_le (Q+1) 2).
 unfold markerAt in J. destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 unfold d,r. rewrite lin3h70_root.bottom_priceL by lia.
 exact (proj2 (@lin3h15_e504_class.marker_class b k (S Q) i ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Lemma goes_walk P r z w R : goesUp P r z w -> walks P r z R w R.
Proof. intros H X G s n S0 E B. exact (lin3e103_asc.ascR_WR P s n G z (Z.to_N X) w (H X s n G S0 E B) R). Qed.
End lin3x08_tick.

Module lin3x75_tail.
Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3h05_origin lin3h07_shift lin3e223_cycle lin3e221_loop lin3e223_place lin3e224_rear
 lin3e227_relay lin3h94_tail lin3e704_size lin3e704_hidden lin3e703_open lin3e703_balance lin3f01_enter lin3e221_blocks lin3e137_cnt lin3e83_law
 lin3e224_class lin3e308_test lin3e92_inv lin3e92_crossz lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3v09_head lin3i39_tail
 lin3x75_room.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Theorem tail_oneO_any o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka j d ->
 beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists s m dst,c -[tm]->* dst /\
  gates ka (indexO o Q+8) (S (S (countO o Q))) /\
  carryData ka (indexO o Q+8) (S (S (countO o Q))) s m /\
  tailAtO o n (Lres (S n) Fb) k a d (bigToken s m-2)%N Rr dst.
Proof.
 intros ka k j d a i L Count F Bad (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ a<=pairBase ka o k+10 /\ indexO o Q+8+6=i /\ 1<=d).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - H K L Og ka;lia. }
 destruct Facts as (A4 & X & Ei & Ea & Eb & D1).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 set (g:=(bigToken s x-2)%N).
 set (l:=Lres (S n) Fb).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C))). }
 assert (V1:valOKh ka i (d+1)).
 { replace (d+1) with (2+(d-1)) by lia. rewrite <-Ei in V. apply V. clear - A4 D1 a d i;lia. }
 assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct A as (_ & _ & _ & (En & _)). rewrite Eb in En.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d,twoExtra;lia))). }
 pose proof (hidden_trail ka _ a d g Rr
    (restAt ka o (cntA (S n) o) k l) Bs a0 R0
    K F ltac:(lia) D1) as Start.
 cbv zeta in Start. fold i in Start. specialize (Start V1 Cap G Ge Gap).
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ei;apply V;lia|exact Ex|rewrite Ei;exact Bad]. }
 assert (N:2*k+4<=cntA (S n) o) by lia.
 assert (Fits:exactRoom ka i d g).
 { apply (room_token ka i d g K D1 Ex Price).
   pose proof (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C)) as Bt.
   unfold g. rewrite N2Z.inj_sub by (unfold bigToken;(clear - A4 a;lia)). change (Z.of_N 2) with 2%Z. lia. }
 assert (Ec:freeLeftO o n Fb Q=
   ls (restAt ka o (cntA (S n) o) k l) (btoks (blocks ka i d))).
 { unfold freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L). cbv zeta. rewrite Eb.
   replace (S (S (S (S (countO o Q))))) with d by (unfold d,twoExtra;lia). reflexivity. }
 rewrite Ec.
 destruct (finish_crossO_room o n l k a d g Rr _ A4 D1 X N Ex Price Fits Pay Start) as (dst & Run & End).
 exists s,x,dst. exact (conj Run (conj A (conj C End))).
Qed.
End lin3x75_tail.

Module lin3i44_route.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e221_blocks lin3e368_origin lin3e36_res lin3e36_resK lin3e83_law lin3e35_kap
 lin3e227_relay lin3h05_origin lin3h94_tail lin3e223_cycle lin3i03_fold lin3i03_lead lin3i44_pass.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem met_tail_entered o n Fb Q Rr c :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka j d -> (4*2^pK ka<=3840*Yq ka i (2+d))%Z ->
 4<=u ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst q c',c -[tm]->+ dst /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ (c'=3 \/ (b=true /\ c'=5)) /\
  enteredM (lin3e395_band.initial_width m Fb) m b q c' Rr dst.
Proof.
 intros ka m k j d a u i b Ev Lc L Count F Bad Full U4 H.
 pose proof H as (Gt0 & _).
 destruct (lin3x75_tail.tail_oneO_any o n Fb Q Rr c L Count F Bad H) as (s & x & mid & Run1 & Gt & Cd & Tl).
 fold ka k d a in Tl.
 assert (Facts:firstIndex o k=i0K ka+a /\ 2*k+4<=cntA m o).
 { destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
   pose proof L as L'. apply correct_dateO in L'.
   unfold a,trailIndexO,pairBase,firstIndex,k,pairsO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - Count H0 L' Nk k ka m;lia. }
 destruct Facts as (X & N).
 destruct (met_final_foldO o n Fb k a d _ Rr mid Ev Lc X N Tl) as (mid2 & Run2 & Fo).
 destruct (met_pass_frontO o n Fb k a d _ Rr mid2 Ev Lc Fo) as (mid3 & Run3 & Fr).
 destruct (met_pass_one _ o n Fb Q s x Rr mid3 Ev Lc L Count Gt Cd Bad Full U4 Fr) as (dst & q & c' & Run4 & Sz & Rc & En).
 exists dst,q,c'. split;[|exact (conj Sz (conj Rc En))].
 exact (evstep_progress_trans _ _ _ _ Run1 (progress_evstep_trans _ _ _ _ Run2 (evstep_trans _ _ _ _ Run3 Run4))).
Qed.
End lin3i44_route.

Module lin3xb1_scan.
Import lin3e41_tow lin3e570_row lin3e257_measured lin3e9_unit lin3e323_land lin3e594_prefix lin3e664_solid lin3e669_align lin3e544_head lin3e525_tick
 lin3e8_arith lin3e34_tr lin3e15_ucls lin3e9_inv lin3e11_inv lin3e530_ledger lin3e259_index lin3e573_order.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow
 lin3e653_start.horizonX lin3e653_start.horizonY rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate
 lin3e502_date.first_date lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg KR AP
 lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e675_turn.canTurn lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Notation bottom_landL := lin3x08_tick.bottom_landL.
Definition mergePriceL (b:lin3h15_base.Line) k C :=
 let d:=lowD k 3 in let x:=valueAt d (dueL b k 0) C (markerAt 2 C) in
 C mod 2=1 /\ lin3v12_mid.mergesAt d x /\ (x<=AP (dP d))%Z.
Lemma mid_scanL b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> firstOverL b k C -> mergePriceL b k C ->
 lin3v12_mid.midScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F (Odd & Mg & XA0).
 destruct (lin3h70_root.bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (lin3h70_root.bottom_ageL b k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact XA0.
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) XA). }
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. exact (Old i ltac:(lia)). }
 assert (Sol:intact d r C m).
 { unfold intact,solid. eapply Forall_impl;[|exact B]. intros v Hv. exact (Gap v Hv). }
 destruct (solid_record d r C m D Sol (proj1 MC)) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x).
 { unfold lastPaid. rewrite NL,trR_last. exact Last. }
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
   replace (S C-1) with C by lia. reflexivity. }
 assert (Ne:newL P a rs<>[]).
 { rewrite NL. intro Z0. pose proof (trR_length (KR P) (List.map gz (passGaps d r C m)) a) as Len.
   rewrite Z0 in Len. discriminate. }
 assert (T:Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (newL P a rs)).
 { rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split.
   - rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
     replace (S C-1) with C by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     split;[exact (Now i ltac:(lia))|].
     exact (bottom_landL b k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_landL b k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP. split;[|split;[exact Mg|]].
   + pose proof (Now m (le_n _)) as Xm. pose proof (proj1 V) as (_ & _ & _ & LO & _). fold x in Xm. lia.
   + unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
End lin3xb1_scan.
