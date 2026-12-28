(* 31 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import d0_to_e18_cycle e0_to_e0_fastphi e110_to_e766_turn e112_to_e216_room e121_to_e202_path e136_to_e608_balance e137_to_e293_walk
 e197_to_e356_size e201_to_e203_parent e206_to_e482_bill e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room
 e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e407_to_e490_ten e445_to_i49_final e494_to_h10_route e495_to_e498_short
 e508_to_e510_size e516_to_e581_gate e53_to_e231_rear e540_to_e559_prefix e558_to_e583_call e560_to_e565_chain e595_to_e595_mass e595_to_e595_range
 e742_to_e742_ceiling e83_to_e105_model e89_to_e493_accept h17_to_x17_mark.
From L3 Require lin3h14_open.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3ex6u_c_h50_bridge.
Import lin3e583_link lin3e573_order lin3e573_land lin3e562_fields Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e537_cross lin3e34_tr lin3e27_geo
 lin3h22_general lin3h32_line lin3e229_hit lin3e582_route lin3e583_four lin3e583_block lin3e570_row lin3e570_slots lin3e530_ledger lin3e566_core
 lin3h50_bridge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Bridge.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis R : lin3x17_row.rowRect e W x U K.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Local Notation r := (x 0%nat).
Lemma base_mass : vL l kp r=W.
Proof.
 destruct R as (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0%nat ltac:(lia)) as A.
 unfold massG in A. change (l^Z.of_nat 0) with 1 in A. lia.
Qed.
Theorem rect_input u : (u<=U)%nat -> x u=rowIn e r u.
Proof.
 intro H. destruct R as (_ & _ & _ & Hl & _ & Hin & _).
 apply (vL_inj l kp);[lia|]. unfold rowIn. rewrite vL_input,base_mass. exact (Hin u H).
Qed.
Lemma input_mass u : massG e W (l^Z.of_nat u) (rowIn e r u).
Proof. unfold massG,rowIn. rewrite vL_input,base_mass. reflexivity. Qed.
Lemma tag_mass Q : forall j, (j<=Q)%nat -> massG e W (cfL l Q j) (tagged l kp r (S Q) j).
Proof.
 destruct R as (_ & _ & _ & Hl & _).
 induction Q as [|Q IH];intros j J.
 - replace j with 0%nat by lia. rewrite first_tagged by lia. rewrite cf_zero. apply input_mass.
 - induction j as [|j IHj].
   + rewrite first_tagged by lia. rewrite cf_zero. apply input_mass.
   + rewrite advance_tagged by lia. rewrite cf_next by lia.
     apply mass_mixG;[apply IHj|apply IH];lia.
Qed.
Lemma tag_pass Q j : tagged l kp r (S Q) j=passAt l kp r Q j.
Proof. unfold tagged. rewrite Nat.sub_succ,Nat.sub_0_r. reflexivity. Qed.
Lemma ladder_tags Q m : forall k, (k+m<=S Q)%nat -> ladderG e W Q k (map (tagged l kp r (S Q)) (seq k m)).
Proof.
 induction m as [|m IH];intros k H;[exact I|].
 cbn [seq map ladderG]. split;[apply tag_mass;lia|apply IH;lia].
Qed.
Lemma ladder_list u : ladderG e W u 0 (rowList e r (S u)).
Proof. unfold rowList,ledger. apply ladder_tags. pose proof (Nat.div_lt (S u) 2). lia. Qed.
Lemma list_length u : length (rowList e r u)=(u/2)%nat.
Proof. unfold rowList,ledger. rewrite length_map,length_seq. reflexivity. Qed.
Lemma half_le u : (u/2<=u)%nat.
Proof. apply Nat.Div0.div_le_upper_bound;lia. Qed.
Lemma list_ok u : (u<=S U)%nat -> (u/2<=S K)%nat -> Forall (okG e) (rowList e r u).
Proof.
 intros H1 H2. destruct R as (_ & _ & _ & _ & _ & _ & Htest & _).
 destruct u as [|u];[constructor|].
 apply (lin3x17_row.ladder_okR e W U K Htest u _ 0 (ladder_list u));rewrite ?list_length;[|lia|lia].
 pose proof (half_le (S u)). pose proof (Nat.Div0.mul_div_le (S u) 2). lia.
Qed.
Lemma new_list u : newL P (rowIn e r u) (rowList e r u)=map (tagged l kp r (S u)) (seq 0 (S (u/2))).
Proof.
 destruct R as (_ & _ & _ & Hl & _).
 unfold rowIn,rowList. rewrite rewrite_ledger;[reflexivity|lia|apply half_le].
Qed.
Lemma new_ok u : (u<=U)%nat -> (u/2<=K)%nat -> Forall (okG e) (newL P (rowIn e r u) (rowList e r u)).
Proof.
 intros H1 H2. destruct R as (_ & _ & _ & _ & _ & _ & Htest & _).
 rewrite new_list.
 apply (lin3x17_row.ladder_okR e W U K Htest u _ 0 (ladder_tags u (S (u/2)) 0 ltac:(pose proof (half_le u);lia)));
  rewrite ?length_map,?length_seq;[|lia|lia].
 pose proof (half_le u). pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
Theorem rect_fund u : (u<=U)%nat -> (u/2<=K)%nat -> rowFund e r u.
Proof.
 intros H1 H2. pose proof (new_ok u H1 H2) as F1.
 destruct R as (HD & _ & H4 & _).
 split;[exact (ok_budgetedG e HD H4 _ _ (list_ok u ltac:(lia) ltac:(lia)) F1)|].
 exact (proj2 (proj2 (proj1 (Forall_forall _ _) F1 _ (newL_last P _ _)))).
Qed.
Lemma price_mass u : massG e W (cfL l u (u/2)) (rowPrice e r u).
Proof. unfold rowPrice. rewrite <-tag_pass. apply tag_mass. apply half_le. Qed.
Lemma rect_capital : 0<=capital e r.
Proof. unfold capital. rewrite base_mass. exact (proj1 (proj2 (proj2 (proj2 (proj2 R))))). Qed.

(* At a visit, the two prices that determine the fee are consecutive
   entries of one column. The first fee uses column zero. *)
Lemma rect_initial p :
 0<=hitY P (rowIn e r 0) (rowIn e r 1) p ->
 lin3e581_paid.accepts P (hitY P (rowIn e r 0) (rowIn e r 1) p).
Proof.
 pose proof R as (_ & _ & _ & _ & _ & _ & _ & Cert).
 refine (Cert 0%nat 0%nat _ _ p ltac:(lia) _ _);rewrite cf_zero;apply input_mass.
Qed.
Lemma rect_window n p : (n mod 2=1)%nat -> priceAccepts e r n p.
Proof.
 intro N. pose proof R as (_ & _ & _ & _ & _ & _ & _ & Cert).
 destruct (odd_offsets n N) as (B & C & _).
 pose proof (price_mass (S (S n))) as H. rewrite <-C,B in H.
 exact (Cert (S n) (S n/2)%nat _ _ p
   ltac:(pose proof (Nat.Div0.mul_div_le (S n) 2);lia) (price_mass (S n)) H).
Qed.
Theorem rect_hit m : (2*m+4<=U)%nat -> (m+2<=K)%nat ->
 let n:=(2*m+1)%nat in
 route P (rowPrice e r (n+3)) (feeAt e r n) /\
 0<=hitValue P (rowPrice e r (n+3)) (Z.of_N (feeAt e r n)) /\
 4*hitValue P (rowPrice e r (n+3)) (Z.of_N (feeAt e r n))<=p4 (2*S P+2).
Proof.
 intros H1 H2 n. pose proof (proj1 (proj2 R)) as Reg.
 assert (F:forall j,(S n<=j<=n+3)%nat -> rowFund e r j).
 { intros j J. unfold n in J. apply rect_fund;[lia|apply Nat.Div0.div_le_upper_bound;lia]. }
 split;[|exact (row_hit e r n Reg rect_capital F)].
 refine (paid_route e r n Reg rect_capital F (rect_window n _ _)).
 symmetry. apply (Nat.mod_unique _ _ m);unfold n;lia.
Qed.
Theorem rect_route h : (8+4*h<=U)%nat -> (4+2*h<=K)%nat ->
 route P (rowPrice e r (localDate h+3)) (feeAt e r (localDate h)).
Proof.
 intros H1 H2. pose proof (rect_hit (2*h+2) ltac:(lia) ltac:(lia)) as (A & _). cbv zeta in A.
 unfold localDate. replace (5+4*h)%nat with (2*(2*h+2)+1)%nat by lia. exact A.
Qed.
Theorem rect_paid h : (8+4*h<=U)%nat -> (4+2*h<=K)%nat -> routePaid e r h.
Proof.
 intros H1 H2. split;[|exact (rect_route h H1 H2)].
 intros u Hu. unfold localDate in Hu. apply rect_fund;[lia|].
 apply Nat.Div0.div_le_upper_bound;lia.
Qed.
Theorem rect_lone : loneAdmission e r.
Proof. exact (rect_fund 0 ltac:(lia) ltac:(cbn;lia)). Qed.
Theorem rect_bill : (4<=U)%nat -> (2<=K)%nat -> initialBill e r.
Proof.
 intros H1 H2. pose proof (rect_hit 0 ltac:(lia) ltac:(lia)) as (A & _ & B). cbv zeta in A,B.
 change (2*0+1+3)%nat with 4%nat in A,B. change (2*0+1)%nat with 1%nat in A,B.
 split;[|exact (conj A B)].
 intros h Hh. apply rect_fund;[lia|]. apply Nat.Div0.div_le_upper_bound;lia.
Qed.
Theorem ladder_exact u rs : forall k, ladderG e W u k rs -> (k+length rs<=S u)%nat ->
 rs=map (tagged l kp r (S u)) (seq k (length rs)).
Proof.
 destruct R as (_ & _ & _ & Hl & _).
 induction rs as [|a rs IH];intros k L H;[reflexivity|].
 cbn [length] in H. destruct L as [A L]. cbn [length seq map]. f_equal;[|exact (IH _ L ltac:(lia))].
 apply (vL_inj l kp);[lia|]. pose proof (tag_mass u k ltac:(lia)) as B. unfold massG in A,B. lia.
Qed.
Theorem ladder_ledger u rs : ladderG e W u 0 rs -> length rs=(S u/2)%nat -> rs=rowList e r (S u).
Proof.
 intros L N. unfold rowList,ledger. rewrite <-N. apply ladder_exact;[exact L|].
 rewrite N. pose proof (half_le (S u)). lia.
Qed.
End Bridge.
Lemma clock_link d f r u : lin3e41_tow.ChD d f ->
 lin3e570_row.rowIn f (lin3e570_ready.childClock d r 0%nat) u=lin3e570_ready.childClock d r u.
Proof.
 intros (_ & L & K & _). unfold lin3e570_row.rowIn,lin3e570_ready.childClock,lin3e566_weight.childTerm. rewrite L,K. reflexivity.
Qed.
End lin3ex6u_c_h50_bridge.

Module lin3h18_cycle.
Import Znumtheory Zpow_facts lin3e223_place lin3e505_clock lin3h15_base lin3h15_e505_step lin3h16_e512_turn lin3e288_reserve.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Definition rowReady ka D G :=
 rich (upperP ka) G /\ ordinary (2*D+3) (lastRow ka D G) /\ fundsAt ka (2*D+3) (lastRow ka D G).
End Line.
Import lin3h15_e525_depth lin3h15_e525_plan lin3h17_e512_turn lin3h17_e527_four lin3e20_zone lin3e525_tick lin3h15_e505_pay lin3h16_e507_seq lin3h17_e515_fund
 lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Theorem cycle_rise ka D G z z' :
 5<=ka -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 Rise (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) z z' ->
 bills ka (2*D+3) 4 (line ka (2*D+3) (lastRow ka D G) z) (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) z') /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K H (F & O & B) R. assert (K6:4<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 assert (C:calls ka (2*D+3) 4 (lastRow ka D G) z (lastRow ka (D+2) (refund ka D)) z').
 { change 4 with (S 3). cbn [calls]. exists z'. split.
   - rewrite last_shape. split;[|exact R].
     destruct (regular_gate ka D G ltac:(lia) (at_four ka D K6 H3) F) as (_ & h & Pay).
     exists h,h,3. rewrite far_save. exact Pay.
   - rewrite restart_fields. replace (S (2*D+3)) with (2*(D+2)) by lia. replace (S (S D)) with (D+2) by lia.
     exact (three_calls ka (D+2) (refund ka D) z'). }
 destruct (priced_bills ka (2*D+3) 4 _ z _ z' K6 ltac:(replace (2*D+3+4) with (2*D+7) by lia;exact H) O B C) as (T & O' & B').
 replace (2*D+3+4) with (2*D+7) in T,O',B' by lia.
 split;[exact T|]. split;[exact (refund_rich ka D K H3)|].
 replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
End lin3h18_cycle.

Module lin3ex6u_c_x06_base.
Import Individual62 lin3r_rules lin3e221_loop lin3h05_origin lin3h07_free lin3h09_side lin3h15_e525_depth lin3h17_prefix.
Local Open Scope nat_scope.
Theorem rises_keep n Fb tail (a:bool) s g z w (c:Q*tape) Q0 k :
 let ka:=level n in roomAtO true n (Q0+k-1) ->
 @bills true ka Q0 k z w ->
 irrFar n Fb a s g tail Q0 z c ->
 exists dst, c -[tm]->* dst /\ irrFar n Fb a s g tail (Q0+k) w dst.
Proof.
 intros ka Room B (F & R & Side & Free).
 destruct (free_actionsO true n Fb R Q0 k true 0 z true w c Room
    (bills_ascent ka k Q0 z w B) Free) as (dst & Run & Next).
 exists dst. exact (conj Run (conj F (ex_intro _ R (conj Side Next)))).
Qed.
End lin3ex6u_c_x06_base.

Module lin3h20_cycle.
Import Znumtheory Zpow_facts lin3e38_fin lin3e223_place lin3e512_turn lin3e20_zone lin3e34_tr lin3e227_room lin3e288_class lin3e288_reserve
 lin3e255_tick lin3e42_fast lin3e525_tick lin3h15_base lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn lin3h17_prefix lin3h18_touch.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Lemma start_funds ka d G : 3<=ka -> rich (upperP ka) G -> fundsAt ka (2*d) (startRow d G).
Proof.
 intros K R. change (B0of (upperP ka) (M2K ka)<=Z.of_N G)%Z.
 apply large_B0.
 - exact (regA_PL ka 1 ltac:(lia)).
 - exact (max_width _ (root_ok ka 0 0 0 ltac:(lia))).
 - unfold rich in R. lia.
Qed.
End Line.
Lemma call_amount ka D G : callAmount ka D G=
 further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true ka D) (@lin3h16_e512_turn.far true ka D G).
Proof. reflexivity. Qed.
Definition rowAt ka (D:nat) (z:list lev) : list lev := @lin3h15_e505_step.line true ka (2*D+3) (@lin3h16_e512_turn.lastRow true ka D (@lin3h17_e512_turn.refund true ka (D-2))) z.
Import Znumtheory Zpow_facts lin3e512_turn lin3e505_clock lin3h15_e525_depth lin3h16_e512_turn lin3h17_e527_four lin3h17_e546_gate lin3h18_cycle.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Lemma start_three ka d G z :
 4<=ka -> rootLimit ka (2*d+3) -> ordinary (2*d) (startRow d G) -> rich (upperP ka) G ->
 bills ka (2*d) 3 (line ka (2*d) (startRow d G) z) (line ka (2*d+3) (lastRow ka d G) z) /\
 rowReady ka d G.
Proof.
 intros K H O R.
 destruct (priced_bills ka (2*d) 3 _ z _ z K H O (start_funds ka d G ltac:(lia) R) (three_calls ka d G z)) as (B & O' & F').
 exact (conj B (conj R (conj O' F'))).
Qed.
End Line.
Import lin3e520_gaps lin3h17_e512_turn lin3h17_limit lin3h18_twelve.
Lemma twentyseven_bills ka (tok:nat) (z1 z2 z3:list lev) :
 5<=ka ->
 Rise (Pnx (upperP ka)) (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise (Pnx (upperP ka)) (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise (Pnx (upperP ka)) (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 @bills true ka 12 15 (twelveZone ka tok) (rowAt ka 12 z3).
Proof.
 intros K R1 R2 R3.

 pose proof (@lin3h18_call.refund_rich true ka 4 ltac:(lia) (lin3h17_limit.origin_five ka (2*4+3) ltac:(lia) ltac:(lia))) as Ri.
 rewrite call_amount in R1,R2,R3.
 destruct (@lin3h20_cycle.start_three true ka 6 _ (fresh tok) ltac:(lia) (lin3h17_limit.origin_five ka (2*6+3) ltac:(lia) ltac:(lia))
   ltac:(split;reflexivity) Ri) as (B0 & Y0).
 destruct (@lin3h18_cycle.cycle_rise true ka 6 _ _ z1 ltac:(lia) (lin3h17_limit.origin_five ka (2*6+7) ltac:(lia) ltac:(lia)) Y0 R1) as (B1 & Y1).
 destruct (@lin3h18_cycle.cycle_rise true ka 8 _ _ z2 ltac:(lia) (lin3h17_limit.origin_five ka (2*8+7) ltac:(lia) ltac:(lia)) Y1 R2) as (B2 & Y2).
 destruct (@lin3h18_cycle.cycle_rise true ka 10 _ _ z3 ltac:(clear - K;lia) (lin3h17_limit.origin_five ka (2*10+7) ltac:(clear - K;lia) ltac:(clear;lia)) Y2 R3) as (B3 & _).
 exact (bills_join ka 3 12 12 _ _ _ B0
   (bills_join ka 4 15 8 _ _ _ B1 (bills_join ka 4 19 4 _ _ _ B2 B3))).
Qed.
End lin3h20_cycle.

Module lin3h50_lift.
Import lin3e537_drive lin3e20_zone lin3e41_tow lin3e42_fast lin3e34_tr lin3e525_tick lin3e526_scan lin3e521_scale lin3e558_action lin3e558_chain lin3e565_seed
 lin3e570_row lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_chain lin3e257_budget lin3e258_forecast lin3e281_clear lin3e280_gap lin3e540_visit
 lin3e582_tick lin3e526_child lin3e582_flow lin3e583_lift lin3e583_block.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Lemma action_still P r a p z b e w : actionAt P r a p z b e w -> p=e -> Rise P r z w /\ a=b.
Proof.
 intros H E. destruct H.
 - split;[assumption|reflexivity].
 - exfalso. pose proof (short_grows j p). unfold e in E. lia.
 - exfalso. unfold dbHeight,lin3e371_end.endHeight in E. lia.
Qed.
Lemma rows_still P f k : forall u a p z b w g,
 rowActions P f u k a p z b p w -> a=b /\ routeActionsD P f u k a p g z a p g w.
Proof.
 induction k as [|k IH];intros u a p z b w g A.
 - destruct A as (-> & _ & ->). split;[reflexivity|]. repeat split;reflexivity.
 - destruct A as (c & i & t & V & R).
   pose proof (route_order _ _ _ _ _ _ _ _ (include_action _ _ _ _ _ _ _ _ V)) as O1.
   pose proof (lin3e565_chain.actions_order _ _ _ _ _ _ _ _ _ _ R) as O2.
   assert (i=p) by lia. subst i.
   destruct (action_still _ _ _ _ _ _ _ _ V eq_refl) as (Ri & ->).
   destruct (IH _ _ _ _ _ _ g R) as (-> & T). split;[reflexivity|].
   exists b,p,g,t. split;[|exact T].
   exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri)).
Qed.
Theorem transfer_routeD d r rs g gf a p y z b e h w Price :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 scanned d r rs -> (4100<=g)%N -> reserved d (lastPaid P r rs) g gf ->
 lin3h12_route.pricedD (Pnx P) (further P (lastPaid P r rs) g gf) a p y z b e h w Price ->
 lin3h12_route.pricedD P r a p y (lvOf P s::z) b e h (lvOf P (afterCarry P r rs g)::w) Price.
Proof.
 intros P s S1 J Pay.
 assert (C:readyRow d r rs (sixGap P) g gf).
 { split;[exact S1|]. split;[exact (conj eq_refl J)|].
   rewrite <-(proj2 (proj2 S1)). exact (conj (proj1 Pay) (proj1 (proj2 Pay))). }
 destruct S1 as (B & F & L).
 assert (T:further P (lastPaid P r rs) g gf=forecast d r (brief s)).
 { unfold P,s. rewrite L. reflexivity. }
 assert (U:afterCarry P r rs g=empty_row d r s (coin d r s)).
 { unfold P,s,afterCarry. rewrite L. reflexivity. }
 intro A. destruct A as [db p y z w V|f ds row ss p y j D S0 M|ds ss Q x v p y q D0 B0 D Y].
 - exact (lin3h12_route.riseD _ _ _ _ _ _ _ (reserved_up d r rs g gf z w B (conj eq_refl J) F Pay V)).
 - rewrite T in S0 |- *. rewrite U.
   refine (lin3h12_route.exitD P r d (f::ds) s (row::ss) p y eq_refl _ M).
   exact (conj C (conj D S0)).
 - rewrite T in D |- *. rewrite U.
   exact (lin3h12_route.frozenD P r (d::ds) (s::ss) Q x v p y (route_drive _ _ _ _ _ _ _ _ _ _ _ C D) Y).
Qed.
Theorem route_four_detailD d r h G z a p y t b e g v Price :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 lin3h12_route.pricedD (Pnx (dP d)) (sentAt d r h G) a p y t b e g v Price ->
 exists w s,routeActionsD (dP d) (rowIn d r) h 3 a p y z a p y s /\
   lin3h12_route.pricedD (dP d) (rowIn d r (h+3)) a p y s b e g w Price /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (four_rows d r h G z a p t H F E) as (W & Q & P & C & K). destruct (K R) as [D I0]. unfold sentAt in V. rewrite <-P in V.
 eexists _,_. exact (conj (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W)) (conj (transfer_routeD d _ _ _ _ a p y t b e g v Price Q C D V) (I0 v))).
Qed.
Theorem route_fourD d r h G z a p y t b e g v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAtD (Pnx (dP d)) (sentAt d r h G) a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) h 4 a p y z b e g w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E [Price V]. destruct (route_four_detailD _ _ _ _ _ _ _ _ _ _ _ _ _ Price R H F E V) as (w & s & A & B & L).
 exists w. split;[|exact L].
 apply (lin3h12_route.actions_joinD _ _ 3 h 1 _ _ _ _ a p y s _ _ _ _ A).
 exists b,e,g,w. split;[exists Price;exact B|]. repeat split;reflexivity.
Qed.
Lemma route_oneD d r h z t a p y b e g v :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 routeAtD (Pnx (dP d)) (childClock d r h) a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) (thirdDate h) 4 a p y z b e g w /\
    overRow d r (S h) w v.
Proof.
 intros R F T V. destruct (row_up d r h R F) as (Od & G & Q & K & E). unfold overRow in *. rewrite <-Q in V. rewrite E,<-K.
 exact (route_fourD d r _ _ z a p y t b e g v R Od G T V).
Qed.
Theorem route_chainD d r h q z t a p y b e g v :
 RegA (dP d) -> (forall i,i<=h+q -> routePaid d r i) ->
 overRow d r h z t ->
 routeActionsD (Pnx (dP d)) (childClock d r) h q a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) (thirdDate h) (4*q) a p y z b e g w /\
    overRow d r (h+q) w v.
Proof.
 intro R. revert h z t a p y. induction q as [|q IH];intros h z t a p y F T V.
 - destruct V as (-> & -> & -> & ->). rewrite Nat.add_0_r. exists z. split;[repeat split;reflexivity|exact T].
 - destruct V as (c & j & y1 & u & W & A).
   destruct (route_oneD d r h z t a p y c j y1 u R (fun i H=>F i ltac:(lia)) T W) as (s & Y & L).
   destruct (IH (S h) s u c j y1 (fun i H=>F i ltac:(lia)) L A) as (w & J & B).
   exists w. replace (h+S q) with (S h+q) by lia. split;[|exact B].
   replace (4*S q) with (4+4*q) by lia. apply (lin3h12_route.actions_joinD _ _ 4 _ (4*q) _ _ _ _ c j y1 s _ _ _ _ Y).
   replace (thirdDate h+4) with (thirdDate (S h)) by (unfold thirdDate;lia). exact J.
Qed.
End lin3h50_lift.

Module lin3h52_root.
Import lin3e257_div lin3e257_budget lin3e526_scan lin3e255_tick lin3h15_e504_class Znumtheory Zpow_facts lin3e223_place lin3h12_route lin3e512_turn
 lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h16_e512_turn lin3h17_e512_turn
 lin3h17_e527_four lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3e257_gate lin3e259_index lin3e38_fin lin3h15_e505_pay lin3h15_e505_clock
 lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band lin3h18_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent outR.
Section Line.
Context {LINE_ : Line}.
Local Lemma outR_ext d e r n : dlam d=dlam e -> dkap d=dkap e -> lin3e257_gate.outR d r n=lin3e257_gate.outR e r n.
Proof. intros A B. unfold lin3e257_gate.outR. rewrite A,B. reflexivity. Qed.
Local Opaque Z.to_N Z.of_N lin3e0_fastphi.LpF lin3e257_div.token lin3e20_zone.Pnx lin3e223_place.upperP.
Lemma root_outD ka Q i j k m :
 exitPay ka Q m=lin3e257_gate.outR (root ka i j k) (due ka Q) m.
Proof. unfold exitPay. apply outR_ext; reflexivity. Qed.
Local Transparent Z.to_N Z.of_N lin3e0_fastphi.LpF lin3e257_div.token lin3e20_zone.Pnx lin3e223_place.upperP.
End Line.
Local Opaque exitPay due.
Section Line.
Context {LINE_ : Line}.
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Lemma bills_routeD ka q : forall Q z w a s g,
 bills ka Q q z w ->
 routeActionsD (upperP ka) (due ka) Q q a s g z a s g w.
Proof.
 induction q as [|q IH];intros Q z w a s g B.
 - cbn in B. subst w. repeat split.
 - destruct B as (t & R & B). exists a,s,g,t. rewrite amount_at.
   split;[apply ascendD;exact (rise_sound _ _ _ _ R)|exact (IH _ _ _ _ _ _ B)].
Qed.
End Line.
Import lin3h12_route lin3e512_turn lin3e505_clock lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
(* A row under the root's limit, ready at any root of the level: what the transfer lemmas of the pass above ask for, and the funds after the visit *)
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Lemma root_scan ka Q m G g gf :
 let v:fields:=(m,G,Some g,Some gf) in
 4<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 fundsAt ka (S Q) (advance ka Q v) /\ m<=Q /\ G=sixGap (upperP ka) /\ (4100<=g)%N /\ lastPaid (upperP ka) (due ka Q) (writes ka Q m)=exitPay ka Q m /\
 exists d,dP d=upperP ka /\ scanned d (due ka Q) (writes ka Q m) /\ lin3e582_tick.reserved d (exitPay ka Q m) g gf.
Proof.
 intros v K H O B (i & j & k & Pay). unfold v in *. clear v.
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K H O) as [L F].
 assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (W:budgeted (root ka i j k) (due ka Q) (writes ka Q m))
   by exact (conj (root_ok ka i j k ltac:(lia)) (conj P4 L)).
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B).
 split.
 { destruct Pay as (_ & _ & U & J).
   change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
   change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
   change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
 assert (Len:length rs=m) by (unfold rs,writes;rewrite map_length,seq_length;reflexivity).
 rewrite <-Y in F.
 assert (S1:scanned (root ka i j k) (due ka Q) rs).
 { split;[exact W|]. split;[exact F|].
   change (dP (root ka i j k)) with (upperP ka). rewrite Len,Y. exact (root_outD ka Q i j k m). }
 split;[exact M|]. split;[exact E|]. split;[exact B|]. split;[exact Y|]. exists (root ka i j k). split;[reflexivity|]. split;[exact S1|exact (lin3e583_call.prior_pay _ _ _ _ Pay)].
Qed.
Theorem route_tick ka Q m G g gf a p y z b e h w Price :
 let v:fields:=(m,G,Some g,Some gf) in
 4<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 pricedD (Pnx (upperP ka)) (further (upperP ka) (exitPay ka Q m) g gf) a p y z b e h w Price ->
 fundsAt ka (S Q) (advance ka Q v) /\
 pricedD (upperP ka) (due ka Q) a p y (line ka Q v z) b e h (line ka (S Q) (advance ka Q v) w) Price.
Proof.
 intros v K H O B E A. destruct (root_scan ka Q m G g gf K H O B E) as (Fu & M & -> & Rg & Y & d & Ed & S1 & Pay). rewrite <-Y in Pay,A.
 split;[exact Fu|]. pose proof (lin3h50_lift.transfer_routeD d (due ka Q) (writes ka Q m) g gf a p y z b e h w Price S1 Rg) as R. cbv zeta in R. rewrite Ed in R. specialize (R Pay A).
 unfold afterCarry in R. rewrite Y,drop_row in R by (assumption||lia). exact R.
Qed.
End Line.
Import lin3h12_route lin3e512_turn lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3h15_e505_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Lemma root_pricedD ka D G a p y z b e h w Price :
 let v:=startRow (D+2) (refund ka D) in
 5<=ka -> rootLimit ka (2*D+3) -> rowReady ka D G ->
 pricedD (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) a p y z b e h w Price ->
 ordinary (2*(D+2)) v /\ fundsAt ka (2*(D+2)) v /\
 pricedD (upperP ka) (due ka (2*D+3)) a p y (line ka (2*D+3) (lastRow ka D G) z)
   b e h (line ka (2*(D+2)) v w) Price.
Proof.
 intros v K H3 (F & O & B) R. assert (K6:4<=ka) by lia.
 destruct (regular_gate ka D G ltac:(lia) (at_four ka D K6 H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 revert O B O1. rewrite last_shape. intros O B O1.
 destruct (route_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) a p y z b e h w Price K6 H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay))) R) as (B1 & T1).
 assert (RF:advance ka (2*D+3) (S (S D),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka D),Some (far ka D G))=
   startRow (D+2) (refund ka D)).
 { rewrite <-last_shape,restart_fields. replace (D+2) with (S (S D)) by lia. reflexivity. }
 rewrite RF in B1,T1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in B1,T1,O1 by lia.
 exact (conj O1 (conj B1 T1)).
Qed.
Theorem root_liftD ka D G a p y z b e h w :
 5<=ka -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 routeAtD (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) a p y z b e h w ->
 routeActionsD (upperP ka) (due ka) (2*D+3) 4 a p y (line ka (2*D+3) (lastRow ka D G) z)
   b e h (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) w) /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K H Y [Price R]. assert (K6:4<=ka) by lia.
 pose proof (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H) as H3.
 destruct (root_pricedD ka D G a p y z b e h w Price K H3 Y R) as (O1 & B1 & T1).
 pose proof (three_calls ka (D+2) (refund ka D) w) as C.
 destruct (priced_bills ka (2*(D+2)) 3 _ w _ w K6 ltac:(replace (2*(D+2)+3) with (2*D+7) by lia;exact H) O1 B1 C) as (T & O' & B').
 replace (2*(D+2)+3) with (2*D+7) in T,O',B' by lia.
 split.
 - exists b,e,h,(line ka (2*(D+2)) (startRow (D+2) (refund ka D)) w). split;[exists Price;exact T1|].
   replace (S (2*D+3)) with (2*(D+2)) by lia. exact (bills_routeD ka 3 _ _ _ b e h T).
 - split;[exact (refund_rich ka D K H3)|].
   replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
End lin3h52_root.

Module lin3h52_chain.
Import lin3r_rules Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h09_side lin3h12_route lin3h15_base lin3h15_e504_hist
 lin3h15_e505_step lin3h15_e525_plan lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3h14_open lin3e525_tick lin3h15_e505_pay lin3h16_e507_seq
 lin3h17_e546_gate lin3h17_e546_cut lin3h18_cycle lin3h13_start lin3h52_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma actions_extD P f f' k : forall u a s g z b e h w,
 (forall i, u<=i<u+k -> f i=f' i) ->
 routeActionsD P f u k a s g z b e h w -> routeActionsD P f' u k a s g z b e h w.
Proof.
 induction k as [|k IH];intros u a s g z b e h w E T;[exact T|].
 destruct T as (a1 & s1 & g1 & z1 & St & T). exists a1,s1,g1,z1.
 rewrite <-(E u ltac:(lia)). split;[exact St|].
 apply IH;[|exact T]. intros i Hi. apply E. lia.
Qed.
Local Opaque exitPay due.
Section Line.
Context {LINE_ : Line}.
Definition amtD ka D : Z :=
 further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D (refund ka (D-2))).
Definition rowD ka D (z:list lev) : list lev := line ka (2*D+3) (lastRow ka D (refund ka (D-2))) z.
Lemma amtD_eq ka D : amtD ka D=
 further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D (refund ka (D-2))).
Proof. reflexivity. Qed.
Lemma rowD_eq ka D z : rowD ka D z=line ka (2*D+3) (lastRow ka D (refund ka (D-2))) z.
Proof. reflexivity. Qed.
End Line.
Lemma due_lineT ka J : @due true ka J=lineT ka J.
Proof. rewrite (@lin3h15_e525_plan.amount_at true). reflexivity. Qed.
Import lin3h12_route lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation root_liftD := (@lin3h52_root.root_liftD LINE_).
Theorem root_chainD ka q : forall D u (fn:nat->Z) a p y z b e h w,
 5<=ka -> 2<=D ->
 rootLimit ka (2*(D+2*q)+3) -> rowReady ka D (refund ka (D-2)) ->
 (forall i, i<q -> fn (u+i)=amtD ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z b e h w ->
 routeActionsD (upperP ka) (due ka) (2*D+3) (4*q) a p y (rowD ka D z) b e h (rowD ka (D+2*q) w) /\
 rowReady ka (D+2*q) (refund ka (D+2*q-2)).
Proof.
 induction q as [|q IH];intros D u fn a p y z b e h w K D2 H Y E T.
 - destruct T as (-> & -> & -> & ->). replace (D+2*0) with D by lia.
   split;[exact (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))|exact Y].
 - destruct T as (a1 & s1 & g1 & z1 & St & T). assert (K6:4<=ka) by lia.
   pose proof (E 0 ltac:(lia)) as E0. replace (u+0) with u in E0 by lia. replace (D+2*0) with D in E0 by lia.
   rewrite E0,amtD_eq in St.
   destruct (root_liftD ka D (refund ka (D-2)) a p y z a1 s1 g1 z1 K
     (prior_limit ka (2*D+7) (2*(D+2*S q)+3) K6 ltac:(lia) H) Y St) as (A1 & Y1).
   assert (X:D+2-2=D) by lia.
   destruct (IH (D+2) (S u) fn a1 s1 g1 z1 b e h w K ltac:(lia)) as (A2 & Y2).
   + replace (2*(D+2+2*q)+3) with (2*(D+2*S q)+3) by lia. exact H.
   + rewrite X. exact Y1.
   + intros i Hi. replace (S u+i) with (u+S i) by lia. replace (D+2+2*i) with (D+2*S i) by lia. apply E. lia.
   + exact T.
   + replace (D+2*S q) with (D+2+2*q) by lia. split;[|exact Y2]. rewrite !rowD_eq in *.
     replace (4*S q) with (4+4*q) by lia.
     refine (actions_joinD _ _ 4 (2*D+3) (4*q) _ _ _ _ _ _ _ _ _ _ _ _ A1 _).
     rewrite X in A2. replace (2*D+3+4) with (2*(D+2)+3) by lia.
     replace (2*D+7) with (2*(D+2)+3) by lia. exact A2.
Qed.
End Line.
Import lin3h12_route lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due.
Theorem root_runG n FbN tail q (fn:nat->Z) u D a p y z b e h w (mid:Q*tape) :
 let ka:=level n in
 5<=ka -> (0<q -> roomAtO true n (2*D+3+4*q-1)) ->
 2<=D -> @rootLimit true ka (2*(D+2*q)+3) -> @rowReady true ka D (@refund true ka (D-2)) ->
 (forall i, i<q -> fn (u+i)=@amtD true ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z b e h w ->
 (38*p4 e<=Z.of_nat y)%Z ->
 irrFar n FbN a p y tail (2*D+3) (@rowD true ka D z) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN b e h tail (2*(D+2*q)+3) (@rowD true ka (D+2*q) w) dst /\
  @rowReady true ka (D+2*q) (@refund true ka (D+2*q-2)) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat h)%Z /\ h<=y.
Proof.
 intros ka K Room D2 L Y E T Res Far.
 destruct (@lin3h52_chain.root_chainD true ka q D u fn a p y z b e h w ltac:(lia) D2 L Y E T) as (A & Y2).
 destruct (scheduleY n FbN tail (4*q) (2*D+3) a p y _ b e h _ mid
     ltac:(intro Hq;apply Room;lia)
     (actions_extD _ _ _ _ _ _ _ _ _ _ _ _ _ (fun i _=>due_lineT ka i) A) Res Far) as (dst & Run & Far2 & Lo & Hi).
 exists dst. split;[exact Run|]. replace (2*D+3+4*q) with (2*(D+2*q)+3) in Far2 by lia.
 exact (conj Far2 (conj Y2 (conj Lo Hi))).
Qed.
End lin3h52_chain.

Module lin3h56_fact.
(* Coverage pays every permitted next contact below the chosen width.
   Ordinary rises have no payment obligation. *)
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_stream lin3e570_row lin3e570_ready lin3e570_chain lin3e566_core lin3e583_block
 lin3h50_lift.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Definition stateFact i P r a p y z :=
 forall b e h w Price, lin3h12_route.pricedD P r a p y z b e h w Price -> e<=i -> Price.
Definition coveredD i P (f:nat->Z) N h a p y z :=
 forall q a1 j g t, h+q<N -> routeActionsD P f h q a p y z a1 j g t -> stateFact i P (f (h+q)) a1 j g t.
Lemma cover_extD i P f f' N h a p y z :
 (forall u,h<=u<N -> f u=f' u) -> coveredD i P f N h a p y z -> coveredD i P f' N h a p y z.
Proof.
 intros E C q a1 j g t H A. rewrite <-(E (h+q)) by lia. apply (C q a1 j g t H).
 revert A. clear - E H. revert h a p y z E H.
 induction q as [|q IH];intros h a p y z E H A;[exact A|].
 destruct A as (a2 & s2 & g2 & z2 & V & A). exists a2,s2,g2,z2.
 split;[rewrite (E h) by lia;exact V|].
 apply IH;[intros u U;apply E;lia|lia|exact A].
Qed.
Theorem cover_childD d r i N M h a p y z t :
 RegA (dP d) -> thirdDate M<=N -> (forall l,l<=M -> routePaid d r l) ->
 overRow d r h z t -> coveredD i (dP d) (rowIn d r) N (thirdDate h) a p y z ->
 coveredD i (Pnx (dP d)) (childClock d r) M h a p y t.
Proof.
 intros R H F T C q a1 j g u L U b e gap w Price Step Cap.
 destruct (route_chainD d r h q z t a p y a1 j g u R (fun l B=>F l ltac:(lia)) T U) as (s & B & D).
 unfold overRow in D.
 replace (thirdDate (h+q)) with (localDate (S (h+q))) in D by (unfold thirdDate,localDate;lia).
 pose proof (route_sent d r (h+q) R (fun l B=>F l ltac:(lia))) as Sent.
 rewrite <-Sent in Step.
 destruct (route_four_detailD d r (localDate (S (h+q))) (rowGap d r (h+q)) s a1 j g u b e gap w Price R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (4+2*(h+q)));lia)
   (route_gate d r (h+q) R (F (h+q) ltac:(lia)) (F (S (h+q)) ltac:(lia))) D Step)
   as (v & s' & A & Lift & _).
 pose proof (C (4*q+3) a1 j g s' ltac:(unfold thirdDate in *;lia)) as Z0.
 replace (thirdDate h+(4*q+3)) with (localDate (S (h+q))+3) in Z0 by (unfold thirdDate,localDate;lia).
 refine (Z0 _ _ _ _ _ Price Lift Cap).
 apply (lin3h12_route.actions_joinD _ _ (4*q) (thirdDate h) 3 _ _ _ _ a1 j g s _ _ _ _ B).
 replace (thirdDate h+4*q) with (localDate (S (h+q))) by (unfold thirdDate,localDate;lia). exact A.
Qed.
End lin3h56_fact.

Module lin3h56_root.
Import lin3e20_zone lin3e223_place lin3h15_base lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_gate lin3h17_e546_cut lin3h18_cycle lin3h52_root
 lin3h52_chain lin3h56_fact.
Local Open Scope nat_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation root_pricedD := (@lin3h52_root.root_pricedD LINE_).
Local Notation root_chainD := (@lin3h52_chain.root_chainD LINE_).
Theorem cover_rootD ka c N M D u (fn:nat->Z) a p y z :
 5<=ka -> 2<=D ->
 rootLimit ka (2*(D+2*M)+3) -> rowReady ka D (refund ka (D-2)) ->
 (forall k, k<=M -> fn (u+k)=amtD ka (D+2*k)) -> 2*D+3+4*M<N ->
 coveredD c (upperP ka) (due ka) N (2*D+3) a p y (rowD ka D z) ->
 coveredD c (Pnx (upperP ka)) fn (u+M) u a p y z.
Proof.
 intros K D2 H Y E HN C q a1 j g t L U. assert (K6:4<=ka) by lia.
 destruct (root_chainD ka q D u fn a p y z a1 j g t ltac:(lia) D2
   (prior_limit ka (2*(D+2*q)+3) (2*(D+2*M)+3) K6 ltac:(lia) H) Y (fun k Hk=>E k ltac:(lia)) U) as (A & Y2).
 pose proof (C (4*q) a1 j g _ ltac:(lia) A) as Z0.
 rewrite (E q ltac:(lia)),amtD_eq.
 rewrite rowD_eq in Z0. replace (2*D+3+4*q) with (2*(D+2*q)+3) in Z0 by lia.
 intros b e gap w Price Step Cap.
 destruct (root_pricedD ka (D+2*q) _ a1 j g t b e gap w Price K
   (prior_limit ka (2*(D+2*q)+3) (2*(D+2*M)+3) K6 ltac:(lia) H) Y2 Step)
   as (_ & _ & Lift).
 exact (Z0 _ _ _ _ Price Lift Cap).
Qed.
End Line.
End lin3h56_root.

Module lin3ex6_early.
Import Znumtheory Zpow_facts lin3e213_train lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h07_free lin3h09_side lin3h12_route lin3h14_open
 lin3h13_start lin3h56_fact.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem far_coveredD n Fb tail Q N a s g z mid c :
 let ka:=level n in
 roomAtO true n N ->
 (38*p4 c<=Z.of_nat g)%Z ->
 irrFar n Fb a s g tail Q z mid ->
 coveredD c (upperP ka) (fun J=>lineT ka J) N Q a s g z.
Proof.
 intros ka Room Res Far q a1 j g1 t L A b e gap w Price Step Cap.
 pose proof (route_orderD _ _ _ _ _ _ _ _ _ _ (ex_intro _ Price Step)) as Order.
 assert (Jc:j<=c) by lia.
 destruct (scheduleY n Fb tail q Q a s g z a1 j g1 t mid
   ltac:(intro Hq;apply (earlier_roomO true n (Q+q-1) N);[lia|exact Room]) A
   ltac:(pose proof (lin3h12_route.four_le j c Jc);lia) Far) as (dst & _ & Far2 & Lo & Hi).
 assert (Pay:j<e -> (32*p4 e<=Z.of_nat g1)%Z).
 { intro Lt. pose proof (four_lt j e Lt). pose proof (four_le e c Cap). lia. }
 exact (proj1 (stepY n Fb tail (Q+q) a1 j g1 t b e gap w dst Price
   (earlier_roomO true n (Q+q) N ltac:(lia) Room) Step Pay Far2)).
Qed.
End lin3ex6_early.

Module lin3h52_tower.
Import lin3r_rules Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h09_side lin3h12_route lin3h17_e512_turn
 lin3e41_tow lin3e20_zone lin3e42_fast lin3h17_e546_gate lin3h18_cycle lin3h52_chain.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma amt_call ka u : @amtD true ka (2*S u+2)=@lin3h22_values.amountAt true ka u.
Proof.
 rewrite (@amtD_eq true). unfold lin3h22_values.amountAt.
 replace (2*S u+2-2) with (2*u+2) by lia. reflexivity.
Qed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation amt ka := (fun u=>@lin3h22_values.amountAt true ka u).
Theorem tower_runG n FbN tail (d:ldat) W U K h q z t a p y b e g v (mid:Q*tape) :
 let ka:=level n in let r:=@lin3h22_values.amountAt true ka 0 in let D:=2*S (thirdDate h)+2 in
 5<=ka -> (0<q -> roomAtO true n (2*D+3+4*(4*q)-1)) ->
 @rootLimit true ka (2*(D+8*q)+3) -> @lin3h18_cycle.rowReady true ka D (@refund true ka (D-2)) ->
 dP d=Pnx (upperP ka) -> lin3x17_row.rowRect d W (amt ka) U K -> 8+4*(h+q)<=U -> 4+2*(h+q)<=K ->
 overRow d r h z t ->
 routeActionsD (Pnx (dP d)) (childClock d r) h q a p y t b e g v ->
 (38*p4 e<=Z.of_nat y)%Z ->
 irrFar n FbN a p y tail (2*D+3) (@rowD true ka D z) mid ->
 exists w (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN b e g tail (2*(D+8*q)+3) (@rowD true ka (D+8*q) w) dst /\
  overRow d r (h+q) w v /\
  @lin3h18_cycle.rowReady true ka (D+8*q) (@refund true ka (D+8*q-2)) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka r D K7 Room L Y EP R HU HK O T Res Far.
 assert (RA:RegA (dP d)) by exact (proj1 (proj2 R)).
 destruct (lin3h50_lift.route_chainD d r h q z t a p y b e g v RA
   (fun i Hi=>lin3ex6u_c_h50_bridge.rect_paid d W (amt ka) U K R i ltac:(lia) ltac:(lia)) O T) as (w & A & O').
 rewrite EP in A.
 assert (E:forall i, i<4*q -> rowIn d r (thirdDate h+i)=@amtD true ka (D+2*i)).
 { intros i Hi. unfold D. replace (2*S (thirdDate h)+2+2*i) with (2*S (thirdDate h+i)+2) by lia.
   rewrite amt_call. symmetry.
   exact (lin3ex6u_c_h50_bridge.rect_input d W (amt ka) U K R (thirdDate h+i) ltac:(unfold lin3e565_seed.thirdDate;lia)). }
 destruct (lin3h52_chain.root_runG n FbN tail (4*q) (rowIn d r) (thirdDate h) D a p y z b e g w mid K7
   ltac:(intro Hq;apply Room;lia) ltac:(lia)
   ltac:(replace (2*(D+2*(4*q))+3) with (2*(D+8*q)+3) by lia;exact L) Y E A Res Far) as (dst & Run & Far2 & Y2 & Lo & Hi).
 replace (D+2*(4*q)) with (D+8*q) in Far2,Y2 by lia.
 exists w,dst. exact (conj Run (conj Far2 (conj O' (conj Y2 (conj Lo Hi))))).
Qed.
End lin3h52_tower.

Module lin3h53_stack.
Import Znumtheory Zpow_facts lin3h12_route lin3e41_tow lin3e20_zone lin3e42_fast lin3e583_block lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed
 lin3h50_lift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Definition rowsT := list (ldat*Z*nat).
Definition botP (l:rowsT) (P0:nat) : nat := match l with [] => P0 | (d,_,_)::_ => dP d end.
Definition botF (l:rowsT) (f0:nat->Z) : nat->Z := match l with [] => f0 | (d,r,_)::_ => rowIn d r end.
Definition botU (l:rowsT) (u0:nat) : nat := match l with [] => u0 | (_,_,h)::_ => thirdDate h end.
Fixpoint cnt (l:rowsT) (q:nat) : nat := match l with [] => q | _::l' => 4*cnt l' q end.
(* The clocks agree for every date. Only payment depends on the visit count. *)
Fixpoint linked (l:rowsT) (P0:nat) (f0:nat->Z) (u0 q:nat) : Prop :=
 match l with
 | [] => True
 | (d,r,h)::l' => RegA (dP d) /\ (forall i, i<=h+cnt l' q -> routePaid d r i) /\ botP l' P0=Pnx (dP d) /\
    (forall i, botF l' f0 (botU l' u0+i)=childClock d r (h+i)) /\ linked l' P0 f0 u0 q
 end.
Fixpoint stackOver (l:rowsT) (z t:list lev) : Prop :=
 match l with
 | [] => z=t
 | (d,r,h)::l' => exists y, overRow d r h z y /\ stackOver l' y t
 end.
Fixpoint moved (l:rowsT) (q:nat) : rowsT :=
 match l with [] => [] | (d,r,h)::l' => (d,r,h+cnt l' q)::moved l' q end.
Lemma actions_shiftD P f f' k : forall u u' a s g z b e h w,
 (forall i, i<k -> f (u+i)=f' (u'+i)) ->
 routeActionsD P f u k a s g z b e h w -> routeActionsD P f' u' k a s g z b e h w.
Proof.
 induction k as [|k IH];intros u u' a s g z b e h w E T;[exact T|].
 destruct T as (a1 & s1 & g1 & z1 & St & T). exists a1,s1,g1,z1.
 pose proof (E 0 ltac:(lia)) as E0. rewrite !Nat.add_0_r in E0. rewrite <-E0. split;[exact St|].
 apply (IH (S u));[|exact T]. intros i Hi. pose proof (E (S i) ltac:(lia)) as Ei.
 replace (S u+i) with (u+S i) by lia. replace (S u'+i) with (u'+S i) by lia. exact Ei.
Qed.
Theorem stack_chainD (l:rowsT) : forall P0 f0 u0 q z t a p y b e g v,
 linked l P0 f0 u0 q -> stackOver l z t -> routeActionsD P0 f0 u0 q a p y t b e g v ->
 exists w, routeActionsD (botP l P0) (botF l f0) (botU l u0) (cnt l q) a p y z b e g w /\ stackOver (moved l q) w v.
Proof.
 induction l as [|[[d r] h] l IH];intros P0 f0 u0 q z t a p y b e g v Lk St T.
 - cbn in St. subst z. exists v. split;[exact T|reflexivity].
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   destruct (IH P0 f0 u0 q y0 t a p y b e g v Lk St T) as (w1 & A & St1).
   rewrite EP in A.
   pose proof (actions_shiftD _ _ (childClock d r) _ _ h _ _ _ _ _ _ _ _ (fun i _=>Ein i) A) as A'.
   destruct (route_chainD d r h (cnt l q) z y0 a p y b e g w1 RA Pay O A') as (w & B & O').
   exists w. split;[exact B|]. exists w1. exact (conj O' St1).
Qed.
Lemma cnt_len (l:rowsT) q : cnt l q=4^length l*q.
Proof. induction l as [|x l IH];cbn [cnt length];[cbn;lia|]. rewrite IH,Nat.pow_succ_r'. lia. Qed.
Import lin3h12_route.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma rect_paidN e W x U K m : lin3x17_row.rowRect e W x U K -> 8+4*m<=U -> 4+2*m<=K ->
 forall i, i<=m -> routePaid e (x 0) i.
Proof. intros R HU HK i Hi. exact (lin3ex6u_c_h50_bridge.rect_paid e W x U K R i ltac:(lia) ltac:(lia)). Qed.
Lemma linked_less (l:rowsT) P0 f0 u0 q q' : q'<=q -> linked l P0 f0 u0 q -> linked l P0 f0 u0 q'.
Proof.
 intro H. induction l as [|[[d r] h] l IH];[exact (fun x=>x)|].
 intros (RA & Pay & EP & Ein & Lk).
 assert (Hc:cnt l q'<=cnt l q) by (rewrite !cnt_len;nia).
 split;[exact RA|]. split;[intros i Hi;apply Pay;lia|].
 exact (conj EP (conj Ein (IH Lk))).
Qed.
End lin3h53_stack.

Module lin3h50_depth.
Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e525_tick lin3e570_row lin3e570_slots lin3e570_lift lin3e572_start lin3e572_nine
 lin3e583_lift lin3h50_lift.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Theorem route_birthD d r G w a p y :
 let P:=dP d in let u:=sentAt d r 5 G in
 RegA P -> routeGate d r 5 G -> narrowSeed (Pnx P) u -> emptySlots d r 5 G w [] ->
 exists z,routeActionsD P (rowIn d r) 5 4 a p y w a p y z /\
   emptySlots d r 9 (keptAt d r 5) z (singleton (Pnx P) u).
Proof.
 intros P u R G0 N E.
 destruct (action_still _ _ _ _ _ _ _ _ (new_single P p u R N) eq_refl) as (Ri & _).
 exact (route_fourD d r 5 G w a p y [] a p y _ R eq_refl G0 E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))).
Qed.
End lin3h50_depth.

Module lin3h56_five.
Import lin3e20_zone lin3e213_train lin3e229_hit lin3e230_cost lin3e536_flow lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick
 lin3e526_scan lin3e537_cross lin3e520_gaps lin3e521_scale lin3e551_read lin3e558_quiet lin3e560_gap lin3e560_bank lin3e564_receipt lin3e564_small
 lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e566_core lin3e537_drive
 lin3e233_mark lin3e281_clear lin3e582_route lin3e526_stop lin3e552_scan lin3e583_lift lin3e583_block lin3e583_four lin3e93_sweep lin3h50_lift
 lin3h50_depth lin3h56_fact.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation z3 := lin3e233_train.z3.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales4 := lin3e240_guard.scales4.
Local Notation finalSize := lin3e242_limit.finalSize.
Local Notation tokT := lin3h11_token.tokT.
Local Notation gapT := lin3h11_token.gapT.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Local Notation restOf C x v p g :=
 (Z.to_nat (lin3e242_fall.rest4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v)) g)).
Lemma seed_short C v : narrowSeed C v -> lin3e306_gap.short_gap C v.
Proof. intros [A B]. split;[exact A|]. lia. Qed.
Lemma row_contactD d r i N p y v :
 let P:=dP d in let q:=PEof P in
 RegA P -> spacing P p -> loneAdmission d r -> narrowSeed P v -> 1<=N -> finalSize q p<=i ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 strongPrice (dbHeight P p) (creditOf P r v p) /\
 routeAtD P (rowIn d r 0) false (S p) y (singleton P v) true (finalSize q p) (restOf P r v p y)
   (fresh (creditOf P r v p)) /\
 present d r 1 (fresh (creditOf P r v p)).
Proof.
 intros P q R S0 A N0 HN Cap C.
 assert (Sc:scales4 q p) by (unfold spacing,lin3e240_guard.scales4,q in *;lia).
 pose proof (lin3e537_drive.final_drive d r v R A (seed_short _ _ N0)) as Dr.
 destruct (lone_range d r A) as (_ & X0 & X1).
 pose proof (lin3h12_route.frozenD P r [] [] P r v p y Dr Sc) as Step.
 assert (Y:strongPrice (dbHeight P p) (creditOf P r v p)).
 { refine (C 0 false (S p) y (singleton P v) ltac:(lia) _ _ _ _ _ _ Step Cap R X0 X1).
   repeat split;reflexivity. }
 split;[exact Y|]. split.
 - eexists. exact Step.
 - apply fresh_present.
   apply (fresh_stock (dP d) (dM d) _ (dbHeight P p) R (max_width d (proj1 (proj1 A))));[|exact (proj1 Y)].
   unfold dbHeight,lin3e371_end.endHeight,spacing,PEof,P in *. lia.
Qed.
Lemma route_choiceD d r rs x g gf p b :
 let P:=dP d in let j:=S (Pnx P) in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 let tok:=tokT [d] [s] r p in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z -> scales3 j p ->
 lin3h12_route.pricedD P r true (S (S p)) b [lvOf P s] false (3+z3 j p) (gapT [d] [s] r p b)
   [lvOf P (empty_row d r s (Z.to_N tok))] (strongPrice (S (z3 j p)) (Z.to_nat tok)) /\
 observed P r [lvOf P s] [lvOf P (empty_row d r s (Z.to_N tok))].
Proof.
 intros P j s tok U B <- F J R [A D] Sc.
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 split.
 - exact (lin3h12_route.exitD P r d [] s [] p b eq_refl T Sc).
 - eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Theorem route_fiveD d r i N p y v :
 let P:=dP d in let q:=PEof P in let j:=S (Pnx P) in
 let e1:=finalSize q p in let e2:=3+z3 j (p+q) in
 5<=P -> RegA P -> spacing P p -> loneAdmission d r -> initialBill d r ->
 5<=N -> e2<=i -> narrowSeed P v ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 exists w tok g,strongPrice (S (z3 j (p+q))) tok /\ emptySlots d r 5 (N.of_nat (tok-2)) w [] /\
   routeActionsD P (rowIn d r) 0 5 false (S p) y (singleton P v) false e2 g w.
Proof.
 intros P q j e1 e2 U R S0 A (F & L & B) HN Cap N0 C.
 assert (Cap1:e1<=i) by (unfold e1,e2,lin3e242_limit.finalSize,lin3e233_train.z3 in *;lia).
 destruct (row_contactD d r i N p y v R S0 A N0 ltac:(lia) Cap1 C) as (Y & T0 & Pr).
 set (cr:=creditOf P r v p) in *. set (g1:=restOf P r v p y) in *.
 destruct (row_three d r 1 (N.of_nat (cr-2)) (fresh cr) true e1
    (fun u V=>F u ltac:(lia)) Pr eq_refl) as (s & W & J & T & D).
 rewrite (odd_slots d r 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z9. rewrite T in Z9.
 assert (Z0:s=[lvOf P (rowList d r 4,sixGap P,Some (feeAt d r 1),Some (savedAt d r 1 (N.of_nat (cr-2))))]) by exact Z9.
 clear Z9.
 assert (C1:(4100<=feeAt d r 1)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r 4 (F 4 ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (price_cap d r 1 (F 1 ltac:(clear;lia))) as K.
 pose proof (low_contact P p cr (rowPrice d r 1) (rowPrice d r 2) R S0 Y
    ltac:(unfold P;lia) (price_cap d r 2 (F 2 ltac:(lia)))) as X.
 assert (Sc:scales3 j (p+q)) by (unfold spacing,lin3e233_mark.scales3,j,q,PEof,Pnx in *;(clear - P S0;lia)).
 destruct (route_choiceD d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat (cr-2))) (p+q) g1 U Q (proj1 (price_position d r 4 M))
    C1 L B X Sc) as (V & O1).
 assert (A3:routeActionsD P (rowIn d r) 0 4 false (S p) y (singleton P v) true e1 g1 s).
 { exists true,e1,g1,(fresh cr). split;[exact T0|].
   exact (proj2 (rows_still _ _ _ _ _ _ _ _ _ g1 W)). }
 set (s0:=(rowList d r 4,sixGap P,Some (feeAt d r 1),Some (savedAt d r 1 (N.of_nat (cr-2))))) in *.
 set (tok:=tokT [d] [s0] (rowIn d r 4) (p+q)) in *.
 assert (I0:strongPrice (S (z3 j (p+q))) (Z.to_nat tok)).
 { pose proof (C 4 true e1 g1 s ltac:(lia) A3) as Pay. rewrite Z0 in Pay.
   exact (Pay _ _ _ _ _ V Cap). }
 set (w:=[lvOf P (empty_row d (rowIn d r 4) s0 (Z.to_N tok))]) in *.
 assert (V1:routeAtD P (rowIn d r 4) true e1 g1 s false e2 (gapT [d] [s0] (rowIn d r 4) (p+q) g1) w)
   by (rewrite Z0;eexists;exact V).
 assert (O2:observed P (rowIn d r 4) s w) by (rewrite Z0;exact O1).
 destruct (read_cleared d s0 (rowIn d r 4) tok _ I0) as (m & y0 & E & B0).
 assert (H:stocked (dP d) (dM d) w).
 { pose proof (fresh_stock (dP d) (dM d) y0 (S (z3 j (p+q))) R (max_width d (proj1 (proj1 A)))
     ltac:(unfold lin3e233_train.z3,j,Pnx,P;(clear - P U q;lia)) (proj1 B0)) as M0.
   unfold stocked. change (visible w) with (visible [lvOf (dP d) (empty_row d (rowIn d r 4) s0 (Z.to_N tok))]).
   rewrite E. exact M0. }
 pose proof (hold_row d r 4 s w (proj1 (proj2 (proj1 (proj1 A)))) J O2 H) as P5.
 exists w,y0,(gapT [d] [s0] (rowIn d r 4) (p+q) g1). split;[exact B0|]. split.
 - exact (conj P5 (conj (row_clock _ _ _ _ _ P5 (ex_intro _ m E)) eq_refl)).
 - apply (lin3h12_route.actions_joinD _ _ 4 0 1 _ _ _ _ true e1 g1 s _ _ _ _ A3).
   exists false,e2,(gapT [d] [s0] (rowIn d r 4) (p+q) g1),w. split;[exact V1|]. repeat split;reflexivity.
Qed.
Lemma route_narrowD d r z y :
 let P:=dP d in let G:=N.of_nat (y-2) in
 RegA P -> spacing (Pnx P) z -> S (Pnx P)+2<=z -> strongPrice z y ->
 routePaid d r 0 -> routeGate d r 5 G /\ narrowSeed (Pnx P) (sentAt d r 5 G).
Proof.
 intros P G R S1 Hz Y [F L].
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 assert (Q:(0<=hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5)) /\
   2*hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5))<=5*4^Z.of_nat (2*S P+2))%Z).
 { exact (conj (proj1 L) (proj1 (proj2 L))). }
 destruct (narrow_return P z y (rowPrice d r 5) (rowPrice d r 6)
    (rowPrice d r 8) (feeAt d r 5) R S1 Hz Y X U W J (proj1 Q) (proj2 Q))
    as [M N].
 split;[|exact N]. split;[exact F|]. split;[exact L|].
 change (p4 (S (Pnx P))<=2*thirdGap (dP d) (savedAt d r 5 G))%Z in M.
 pose proof (four_pos (S (Pnx P))). lia.
Qed.
Theorem route_nineD d r i N p y v :
 let P:=dP d in let q:=PEof P in let j:=S (Pnx P) in let e2:=3+z3 j (p+q) in
 RegA P -> spacing P p -> loneAdmission d r -> initialBill d r -> routePaid d r 0 ->
 5<=N -> e2<=i -> narrowSeed P v ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 exists z u g,narrowSeed (Pnx P) u /\ overRow d r 0 z (singleton (Pnx P) u) /\
   routeActionsD P (rowIn d r) 0 9 false (S p) y (singleton P v) false e2 g z.
Proof.
 intros P q j e2 R S0 A F L HN Cap N0 C.
 assert (U:5<=P) by (pose proof (proj1 (proj1 R));lia).
 destruct (route_fiveD d r i N p y v U R S0 A F HN Cap N0 C) as (w & tok & g & Y & E & W).
 destruct (route_narrowD d r (S (z3 j (p+q))) tok R
   ltac:(unfold spacing,lin3e233_train.z3,j,q,PEof,Pnx,P in *;lia)
   ltac:(unfold spacing,lin3e233_train.z3,j,q,PEof,Pnx,P in *;lia) Y L) as [G N1].
 destruct (route_birthD d r _ w false e2 g R G N1 E) as (z & V & D).
 exists z,(sentAt d r 5 (N.of_nat (tok-2))),g. split;[exact N1|]. split.
 - unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact D.
 - exact (lin3h12_route.actions_joinD _ _ 5 0 4 _ _ _ _ _ _ _ _ _ _ _ _ W V).
Qed.
End lin3h56_five.

Module lin3h56_stack.
Import Znumtheory Zpow_facts lin3e41_tow lin3e20_zone lin3e42_fast lin3e570_chain lin3e570_ready lin3e565_seed lin3h53_stack lin3h56_fact.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma cover_shiftD c P f f' k u u' a p y z :
 (forall i, i<=k -> f (u+i)=f' (u'+i)) ->
 coveredD c P f (u+k) u a p y z -> coveredD c P f' (u'+k) u' a p y z.
Proof.
 intros E C q a1 j g t L A. rewrite <-(E q ltac:(lia)). apply (C q a1 j g t ltac:(lia)).
 apply (actions_shiftD P f' f q u' u);[|exact A]. intros i Hi. symmetry. apply E. lia.
Qed.
Theorem stack_coverD (l:rowsT) : forall c P0 f0 u0 M z t a p y,
 linked l P0 f0 u0 M -> stackOver l z t ->
 coveredD c (botP l P0) (botF l f0) (botU l u0+cnt l M) (botU l u0) a p y z ->
 coveredD c P0 f0 (u0+M) u0 a p y t.
Proof.
 induction l as [|[[d r] h] l IH];intros c P0 f0 u0 M z t a p y Lk St C.
 - cbn in St. subst z. exact C.
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   cbn [botP botF botU cnt] in C.
   apply (IH c P0 f0 u0 M y0 t a p y Lk St). rewrite EP.
   apply (cover_shiftD c (Pnx (dP d)) (childClock d r) (botF l f0) (cnt l M) h (botU l u0)).
   { intros i _. symmetry. exact (Ein i). }
   apply (cover_childD d r c (thirdDate h+4*cnt l M) (h+cnt l M) h a p y z y0 RA
     ltac:(unfold thirdDate;lia) Pay O C).
Qed.
Lemma stack_snoc (l:rowsT) d r h : forall z t v,
 stackOver l z t -> overRow d r h t v -> stackOver (l++[(d,r,h)]) z v.
Proof.
 induction l as [|[[d1 r1] h1] l IH];intros z t v St O.
 - cbn in St. subst z. exists v. exact (conj O eq_refl).
 - destruct St as (y & O1 & St). exists y. exact (conj O1 (IH y t v St O)).
Qed.
End lin3h56_stack.

Module lin3i27_life.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e93_sweep lin3h05_origin lin3h09_side lin3h12_route lin3e560_gap lin3e233_train lin3e41_tow
 lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3e537_cross lin3e20_zone lin3e223_place
 lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_gate lin3h22_values lin3e42_fast lin3e583_four lin3e583_block lin3e570_row lin3e570_chain lin3e570_ready
 lin3e565_seed lin3h53_stack lin3h56_fact lin3h56_five lin3h56_stack.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
(* A turn through the last paid rows uses just those rows. A look ahead
   may ask for additional visits. *)
Definition lineRoom spare (n:nat) (d2:ldat) (W:Z) (U K h N:nat) : Prop :=
 let ka:=level n in let D:=2*S (thirdDate h)+2 in
 5<=ka /\ (forall Q, Q<=2*D+3+16*N+1 -> roomAtO true n Q) /\
 RLk ka (2*(D+8*N)+3) /\ dP d2=Pnx (upperP ka) /\ rowRect d2 W (amF ka) U K /\
 8+4*(h+N+spare)<=U /\ 4+2*(h+N+spare)<=K.
Definition lineOK := lineRoom 2.
Theorem irr_coverD n d2 W U K FbN tail (l:rowsT) P0 f0 u0 h M c z y0 t a p y mid :
 let ka:=level n in let N:=cnt l M in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 M ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<=N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 (38*p4 c<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN a p y tail (2*D+3) (rowK ka D z) mid ->
 coveredD c P0 f0 (u0+M) u0 a p y t.
Proof.
 intros ka N D (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein Res Far.
 assert (RA:RegA (dP d2)) by exact (proj1 (proj2 R)).
 set (Nr:=2*D+3+16*N+1).
 pose proof (lin3ex6_early.far_coveredD n FbN tail (2*D+3) Nr a p y _ mid c (Room Nr (le_n _)) Res Far) as C0.
 pose proof (cover_extD c _ _ (@due true ka) Nr (2*D+3) a p y _
   (fun u _=>eq_sym (lin3h52_chain.due_lineT ka u)) C0) as C1.
 assert (E:forall k, k<=4*N -> rowIn d2 (amK ka) (thirdDate h+k)=@lin3h52_chain.amtD true ka (D+2*k)).
 { intros k Hk. unfold D. replace (2*S (thirdDate h)+2+2*k) with (2*S (thirdDate h+k)+2) by lia.
   rewrite lin3h52_tower.amt_call. symmetry.
   exact (lin3ex6u_c_h50_bridge.rect_input _ _ _ _ _ R (thirdDate h+k) ltac:(unfold thirdDate;lia)). }
 pose proof (@lin3h56_root.cover_rootD true ka c Nr (4*N) D (thirdDate h) (rowIn d2 (amK ka)) a p y z
   ltac:(clear - K7 ka;lia) ltac:(clear - D;lia)
   ltac:(replace (2*(D+2*(4*N))+3) with (2*(D+8*N)+3) by (clear - D N;lia);exact Lim) Y E ltac:(unfold Nr;(clear - D N;lia)) C1) as C2.
 fold ka in EP2. rewrite <-EP2 in C2.
 pose proof (cover_childD d2 (amK ka) c (thirdDate h+4*N) (h+N) h a p y z y0 RA
   ltac:(unfold thirdDate;lia) (lin3h53_stack.rect_paidN _ _ _ _ _ (h+N) R ltac:(lia) ltac:(lia)) O C2) as C3.
 apply (stack_coverD l c P0 f0 u0 M y0 t a p y Lk St). rewrite EP. fold N.
 apply (cover_shiftD c _ (childClock d2 (amK ka)) (botF l f0) N h (botU l u0));[|exact C3].
 intros i Hi. symmetry. exact (Ein i Hi).
Qed.
Theorem irr_stackD n d2 W U K FbN tail (l:rowsT) P0 f0 u0 h q z y0 t a p y b e g v (mid:Q*tape) :
 let ka:=level n in let N:=cnt l q in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 q ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 routeActionsD P0 f0 u0 q a p y t b e g v ->
 (38*p4 e<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN a p y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN b e g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l q) y1 v /\
  readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka N D (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein T Res Far.
 destruct (stack_chainD l P0 f0 u0 q y0 t a p y b e g v Lk St T) as (y1 & A & St1).
 rewrite EP in A. fold N in A.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) _ _ h _ _ _ _ _ _ _ _ Ein A) as A'.
 destruct (lin3h52_tower.tower_runG n FbN tail d2 W U K h N z y0 a p y b e g y1 mid K7
   (fun _=>Room (2*D+3+4*(4*N)-1) ltac:(lia)) Lim Y EP2 R ltac:(lia) ltac:(lia) O A' Res Far)
   as (w & dst & Run & Far2 & O2 & Y2 & Lo & Hi).
 exists w,y1,dst. exact (conj Run (conj Far2 (conj O2 (conj St1 (conj Y2 (conj Lo Hi)))))).
Qed.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Theorem irr_life n d2 W U K FbN tail (l:rowsT) dn rn h z y0 p y v (mid:Q*tape) :
 let ka:=level n in let P:=dP dn in let ef:=3+z3 (S (Pnx P)) (p+PEof P) in
 let N:=cnt l 9 in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 (singleton P v) -> linked l P (rowIn dn rn) 0 9 ->
 botP l P=Pnx (dP d2) ->
 (forall i, i<=N -> botF l (rowIn dn rn) (botU l 0+i)=childClock d2 (amK ka) (h+i)) ->
 RegA P -> spacing P p -> loneAdmission dn rn -> initialBill dn rn -> routePaid dn rn 0 -> narrowSeed P v ->
 (38*p4 ef<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN false (S p) y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 u g (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN false ef g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 9++[(dn,rn,0)]) y1 (singleton (Pnx P) u) /\
  narrowSeed (Pnx P) u /\ readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 ef<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka P ef N D H Y O St Lk EP Ein R S0 A F L N0 Res Far.
 pose proof (irr_coverD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 9 ef z y0 _ false (S p) y mid H Y O St Lk EP Ein Res Far) as C.
 destruct (route_nineD dn rn ef 9 p y v R S0 A F L ltac:(lia) (le_n _) N0 C) as (z' & u & g & N1 & O' & V).
 destruct (irr_stackD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 9 z y0 _ false (S p) y false ef g z' mid
   H Y O St Lk EP (fun i Hi=>Ein i ltac:(fold N;lia)) V Res Far)
   as (w & y1 & dst & Run & Far2 & O2 & St2 & Y2 & Lo & Hi).
 exists w,y1,u,g,dst. split;[exact Run|]. split;[exact Far2|]. split;[exact O2|].
 split;[exact (stack_snoc _ _ _ _ _ _ _ St2 O')|]. exact (conj N1 (conj Y2 (conj Lo Hi))).
Qed.
Theorem irr_touch n d2 W U K FbN tail (l:rowsT) dn rn h z y0 p y v (mid:Q*tape) :
 let ka:=level n in let P:=dP dn in let e1:=lin3e242_limit.finalSize (PEof P) p in
 let N:=cnt l 1 in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 (singleton P v) -> linked l P (rowIn dn rn) 0 1 ->
 botP l P=Pnx (dP d2) ->
 (forall i, i<=N -> botF l (rowIn dn rn) (botU l 0+i)=childClock d2 (amK ka) (h+i)) ->
 RegA P -> spacing P p -> loneAdmission dn rn -> narrowSeed P v ->
 (38*p4 e1<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN false (S p) y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 g (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN true e1 g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 1) y1 (fresh (creditOf P rn v p)) /\
  strongPrice (dbHeight P p) (creditOf P rn v p) /\ present dn rn 1 (fresh (creditOf P rn v p)) /\
  readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 e1<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka P e1 N D H Y O St Lk EP Ein R S0 A N0 Res Far.
 pose proof (irr_coverD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 1 e1 z y0 _ false (S p) y mid H Y O St Lk EP Ein Res Far) as C.
 destruct (row_contactD dn rn e1 1 p y v R S0 A N0 (le_n _) (le_n _) C) as (Pr & T0 & Pres).
 destruct (irr_stackD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 1 z y0 _ false (S p) y true e1 _ _ mid
   H Y O St Lk EP (fun i Hi=>Ein i ltac:(fold N;lia))
   (ex_intro _ true (ex_intro _ e1 (ex_intro _ _ (ex_intro _ _ (conj T0 (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))
   Res Far) as (w & y1 & dst & Run & Far2 & O2 & St2 & Y2 & Lo & Hi).
 exists w,y1. eexists. exists dst. exact (conj Run (conj Far2 (conj O2 (conj St2 (conj Pr (conj Pres (conj Y2 (conj Lo Hi)))))))).
Qed.
End lin3i27_life.

Module lin3h12_join.
Import Znumtheory Zpow_facts lin3e201_law lin3e203_ret lin3e203_parent lin3e213_train lin3e216_room lin3e218_space lin3e532_budget lin3e93_sweep.
Local Open Scope nat_scope.
Lemma ample_room t z g : 20<=t -> sizeV t<=z -> lin3e218_space.ample z g ->
 needed t<=g /\ roomV t g.
Proof.
 intros P Z0 G.
 pose proof (frozen_bound _ P) as F.
 pose proof (compare_p4 (front t) z ltac:(unfold front,sizeV in *;lia)).
 pose proof (compare_p4 (sizeV t) z Z0).
 pose proof (four_pos z). pose proof (four_pos (sizeV t)).
 unfold lin3e218_space.ample in G. unfold frozenLen in F.
 assert (E:power (sizeV t)=(64*p4 (sizeV t))%Z).
 { unfold power. rewrite p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 3)%Z with 64%Z. lia. }
 unfold roomV. rewrite E. lia.
Qed.
Lemma credit_reserve res e E f : e+2<=E -> E+2<=res -> creditAt res e f -> (38*p4 E<=Z.of_nat f)%Z.
Proof.
 intros A B C. unfold creditAt,power in C.
 replace (4^Z.of_nat (e+3))%Z with (64*p4 e)%Z in C
   by (rewrite p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia;change (4^Z.of_nat 3)%Z with 64%Z;lia).
 pose proof (compare_p4 (S (S e)) E ltac:(lia)) as H1. pose proof (compare_p4 (S (S E)) res ltac:(lia)) as H2.
 rewrite !fourS in H1,H2. pose proof (four_pos e). lia.
Qed.
End lin3h12_join.

Module lin3h18_room.
Import lin3e83_law Znumtheory Zpow_facts lin3e221_loop lin3h05_origin lin3e137_cnt lin3e224_margin lin3e221_next.
Local Open Scope nat_scope.
Lemma exact_roomO o n Q :
 4<=level n -> (36*Z.of_nat Q+257+2*Z.of_nat (level n)<=pK (level n))%Z -> 8*Q+45<=lin3e137_cnt.kL (S n) -> roomAtO o n Q.
Proof.
 intros K H1 H2. unfold roomAtO,pairsO,indexO,countO. split.
 - unfold cntA.
   destruct o;cbn [lin3e368_origin.origin];destruct (Nat.even (S n));lia.
 - unfold lin3e224_margin.margin,smallIndex.
   destruct o;cbn [lin3e368_origin.origin];lia.
Qed.
End lin3h18_room.

Module lin3h24_nine.
Import Znumtheory Zpow_facts lin3e41_tow lin3e257_gate lin3e41_fin lin3e39_inst lin3e257_exit lin3e514_deficit lin3e34_tr lin3e525_tick lin3h22_values
 lin3e229_hit lin3e288_reserve lin3e271_full lin3h24_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma outR_three ka kc jc kk r n : lin3e257_gate.outR (d3K ka kc jc kk) r n=exitR lam3 (kap3K ka) r n.
Proof. unfold lin3e257_gate.outR. cbn [d3K dlam dkap]. rewrite lam3_T,kap3K_T. reflexivity. Qed.
Local Opaque exitR lam3 kap3K save train_cost.
Lemma hit_bounds P b c d : (2<=P)%nat -> 0<=b -> 0<=c -> 4*b<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P -> b<=d -> 4*d<=4^Z.of_nat P ->
 0<=hitY P b c d.
Proof.
 intros P2 B C Bu Cu O Du. pose proof (linear_quad P P2) as Lq.
 unfold hitY. set (q:=4^Z.of_nat P) in *.
 assert (0<=q*(d-b)) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Definition rowTwoState ka (tok:nat) : lst :=
 let C:=upstairs ka in
 let x1:=@amountAt true ka 1 in let x2:=@amountAt true ka 2 in let x3:=@amountAt true ka 3 in
 ([x3;4*x3-3*x2],sixGap C,Some (train_cost C (4*x2-3*x1) (4*x3-3*x2)),Some (save C (N.of_nat (tok-2)) x1 (4*x2-3*x1))).
End lin3h24_nine.

Module lin3h24_blank.
Import Znumtheory Zpow_facts lin3e233_mark lin3e233_train lin3e20_zone lin3e242_limit lin3e288_reserve lin3e525_tick lin3h24_nine.
Local Open Scope nat_scope.
Lemma exit_sizes (e C:nat) : e+3<=C ->
 let E:=e+S C+3 in let E2:=finalSize (PEof C) (E-1) in let p:=S (E-1+PEof C) in
 2*C+6<=p /\ p+4<=4*C+9 /\ lin3e233_mark.scales3 (S (4*C+8)) (E2-2) /\ E2=S (S (E2-2)) /\
 3+lin3e233_train.z3 (S (4*C+8)) (E2-2)=e+7*C+21 /\ E<=E2 /\ E2<=e+7*C+21.
Proof. intros H E E2 p. unfold lin3e233_mark.scales3,lin3e233_train.z3,p,E2,finalSize,PEof,E. lia. Qed.
Lemma two_state ka (tok:nat) :
 ([@lin3h22_values.amountAt true ka 3;(4*@lin3h22_values.amountAt true ka 3-3*@lin3h22_values.amountAt true ka 2)%Z],
  lin3e525_tick.sixGap (lin3e514_deficit.upstairs ka),
  Some (lin3e271_full.train_cost (lin3e514_deficit.upstairs ka) (4*@lin3h22_values.amountAt true ka 2-3*@lin3h22_values.amountAt true ka 1)%Z
     (4*@lin3h22_values.amountAt true ka 3-3*@lin3h22_values.amountAt true ka 2)%Z),
  Some (lin3e288_reserve.save (lin3e514_deficit.upstairs ka) (N.of_nat (tok-2)) (@lin3h22_values.amountAt true ka 1)
     (4*@lin3h22_values.amountAt true ka 2-3*@lin3h22_values.amountAt true ka 1)%Z))=rowTwoState ka tok.
Proof. reflexivity. Qed.
Import lin3e223_place lin3h15_e504_hist lin3e255_tick lin3e520_gaps lin3h16_e512_turn lin3h17_e512_turn lin3h17_limit lin3h18_touch lin3h18_cycle
 lin3h20_cycle.
Lemma ready_twelve ka (tok:nat) (z1 z2 z3:list lev) :
 5<=ka ->
 Rise (Pnx (upperP ka)) (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise (Pnx (upperP ka)) (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise (Pnx (upperP ka)) (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 @lin3h18_cycle.rowReady true ka 12 (@lin3h17_e512_turn.refund true ka 10).
Proof.
 intros K R1 R2 R3.

 pose proof (@lin3h18_call.refund_rich true ka 4 ltac:(lia) (lin3h17_limit.origin_five ka (2*4+3) ltac:(lia) ltac:(lia))) as Ri.
 rewrite call_amount in R1,R2,R3.
 destruct (@lin3h20_cycle.start_three true ka 6 _ (fresh tok) ltac:(lia) (lin3h17_limit.origin_five ka (2*6+3) ltac:(lia) ltac:(lia))
   ltac:(split;reflexivity) Ri) as (B0 & Y0).
 destruct (@lin3h18_cycle.cycle_rise true ka 6 _ _ z1 ltac:(lia) (lin3h17_limit.origin_five ka (2*6+7) ltac:(lia) ltac:(lia)) Y0 R1) as (B1 & Y1).
 replace (6+2) with 8 in B1,Y1 by reflexivity.
 destruct (@lin3h18_cycle.cycle_rise true ka 8 _ _ z2 ltac:(lia) (lin3h17_limit.origin_five ka (2*8+7) ltac:(lia) ltac:(lia)) Y1 R2) as (B2 & Y2).
 replace (8+2) with 10 in B2,Y2 by reflexivity.
 destruct (@lin3h18_cycle.cycle_rise true ka 10 _ _ z3 ltac:(lia) (lin3h17_limit.origin_five ka (2*10+7) ltac:(lia) ltac:(lia)) Y2 R3) as (_ & Y3).
 exact Y3.
Qed.
Lemma first_full ka : 5<=ka ->
 @lin3h18_cycle.rowReady true ka 12 (@lin3h17_e512_turn.refund true ka 10) ->
 exists h, lin3e558_action.fullRow (lin3e255_tick.root ka h h 3) (@lin3h15_e504_hist.due true ka 27) (@lin3h15_e504_class.writes true ka 27 14)
   (@lin3h16_e507_seq.fee true ka 12) (@lin3h16_e512_turn.far true ka 12 (@lin3h17_e512_turn.refund true ka 10)).
Proof.
 intros K (Ri & Or & _).
 exact (@lin3h18_call.call_row true ka 12 _ ltac:(lia)
   (lin3h17_limit.origin_five ka (2*12+3) ltac:(lia) ltac:(lia)) Ri Or).
Qed.
End lin3h24_blank.

Module lin3h24_exit.
Import Znumtheory Zpow_facts lin3r_rules lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e255_tick lin3e525_tick lin3h15_e505_step
 lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3e558_action lin3h22_values lin3h24_row lin3h24_nine.
Local Open Scope nat_scope.
Lemma amount_four ka : @amountAt true ka 4=
 lin3e525_tick.further (upperP ka) (@lin3h15_e505_pay.exitPay true ka 27 14) (@lin3h16_e507_seq.fee true ka 12)
   (@lin3h16_e512_turn.far true ka 12 (@lin3h17_e512_turn.refund true ka 10)).
Proof. unfold amountAt. reflexivity. Qed.
Lemma both_carry ka (tok:nat) e h G :
 5<=ka -> dP e=Pnx (upperP ka) ->
 fullRow (root ka h h 3) (@lin3h15_e504_hist.due true ka 27) (@lin3h15_e504_class.writes true ka 27 14) (@lin3h16_e507_seq.fee true ka 12) (@lin3h16_e512_turn.far true ka 12 G) ->
 G=@lin3h17_e512_turn.refund true ka 10 ->
 carries e [] (rowTwoState ka tok) [] (@amountAt true ka 4) ->
 carries (root ka h h 3) [e] (@frame true ka 27 (@lin3h16_e512_turn.lastRow true ka 12 G)) [rowTwoState ka tok] (@lin3h15_e504_hist.due true ka 27).
Proof.
 intros K E F EG C2. rewrite (@lin3h16_e512_turn.last_shape true). cbn [frame carries].
 split;[reflexivity|]. split;[exact F|]. split;[exact E|].
 change (dP (root ka h h 3)) with (upperP ka). unfold lin3e525_tick.lastPaid.
 rewrite (@last_out true ka 27 14 (PeanoNat.Nat.lt_le_incl 4 _ K) ltac:(lia)). subst G. rewrite amount_four in C2. exact C2.
Qed.
End lin3h24_exit.

Module lin3i25_sizes.
Import lin3e20_zone lin3e35_kap lin3e201_apply lin3e217_train lin3e218_return lin3e221_loop lin3e223_place lin3e224_cross lin3e225_path lin3e226_train
 lin3e226_space lin3e233_train lin3e233_mark lin3e240_guard lin3e242_limit lin3e521_scale.
Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales4 := lin3e240_guard.scales4.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation finalSize := lin3e242_limit.finalSize.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
Fixpoint rowP (C J:nat) : nat := match J with 0 => C | S i => Pnx (rowP C i) end.
Definition exitOf (C J E:nat) : nat := 3+z3 (S (rowP C J)) (E-2).
Definition touchOf (C J E:nat) : nat := finalSize (PEof (rowP C J)) (E-1).
Fixpoint farE (e C J:nat) : nat :=
 match J with 0 => e | S i => touchOf C i (exitOf C i (farE e C i)) end.
Definition farX (e C J:nat) : nat := exitOf C J (farE e C J).
Lemma farE_low e C J : e<=farE e C J.
Proof.
 induction J as [|J IH];[apply le_n|].
 change (farE e C (S J)) with (touchOf C J (exitOf C J (farE e C J))).
 unfold touchOf,exitOf,finalSize,z3,PEof. lia.
Qed.
Lemma farE_step e C J : 2<=e -> farE e C (S J)=farE e C J+3*rowP C J+9.
Proof.
 intro H. pose proof (farE_low e C J).
 change (farE e C (S J)) with (touchOf C J (exitOf C J (farE e C J))).
 unfold touchOf,exitOf,finalSize,z3,PEof. lia.
Qed.
Lemma farX_step e C J : 2<=e -> farX e C J=farE e C J+rowP C J+4.
Proof.
 intro H. pose proof (farE_low e C J). unfold farX,exitOf,z3. lia.
Qed.
(* Each row adds one more to the height than to the price. *)
Lemma farE_balance e C J : 2<=e -> farE e C J+C=e+rowP C J+J.
Proof.
 intro H. induction J as [|J IH];[cbn [farE rowP];lia|].
 rewrite (farE_step e C J H).
 change (rowP C (S J)) with (Pnx (rowP C J)). unfold Pnx. lia.
Qed.
Lemma farE_mono e C J : 2<=e -> farE e C J<=farX e C J /\ farX e C J<=farE e C (S J).
Proof.
 intro H. rewrite (farX_step e C J H),(farE_step e C J H). lia.
Qed.
Theorem exit_gap n :
 4*exitSize n+22*P0K (level n)+38=4*Pnx (upperP (level n)).
Proof.
 destruct (lin3e217_train.older_sizes n) as (_ & D & _).
 destruct (lin3e201_apply.sizes n) as (_ & W & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit,lin3e225_path.childP,lin3e224_cross.qHigh,
   lin3e221_loop.level,lin3e223_place.upperP,Pnx,lin3e218_return.depth,PK,lin3e197_dash.wide in *.
 cbv zeta in D. lia.
Qed.
Lemma exit_ten n : 10<=exitSize n.
Proof.
 destruct (lin3e226_space.exit_scale n) as (A & _ & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit. lia.
Qed.
Theorem level_rows n J : let e:=exitSize n in let C:=Pnx (upperP (level n)) in
 J+5<=5*P0K (level n) ->
 spacing (rowP C J) (farX e C J-1) /\ scales4 (PEof (rowP C J)) (farX e C J-1) /\
 scales3 (S (rowP C (S J))) (farE e C (S J)-2).
Proof.
 intros e C G. pose proof (exit_gap n) as Gap. pose proof (exit_ten n) as H.
 fold e C in Gap,H.
 pose proof (farE_balance e C J ltac:(lia)). pose proof (farE_low e C J).
 rewrite (farX_step e C J ltac:(lia)), (farE_step e C J ltac:(lia)).
 change (rowP C (S J)) with (Pnx (rowP C J)). unfold spacing,scales4,scales3,PEof,Pnx. lia.
Qed.
End lin3i25_sizes.

Module lin3i25_band.
Import lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3i25_sizes.
Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
Definition irrBand (n res:nat) : Prop :=
 farE (exitSize n) (Pnx (upperP (level n))) (level n-4)+3<=res.
End lin3i25_band.

Module lin3i27_grow.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3e221_loop lin3e532_budget lin3e93_sweep lin3h09_side lin3e560_gap lin3e233_train lin3e41_tow
 lin3e536_flow lin3e242_limit lin3e520_gaps lin3e226_space lin3h12_join lin3e508_dist lin3e20_zone lin3e223_place lin3h17_e512_turn lin3h22_values
 lin3e213_train lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed lin3h53_stack lin3i25_sizes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation present := lin3e570_row.present.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Lemma farX_pos e C J : 1<=farX e C J.
Proof. unfold farX,exitOf. lia. Qed.
Lemma far_touch e C J p : S p=farX e C J -> lin3e242_limit.finalSize (PEof (rowP C J)) p=farE e C (S J).
Proof.
 intro H. change (farE e C (S J)) with (touchOf C J (exitOf C J (farE e C J))).
 change (exitOf C J (farE e C J)) with (farX e C J). unfold touchOf. rewrite <-H. f_equal. lia.
Qed.
Lemma far_life e C J p : S p=farX e C J ->
 3+z3 (S (Pnx (rowP C J))) (p+PEof (rowP C J))=farX e C (S J).
Proof.
 intro H. unfold farX at 1. unfold exitOf. rewrite <-(far_touch e C J p H).
 change (rowP C (S J)) with (Pnx (rowP C J)). unfold lin3e242_limit.finalSize. f_equal. f_equal. lia.
Qed.
Lemma farX_up e C J : 2<=e -> S (farX e C J)<=farX e C (S J).
Proof.
 intro H. rewrite (farX_step e C (S J) H). pose proof (proj2 (farE_mono e C J H)). lia.
Qed.
Lemma farX_le e C J k : 2<=e -> farX e C J<=farX e C (J+k).
Proof.
 intro H. induction k as [|k IH];[rewrite Nat.add_0_r;apply le_n|].
 replace (J+S k) with (S (J+k)) by lia. pose proof (farX_up e C (J+k) H). lia.
Qed.
Lemma pow4_pos c : 1<=4^c.
Proof. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Local Opaque lin3h22_values.amountAt.
Section Tower.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Fixpoint baseT (i:nat) : Z :=
 match i with 0 => childClock d2 (amK ka) 0 | S j => childClock (dsc j) (baseT j) 0 end.
Definition lowD (i:nat) : ldat := match i with 0 => d2 | S j => dsc j end.
Definition lowR (i:nat) : Z := match i with 0 => amK ka | S j => baseT j end.
Lemma baseT_low i : baseT i=childClock (lowD i) (lowR i) 0.
Proof. destruct i;cbn [baseT lowD lowR];reflexivity. Qed.
Fixpoint rowsUp (i c:nat) : rowsT :=
 match c with 0 => [] | S c' => (dsc i,baseT i,3*4^c'-3)::rowsUp (S i) c' end.
Lemma rows_length c : forall i, length (rowsUp i c)=c.
Proof. induction c as [|c IH];intro i;[reflexivity|]. cbn [rowsUp length]. rewrite IH. reflexivity. Qed.
Lemma rows_cnt i c q : cnt (rowsUp i c) q=4^c*q.
Proof. rewrite cnt_len,rows_length. reflexivity. Qed.
Lemma rows_moved c : forall i, moved (rowsUp i c) 9++[(dsc (i+c),baseT (i+c),0)]=rowsUp i (S c).
Proof.
 induction c as [|c IH];intro i.
 - rewrite Nat.add_0_r. reflexivity.
 - cbn [rowsUp moved app]. replace (i+S c) with (S i+c) by lia. rewrite (IH (S i)). rewrite rows_cnt.
   cbn [rowsUp]. f_equal. f_equal. rewrite (Nat.pow_succ_r' 4 c). pose proof (pow4_pos c). lia.
Qed.
Definition irrGrown (FbN:N) (tail:side) (m y:nat) (c:Q*tape) : Prop :=
 let h:=3*4^m-3 in let D:=2*S (thirdDate h)+2 in
 exists z y0 v,
  lin3h09_side.irrFar n FbN false (farX e C (S m)) y tail (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y0 /\ stackOver (rowsUp 0 m) y0 (singleton (rowP C (S m)) v) /\
  narrowSeed (rowP C (S m)) v /\ readyK ka D.
Definition irrTouched (FbN:N) (tail:side) (m g:nat) (c:Q*tape) : Prop :=
 let h:=3*4^m-3+4^m in let D:=2*S (thirdDate h)+2 in
 exists z y1 tok,
  lin3h09_side.irrFar n FbN true (farE e C (S (S m))) g tail (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y1 /\ stackOver (moved (rowsUp 0 m) 1) y1 (fresh tok) /\
  strongPrice (farE e C (S (S m))-1) tok /\ present (dsc m) (baseT m) 1 (fresh tok) /\ readyK ka D.
Definition gapOK (f m y:nat) : Prop :=
 (Z.of_nat f-32*p4 (farX e C (S m))<=Z.of_nat y)%Z /\ y<=f.
Lemma pay_step res f E E' y : exitSize n<=E -> S E<=E' -> E'+3<=res -> creditAt res e f ->
 (Z.of_nat f-32*p4 E<=Z.of_nat y)%Z ->
 (38*p4 E'<=Z.of_nat y /\ Z.of_nat f-32*p4 E'<=Z.of_nat y-24*p4 E')%Z.
Proof.
 intros H0 H1 H2 Cr Lo.
 pose proof (lin3h12_join.credit_reserve res e (S E') f ltac:(lia) ltac:(lia) Cr) as R.
 rewrite fourS in R. pose proof (lin3e508_dist.quad_le (S E) E' H1) as Q. rewrite fourS in Q.
 pose proof (lin3e508_dist.quad_pos E). lia.
Qed.
End Tower.
End lin3i27_grow.

Module lin3ex6u_c_i27_grow.
Import Znumtheory Zpow_facts lin3e221_loop lin3e41_tow lin3e537_cross lin3e20_zone lin3e223_place lin3e42_fast lin3e583_four lin3e583_block lin3e570_row
 lin3e570_ready lin3i25_sizes lin3h53_stack lin3i27_grow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation rowRect := lin3x17_row.rowRect.
Section Tower.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation C := (Pnx (upperP (level n))).
Local Notation baseT := (lin3i27_grow.baseT n d2 dsc).
Local Notation baseT_low := (lin3i27_grow.baseT_low n d2 dsc).
Local Notation lowD := (lin3i27_grow.lowD d2 dsc).
Local Notation lowR := (lin3i27_grow.lowR n d2 dsc).
Local Notation rows := (rowsUp n d2 dsc).
Local Notation clock i := (childClock (lowD i) (lowR i)).
Local Notation input i := (rowIn (dsc i) (baseT i)).

(* Ten visits suffice even for the last stack. Earlier stacks use a
   prefix of the same run. The clocks agree independently of payment. *)
Definition towerOK (m:nat) : Prop :=
 dP (dsc m)=rowP C (S m) /\
 linked (rows 0 m) (dP (dsc m)) (input m) 0 10 /\
 botP (rows 0 m) (dP (dsc m))=Pnx (dP d2) /\
 (forall j, botF (rows 0 m) (input m) (botU (rows 0 m) 0+j)=clock 0 (3*4^m-3+j)) /\
 exists W U K, rowRect (dsc m) W (clock m) U K /\ 9<=U /\ 4<=K.

Lemma tower_start m : towerOK m ->
 RegA (dP (dsc m)) /\ routePaid (dsc m) (baseT m) 0 /\
 loneAdmission (dsc m) (baseT m) /\ initialBill (dsc m) (baseT m).
Proof.
 intros (_ & _ & _ & _ & W & U & K & R & HU & HK). rewrite (baseT_low m).
 split;[exact (proj1 (proj2 R))|]. split.
 - exact (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ _ R 0 ltac:(lia) ltac:(lia)).
 - split;[exact (lin3ex6u_c_h50_bridge.rect_lone _ _ _ _ _ R)|].
   exact (lin3ex6u_c_h50_bridge.rect_bill _ _ _ _ _ R ltac:(lia) ltac:(lia)).
Qed.

Variable m:nat.
Hypothesis H : forall i c, i+c=m ->
 dP (dsc i)=rowP C (S i) /\ (forall j, input i j=clock i j) /\
 exists W U K, rowRect (dsc i) W (clock i) U K /\
   13*4^c-4<=U /\ (13*4^c-4)/2<=K.

(* The same formula describes the bottom of an empty or nonempty stack. *)
Lemma bottom_rows i c : i+c=m ->
 botP (rows i c) (dP (dsc m))=rowP C (S i) /\
 forall j, botF (rows i c) (input m) (botU (rows i c) 0+j)=clock i (3*4^c-3+j).
Proof.
 intro E. destruct (H i c E) as (P & F & _). destruct c as [|c].
 - replace m with i by lia. exact (conj P F).
 - split;[exact P|]. intro j. cbn [rowsUp botF botU].
   rewrite (Nat.pow_succ_r' 4 c). pose proof (pow4_pos c).
   replace (lin3e565_seed.thirdDate (3*4^c-3)) with (3*(4*4^c)-3)
     by (unfold lin3e565_seed.thirdDate;lia). apply F.
Qed.

Lemma rows_linked c : forall i, i+c=m ->
 linked (rows i c) (dP (dsc m)) (input m) 0 10.
Proof.
 induction c as [|c IH];intros i E;[exact I|].
 destruct (H i (S c) E) as (P & _ & W & U & K & R & HU & HK).
 destruct (bottom_rows (S i) c ltac:(lia)) as (B & F).
 cbn [rowsUp linked]. split;[exact (proj1 (proj2 R))|]. split.
 - intros j Hj. rewrite rows_cnt in Hj. rewrite baseT_low.
   rewrite (Nat.pow_succ_r' 4 c) in HU,HK. pose proof (pow4_pos c).
   apply (lin3ex6u_c_h50_bridge.rect_paid _ _ _ _ _ R j);[lia|].
   eapply Nat.le_trans;[|exact HK]. apply Nat.div_le_lower_bound;lia.
 - rewrite P. exact (conj B (conj F (IH (S i) ltac:(lia)))).
Qed.

Theorem tower_rects : dP d2=C -> towerOK m.
Proof.
 intro P. destruct (H m 0 ltac:(lia)) as (E & _ & W & U & K & R & HU & HK).
 destruct (bottom_rows 0 m eq_refl) as (B & F).
 split;[exact E|]. split;[exact (rows_linked m 0 eq_refl)|].
 split;[rewrite P;exact B|]. split;[exact F|].
 exists W,U,K. exact (conj R (conj HU HK)).
Qed.
End Tower.
End lin3ex6u_c_i27_grow.

Module lin3ex6u_c_x06_w_i27_grow.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3e221_loop lin3e532_budget lin3e93_sweep lin3e41_tow lin3e521_scale lin3e242_limit lin3e226_space
 lin3e20_zone lin3e223_place lin3e565_seed lin3h53_stack lin3i25_sizes lin3i25_band lin3i27_grow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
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
 destruct (lin3ex6u_c_i27_grow.tower_start n d2 dsc m T) as (RA & Pay0 & LA & IB).
 destruct T as (EP & Lk & Bot & Clk & _). cbn [lowD lowR] in Clk.
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 rewrite <-Ep in Far. rewrite <-EP in St,NS,Sp.
 assert (EN:cnt (rowsUp 0 m) 9=9*4^m) by (rewrite rows_cnt;lia).
 pose proof (far_life e C (S m) p Ep) as EF. rewrite <-EP in EF.
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (lin3i27_life.irr_life n d2 W U K FbN tail (rowsUp 0 m) (dsc m) (baseT m) (3*4^m-3) z y0 p y v mid
   ltac:(rewrite EN;exact (conj K7 (conj Room (conj Lim (conj EP2 (conj R (conj HU HK)))))))
   Rd O St (linked_less _ _ _ _ 10 9 ltac:(lia) Lk) Bot
   (fun i _=>Clk i) RA Sp LA IB Pay0 NS
   ltac:(rewrite EF;exact Pay) Far) as (w & y1 & u & g & dst & Run & Far2 & O2 & St2 & NS2 & Rd2 & Lo & Hi).
 rewrite EF in Far2,Lo. rewrite EN in Far2,O2,Rd2.
 pose proof (rows_moved m 0) as RM. change (0+m) with m in RM. rewrite RM in St2.
 rewrite EP in St2,NS2. change (Pnx (rowP C (S m))) with (rowP C (S (S m))) in St2,NS2.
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
 destruct (lin3ex6u_c_i27_grow.tower_start n d2 dsc m T) as (RA & Pay0 & LA & IB).
 destruct T as (EP & Lk & Bot & Clk & _). cbn [lowD lowR] in Clk.
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 rewrite <-Ep in Far. rewrite <-EP in St,NS,Sp.
 assert (EN:cnt (rowsUp 0 m) 1=4^m) by (rewrite rows_cnt;lia).
 pose proof (far_touch e C (S m) p Ep) as EF. rewrite <-EP in EF.
 pose proof (pow4_pos m) as Pm.
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (lin3i27_life.irr_touch n d2 W U K FbN tail (rowsUp 0 m) (dsc m) (baseT m) (3*4^m-3) z y0 p y v mid
   ltac:(rewrite EN;exact (conj K7 (conj Room (conj Lim (conj EP2 (conj R (conj HU HK)))))))
   Rd O St (linked_less _ _ _ _ 10 1 ltac:(lia) Lk) Bot
   (fun i _=>Clk i) RA Sp LA NS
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
 7<=ka -> m0<=M -> (forall j, m0<=j<M -> lin3i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ towerOK j) ->
 lin3i27_life.lineOK n d2 W U K (3*4^M-3) (4^M) -> towerOK M -> ka<=5*P0K ka ->
 creditAt res e f -> irrBand n res -> gapOK f m0 y ->
 irrGrown FbN tail m0 y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrTouched FbN tail M g dst /\
  (Z.of_nat f-32*p4 (farE e C (ka-4))<=Z.of_nat g)%Z /\ g<=f.
Proof.
 intros M K7 HM H LM TM HP Cr Band GO G.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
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

Module lin3i37_row.
Import Znumtheory Zpow_facts lin3e27_geo lin3e41_tow.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation viable := lin3e664_prefix.viable.
Local Notation markedFrom := lin3e695_turn.markedFrom.
Local Notation compatible := lin3e579_class.compatible.
Theorem marked_age d r u i : LvD d -> compatible d -> dlam d=lamT i ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat -> markedFrom d r u.
Proof.
 intros D C L A. apply (lin3e695_turn.marked_later d r u D).
 - destruct C as (_ & _ & C). unfold lin3e573_order.capital,lin3e27_geo.vL in C. rewrite Z.add_comm. exact C.
 - apply (proj2 (lin3e579_age.youngest d r u D C)). unfold lin3e579_age.enoughAge. rewrite L.
   exact (lin3e579_speed.scale_age i (u-u/2) (dh d) (lin3e573_order.capital d r) A).
Qed.
Import Znumtheory Zpow_facts lin3e34_tr.
Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Theorem rect_viable e W x U K : rowRect e W x U K -> viable e (x 0%nat).
Proof.
 intro R. pose proof R as (D & RA & _ & Hl & HW & Hin & Hok & _).
 split;[exact D|]. split;[exact (proj1 RA)|]. split.
 - unfold lin3e573_order.capital. rewrite (lin3ex6u_c_h50_bridge.base_mass e W x U K R). exact HW.
 - pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
   assert (M':lin3h32_line.massG e W (lin3h32_line.cfL (dlam e) 0 0) (x 0%nat)) by (rewrite lin3h32_line.cf_zero;exact M).
   exact (proj1 (proj1 (Hok 0%nat 0%nat (x 0%nat) ltac:(lia) (Nat.le_0_l _) (Nat.le_0_l _) M'))).
Qed.
End lin3i37_row.

Module lin3i31_line.
Import lin3e83_law Znumtheory Zpow_facts lin3e92_crossz lin3h17_e546_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Lemma pk_closed ka : (1<=ka)%nat -> 3*lin3e83_law.pK ka=23*4^Z.of_nat ka-11.
Proof.
 intro K. pose proof (lin3e92_crossz.pK_l ka) as A. pose proof (lin3e92_crossz.uK_l ka K) as B.
 unfold lin3e83_law.uK in B. lia.
Qed.
Lemma root_safe ka Q : (4<=ka)%nat -> 37*Z.of_nat Q+2*Z.of_nat ka+177<=lin3e83_law.pK ka -> RL ka Q.
Proof. intros K H. exact (lin3h68_root.line_limit true ka Q K (lin3e547_bounds.safe_date ka Q K H)). Qed.
Lemma pow_split ka : (6<=ka)%nat -> 4^Z.of_nat ka=4096*Z.of_nat (4^(ka-6)).
Proof.
 intro K. rewrite Nat2Z.inj_pow. change (Z.of_nat 4) with 4.
 replace (Z.of_nat ka) with (6+Z.of_nat (ka-6)) at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
End lin3i31_line.

Module lin3x03_quiet.
Import lin3e257_budget lin3e544_head lin3h15_e504_class Znumtheory Zpow_facts lin3e223_place lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist
 lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3e34_tr lin3e525_tick lin3e259_index lin3h15_e505_clock
 lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3h18_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque due.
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
Theorem quiet_bill ka D G (z':list lev) t :
 5<=ka -> t<=3 -> (forall Q,Q<2*(D+2)+t -> rootLimit ka Q) -> rowReady ka D G ->
 let Q:=2*(D+2)+t in let v0:=startRow (D+2) (refund ka D) in let v:=quietRow ka (2*(D+2)) v0 t in
 match lastRow ka D G with
 | (m,_,Some g,_) => lvOf (upperP ka) (afterCarry (upperP ka) (due ka (2*D+3)) (writes ka (2*D+3) m) g)::z'
     =line ka (2*(D+2)) v0 z'
 | _ => False end /\
 bills ka (2*(D+2)) t (line ka (2*(D+2)) v0 z') (line ka Q v z') /\
 ordinary Q v /\ fundsAt ka Q v /\ solid (upperP ka) (writes ka Q (markerAt 2 Q)).
Proof.
 intros K T3 Hl (F & O & B). cbv zeta. assert (K6:5<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by (apply Hl;lia).
 destruct (regular_gate ka D G ltac:(lia) (at_four ka D (PeanoNat.Nat.lt_le_incl 4 _ K6) H3) F) as (_ & h & Pay).
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 pose proof O as Os. rewrite last_shape in O,B. rewrite last_shape.
 destruct (@lin3x03_u_e595_bills.split_tick LINE_ ka (2*D+3) _ _ _ _ z' ltac:(lia) O B
   ltac:(exists h,h,3;rewrite far_save;exact Pay)) as (B1 & Up).
 rewrite <-last_shape in Up,B1. rewrite restart_fields in Up,B1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in Up,B1,O1 by lia. replace (S (S D)) with (D+2) in Up,B1,O1 by lia.
 split;[cbv beta iota;replace (S (S D)) with (D+2) by lia;exact Up|].
 set (v0:=startRow (D+2) (refund ka D)) in *.
 assert (S1:forall Q v,rootLimit ka Q -> ordinary Q v -> solid (upperP ka) (writes ka (S Q) (markerAt 2 (S Q)))).
 { intros Q [[[m5 G5] a5] b5] H O2.
   apply (lin3x03_u_e595_bills.solid_less ka (S Q) (S m5));[|exact (lin3x03_u_e595_bills.next_solid ka Q m5 G5 a5 b5 K6 H O2)].
   pose proof (proj2 O2) as X. change (m5=markerAt 2 Q) in X. rewrite X. unfold markerAt.
   pose proof (Nat.Div0.div_le_mono (S Q+1) (Q+1+2) 2 ltac:(lia)).
   replace (Q+1+2) with (1*2+(Q+1)) in * by lia. rewrite Nat.div_add_l in * by lia. lia. }
 assert (G0:forall t,t<=3 -> (forall Q,Q<2*(D+2)+t -> rootLimit ka Q) ->
   bills ka (2*(D+2)) t (line ka (2*(D+2)) v0 z') (line ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t) z') /\
   ordinary (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t) /\ fundsAt ka (2*(D+2)+t) (quietRow ka (2*(D+2)) v0 t)).
 { clear t T3 Hl. intros t T3 Hl.
   refine (@lin3x03_u_e595_bills.priced_before LINE_ ka (2*(D+2)) t v0 z' _ z' ltac:(lia) Hl O1 B1 _).
   unfold v0. destruct t as [|[|[|[|t]]]];try lia;
     cbn [quietRow lin3h15_e525_plan.calls];
     repeat (exists z';split;[reflexivity|]);split;reflexivity. }
 destruct (G0 t T3 Hl) as (A1 & A2 & A3).
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|].
 destruct t as [|t].
 - rewrite Nat.add_0_r. replace (2*(D+2)) with (S (2*D+3)) by lia. exact (S1 _ _ H3 Os).
 - replace (2*(D+2)+S t) with (S (2*(D+2)+t)) by lia.
   destruct (G0 t ltac:(lia) (fun Q HQ=>Hl Q ltac:(lia))) as (_ & B2 & _).
   exact (S1 _ _ (Hl (2*(D+2)+t) ltac:(lia)) B2).
Qed.
(* The slot of the root row at date 4m+12+t0, t0 <= 3: the row restarted by the last call, t0 quiet visits later. *)
Definition cutRow (n m t0:nat) : lin3e257_budget.fields :=
 quietRow (lin3e221_loop.level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund LINE_ (lin3e221_loop.level n) (2*m+4))) t0.
End Line.
End lin3x03_quiet.

Module lin3e415_floor.
Import Znumtheory Zpow_facts lin3e27_geo lin3e39_inst lin3e39_sz lin3e302_slope lin3e302_pure lin3e305_poly lin3e311_factor lin3e42_fast.
Local Open Scope Z_scope.
Lemma weight_floor l x V p k :
 2<=l -> 1<=x -> 1<=V -> 0<=p -> k<=V ->
 (lamNext l-1)*x+spread l*((l-1)*(64*x-18*p-17)+10*k)
 <=2^20*x^3*l^3*lamNext l^2*V.
Proof.
 intros L X H P K.
 pose proof (lamNext_ge l L) as A.
 destruct (spread_size _ L) as [B C].
 assert (F:l^4<=lamNext l).
 { unfold lamNext. replace (l^4) with ((l*l)^2) by ring.
   apply Z.pow_le_mono_l;unfold muL;nia. }
 set (M:=lamNext l) in *.
 assert (E:(l-1)*(64*x-18*p-17)+10*k<=74*l*x*V).
 { assert (l*x<=l*x*V) by nia. nia. }
 assert (G:spread l*((l-1)*(64*x-18*p-17)+10*k)<=2368*M*x*V).
 { eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact B|exact E]|].
   eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[assert (0<l*x) by nia;nia|exact C]|].
   replace (32*l^3*(74*l*x*V)) with (2368*l^4*x*V) by ring.
   apply Z.mul_le_mono_nonneg_r;[lia|apply Z.mul_le_mono_nonneg_r;[lia|lia]]. }
 assert (J:(M-1)*x<=M*x*V) by
  (clear - A X H;replace (M*x*V) with (M*V*x) by ring;apply Z.mul_le_mono_nonneg_r;[lia|nia]).
 eapply Z.le_trans with (2369*M*x*V);[lia|].
 replace (2369*M*x*V) with (2369*x*1*M*V) by ring.
 clear - X L H A.
 apply Z.mul_le_mono_nonneg_r;[lia|].
 apply Z.mul_le_mono_nonneg.
 - rewrite Z.mul_1_r. lia.
 - apply Z.mul_le_mono_nonneg;[lia| |lia|apply (Z.pow_le_mono_r l 0);lia].
   apply Z.mul_le_mono_nonneg;[lia|lia|lia|].
   replace x with (x^1) at 1 by ring. apply Z.pow_le_mono_r;lia.
 - lia.
 - replace M with (M^1) at 1 by ring. apply Z.pow_le_mono_r;lia.
Qed.
Local Opaque factor lamNext.
Lemma link_floor P l k u r :
 RegA P -> 2<=l -> k<=vL l k u -> 1<=vL l k u ->
 vL (lamNext l) (kapLv l k P) r=factor P l*vL l k u ->
 4^Z.of_nat P<=r.
Proof.
 intros R L K V E.
 pose proof (kapLv_form l k P 0) as C. rewrite Z.mul_0_r,Z.add_0_r in C.
 rewrite <- (Z.sub_add_distr 0 4 (CONL P)),(lin3e237_budget.row_const P R) in C.
 replace (0-(18*Z.of_nat P+17-64*4^Z.of_nat P)) with
  (64*4^Z.of_nat P-18*Z.of_nat P-17) in C by ring. fold (spread l) in C.
 pose proof (weight_floor l (4^Z.of_nat P) (vL l k u) (Z.of_nat P) k L
   ltac:(apply (Z.pow_le_mono_r 4 0);lia) V ltac:(lia) K) as W.
 rewrite <-C in W.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (vL l k u) ltac:(lia) (factor_floor P l L)) as A.
 rewrite <-E in A. unfold vL at 2 in A.
 apply Z.mul_le_mono_pos_l with (lamNext l-1);[pose proof (lamNext_ge _ L);lia|lia].
Qed.
End lin3e415_floor.

Module lin3e415_join.
Import Znumtheory Zpow_facts lin3e39_inst lin3e20_zone lin3e38_lvk lin3e15_ucls lin3e40_x lin3e38_sz.
Local Open Scope Z_scope.
Lemma fifth_low P : RegSz P -> Z.of_N (RloG ucf3A (Pnx P))<=4^Z.of_nat P.
Proof.
 intros (B & _). pose proof (p4_lin P ltac:(lia)).
 unfold RloG,Pnx. change (ub ucf3A) with 3%N. lia.
Qed.
End lin3e415_join.
