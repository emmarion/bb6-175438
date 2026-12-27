(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low
 e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e232_to_e493_land e259_to_i38_budget e30_to_e40_chk e318_to_e675_turn
 e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e499_to_e512_hit e51_to_e111_item e558_to_h89_step e565_to_exv_law e585_to_e684_depth e586_to_e762_edge e648_to_x93_return
 e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e687_to_x04_spent e697_to_h22_four e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo
 e724_to_f80_f23_bottom e725_space_to_space e734_to_i48_rear e735_to_xv5_poly e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e756_to_i22_rear
 e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step e84_to_zq_form f11_to_f80_f12_child f14_to_v07_marg f15_to_w59_price f17_to_h93_rows
 f29_to_v23_size f56_to_xe5_cut h68_to_x12_v_i40_rows i05_to_w59_pinchs i12_to_w12_guards i24_to_x05_three i47_to_v14_pinchs v04_band_to_bsite
 v14_to_v15_turn v19_to_w37_seed w14_to_x04_exits x04_to_zg_exit.
From L3 Require lin3f03_guard.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f55_class.
Import lin3e723_intro lin3e570_slots lin3e41_tow lin3e42_fast lin3f50_ten lin3e725_tag lin3e640_stop lin3f27_link lin3e714_train lin3f23_bottom
 lin3e734_prices.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX
 lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Lemma word_from_price D g : RegA D -> 128<=D -> priceB D g -> residueB D g=3 -> wordOK D g.
Proof.
 intros R L Pr Rs. unfold wordOK. cbv zeta.
 pose proof (fun q Q=>merged_word D g q R L Pr Rs Q) as H. cbv zeta in H.
 assert (Z0:0<=lin3e714_train.limit (2*D+1)) by lia.
 destruct (H 0 Z0) as (B & _ & N).
 split;[exact B|]. split;[|split;[exact (proj2 (proj1 (proj2 (H 0 Z0))))|exact N]].
 intros q Q. exact (proj1 (proj1 (proj2 (H q Q)))).
Qed.
Lemma ten_word d r : let P:=dP d in
 RegA P -> plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 128<=P -> lastPrices d r 3 ->
 wordOK P (savedAt d r 7 (keptAt d r 3)).
Proof.
 intros P R A M L LP. pose proof (ten_window d r A M LP) as Pay.
 destruct (from_previous d r 3 R (proj1 (proj2 A)) Pay) as (_ & Pb & Rb).
 exact (word_from_price P _ R L Pb Rb).
Qed.
End lin3f55_class.

Module lin3f68_rooms.
Import lin3e565_seed lin3e41_tow lin3f27_link lin3e716_iter lin3e565_tail lin3e257_budget lin3e729_quiet lin3e729_caller.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA
 Z.pow lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e653_find.limitAt.
Definition fshape (v:lin3e257_budget.fields) : bool*bool :=
 let '(_,_,a,b):=v in
 (match a with Some _=>true | None=>false end,match b with Some _=>true | None=>false end).
Definition stepShape (s:bool*bool) : bool*bool :=
 match s with (false,b)=>(true,b) | (true,false)=>(false,true) | (true,true)=>(false,false) end.
Fixpoint iterShape n s := match n with 0=>s | S a=>iterShape a (stepShape s) end.
Lemma next_shape d x v : fshape (localNext d x v)=stepShape (fshape v).
Proof. destruct v as [[[c G] [a|]] [b|]];reflexivity. Qed.
Lemma advance_shape d r n : forall h v,fshape (advanceFields d r h n v)=iterShape n (fshape v).
Proof.
 induction n as [|n IH];intros h v;[reflexivity|].
 cbn [advanceFields iterShape]. rewrite IH,next_shape. reflexivity.
Qed.
Lemma return_shape d r m :
 fshape (returnFields d r m)=iterShape (m-thirdDate (thirdLength m)) (false,false).
Proof. unfold returnFields. cbv zeta. rewrite advance_shape. reflexivity. Qed.
Local Opaque lin3e659_bound.wideMarker returnFields.
Lemma grow_end d r u : rowGrow d r u u=u/2+u/2+3*dP d+10.
Proof. unfold rowGrow. rewrite Nat.sub_diag. cbn [savedCount]. lia. Qed.
End lin3f68_rooms.

Module lin3i29_keep.
Import lin3e565_seed lin3e41_tow lin3e227_upper lin3e570_row lin3e659_bound lin3e729_caller lin3e318_three lin3e695_edge lin3e663_rate lin3f58_keep
 lin3f57_rear lin3e565_tail lin3e729_row.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA
 Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields lin3f27_link.botMg lin3e653_find.limitAt.
Lemma shape_mod d r u : 9<=u ->
 lin3f68_rooms.fshape (returnFields d r u)=lin3f68_rooms.iterShape ((u-9) mod 4) (false,false).
Proof.
 intro U. rewrite lin3f68_rooms.return_shape. f_equal. unfold thirdLength,thirdDate.
 pose proof (Nat.div_mod (u-9) 4 ltac:(lia)). lia.
Qed.
End lin3i29_keep.

Module lin3v22_rows.
Import lin3e41_tow lin3e221_loop lin3e699_guard lin3e38_lvl lin3e20_zone lin3e584_row lin3e729_caller lin3f34_rows lin3f27_fold lin3f68_rooms
 lin3f27_link lin3v19_hbot.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ lin3e653_start.horizonX
 lin3e653_start.horizonY lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt
 lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Fixpoint rowsScale P (ws:list rowD) : Prop :=
 match ws with []=>True | (d,r,u,m,v)::ws'=>dP d=P /\ rowsScale (Pnx P) ws' end.
Lemma le_liftP n : forall P,P<=liftP n P.
Proof.
 induction n as [|a IH];intro P;[apply le_n|]. cbn [liftP]. pose proof (IH (Pnx P)). unfold Pnx in *. lia.
Qed.
Lemma mg_range ws : forall mg,(mg<=rowsMg mg ws<=mg+2*Z.of_nat (length ws))%Z.
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intro mg;[cbn;lia|].
 cbn [rowsMg length]. pose proof (botMg_bound v) as B. pose proof (IH (mg+botMg v)%Z). lia.
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Lemma mod_shift u : 9<=u -> (u-9) mod 4=match u mod 4 with 0=>3 | S c=>c end.
Proof.
 intro U. pose proof (Nat.div_mod_eq u 4) as E. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as B.
 revert E B. generalize (u/4),(u mod 4). intros a c E B.
 destruct c as [|c].
 - symmetry. apply (Nat.mod_unique (u-9) 4 (a-3) 3);lia.
 - symmetry. apply (Nat.mod_unique (u-9) 4 (a-2) c);lia.
Qed.
Lemma kind_shape d r u : 9<=u ->
 lin3f68_rooms.fshape (returnFields d r u)=
 match u mod 4 with 1=>(false,false) | 2=>(true,false) | 3=>(false,true) | _=>(true,true) end.
Proof.
 intro U. rewrite (lin3i29_keep.shape_mod d r u U),(mod_shift u U).
 pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as B.
 destruct (u mod 4) as [|[|[|[|c]]]];[reflexivity|reflexivity|reflexivity|reflexivity|lia].
Qed.
End lin3v22_rows.

Module lin3v23_rows.
Import lin3e565_seed lin3e570_block lin3e722_price lin3e41_tow lin3e42_fast lin3e221_loop lin3r_rules lin3e671_law lin3e223_place lin3e35_kap
 lin3e699_guard lin3f01_site lin3f10_guard lin3e714_train lin3e707_token lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source lin3e668_law
 lin3e20_zone lin3e756_wide lin3e584_row lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end
 lin3f18_sweep lin3f56_shape lin3e570_row lin3e659_bound lin3e729_caller lin3f56_rear lin3f56_lean lin3e716_iter lin3e318_three lin3e566_law
 lin3e41_fin lin3e768_choose lin3f58_third lin3f59_rows lin3e684_depth lin3f34_rows lin3f57_rear lin3f27_fold lin3e653_start lin3e565_tail
 lin3e640_stop lin3e762_edge lin3e735_train lin3e735_read lin3e725_tag lin3f02_site lin3f34_entry lin3f50_ten lin3f55_class lin3f63_eight
 lin3f68_rooms lin3f27_link lin3f49_tail lin3i30_top lin3v19_hbot lin3v22_rows lin3w07_rows.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow
 wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Lemma word_slot_returned d r u :
 let P:=dP d in
 RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 9<=u -> u mod 4=3 ->
 (forall i,i<u -> rowFund d r i) ->
 lin3v23_rowt.wordSlot P (returnFields d r u).
Proof.
 intros P R A M U9 U4 Fund.
 pose proof (proj1 (proj2 A)) as D. fold P in D.
 pose proof (proj1 (proj2 (proj1 (proj1 A)))) as Lm.
 set (j:=thirdLength u).
 assert (Y:u=thirdDate j+2).
 { unfold j,thirdLength,thirdDate. pose proof (Nat.div_mod (u-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). pose proof (Nat.div_mod u 4 ltac:(lia)).
   revert H H0 H1. rewrite U4. generalize ((u-9)/4),((u-9) mod 4),(u/4). intros. lia. }
 assert (Pay:forall i,1<=i<thirdDate j+2 -> earlyPrice P (rowPrice d r i)).
 { intros i I. destruct (lin3e570_block.price_bounds _ _ _ (Fund i ltac:(lia))) as [L0 U0].
   split;[exact L0|]. split;[lia|].
   exact (lin3e725_tag.plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)). }
 destruct (lin3i49_form.slot_word d r j R D Lm Pay) as [OK _].
 pose proof (lin3i49_form.ret_cut d r j 2 ltac:(lia)) as E.
 rewrite (lin3i41_prices.fields_word d r j Lm),<-Y in E.
 rewrite <-Y,E in OK. destruct OK as (_ & _ & Pa & Pb & Ch & Rb).
 unfold lin3v23_rowt.wordSlot. do 3 eexists. split;[exact E|]. exact (conj Pa (conj Pb (conj Ch Rb))).
Qed.
Theorem tie_guard4 mg d r u fr lo hi :
 let P:=dP d in
 rOK mg -> rOK (mg+2) -> RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z ->
 9<=u -> (forall i,i<u -> rowFund d r i) ->
 ((u mod 4=3 /\ afterGaps fr (u/2)=F1) \/ (u mod 4=0 /\ afterGaps fr (u/2)<>FV)) ->
 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+u/2 -> hi+(u/2+u/2+3*P+10)+3<=limit P ->
 lin3v23_rowt.rowGuardT mg d r u u (returnFields d r u) fr lo hi.
Proof.
 intros P R0 R2 R A M U9 Fund Cs Lo Mid Hi.
 pose proof (proj1 (proj1 R)) as L976. pose proof (proj1 (proj2 A)) as D. fold P in D.
 unfold lin3v23_rowt.rowGuardT. cbv zeta. cbn [savedCount]. fold P.
 split;[reflexivity|]. split;[exact R0|]. split;[exact R2|]. split;[lia|].
 split;[exact (lin3e735_train.original_prices d r u A ltac:(lia) (lin3e735_read.marker_room d R M) (Fund (u-1) ltac:(lia)))|].
 split;[|exact (conj Lo (conj Mid Hi))].
 destruct Cs as [(U4 & Fa)|(U4 & Fa)].
 - left. split;[exact Fa|]. split;[exact D|]. exact (word_slot_returned d r u R A M U9 U4 Fund).
 - pose proof (pair_slot_returned d r u R A M U9 U4 Fund) as PS. fold P in PS.
   unfold lin3v23_rowt.tieSlot.
   destruct (afterGaps fr (u/2));[right;right;split;[reflexivity|exact PS]|right;left;split;[reflexivity|split;[exact D|exact PS]]|congruence].
Qed.
Definition rowDec4 (w:rowD) fr : Prop :=
 let '(d,r,u,m,v):=w in
 9<=u /\
 ((m=u /\ (frontFits (afterGaps fr (u/2)) u \/
           ((u mod 4=3 /\ afterGaps fr (u/2)=F1) \/ (u mod 4=0 /\ afterGaps fr (u/2)<>FV))))
  \/ (u<m /\ rapid d /\ clearOK d r u /\ shortKeep d r u (m-u))).
Fixpoint rowsDec4 fr (ws:list rowD) : Prop :=
 match ws with
 | []=>True
 | (d,r,u,m,v)::ws'=>rowDec4 (d,r,u,m,v) fr /\ rowsDec4 (lin3v23_rowt.rowFront4 d r u m v fr) ws'
 end.
Lemma rows_dec4 ws : forall (mg:Z) P fr lo hi,
 (1<=mg)%Z -> (mg+2*Z.of_nat (length ws)+2<=mg+2*Z.of_nat (length ws)+2)%Z ->
 64<=lo -> Z.to_nat (mg+2*Z.of_nat (length ws)-536870912)+(liftP (length ws) P+37)<=lo -> hi+rowsGrow ws+3<=limit P ->
 rowsScale P ws -> List.Forall lin3f59_rows.basicRow ws ->
 rowsDec4 fr ws -> lin3v23_rowt.rowsOK4 mg P fr lo hi ws.
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros mg P fr lo hi M1 M2 L64 Fl Ce Sc Bs Dc;[exact I|].
 inversion Bs as [|? ? B1 B2];subst.
 cbn [lin3v23_rowt.rowsOK4 rowsScale rowsDec4 length rowsGrow liftP] in *.
 destruct Sc as [EP Sc]. destruct Dc as [(U9 & Dc0) Dc]. subst P.
 pose proof (botMg_bound v) as B.
 pose proof (le_liftP (length ws) (Pnx (dP d))) as LL.
 destruct B1 as (V & R & A & M & L & F).
 assert (R0:rOK mg) by (unfold rOK;lia). assert (R2:rOK (mg+2)) by (unfold rOK;lia).
 split;[reflexivity|]. split.
 - destruct Dc0 as [(Em & [Ff|Tie])|(J & Rp & Cl & Kp)].
   + left. left. apply lin3f56_rear.row_plain,lin3f57_rear.row_plain2. unfold lin3f57_rear.rowPlain2.
     refine (conj V (conj R0 (conj R2 (conj R (conj A (conj M (conj L (conj U9 (conj F (conj L64 (or_introl _))))))))))).
     subst m. rewrite lin3f68_rooms.grow_end in Ce. split;[reflexivity|]. split;[exact Ff|].
     split;[clear -Fl LL;lia|clear -Ce;lia].
   + right. subst m. rewrite lin3f68_rooms.grow_end in Ce. rewrite V.
     apply (tie_guard4 mg d r u fr lo hi R0 R2 R A M U9 F Tie L64);[clear -Fl LL;lia|clear -Ce;lia].
   + assert (Fr:afterGaps fr (wideMarker d r (m-1))<>FV).
     { destruct Kp as (_ & _ & _ & _ & _ & Mk). destruct (Mk (m-u-1) ltac:(lia)) as [Pos _].
       replace (u+(m-u-1)) with (m-1) in Pos by lia.
       destruct (wideMarker d r (m-1));[inversion Pos|]. destruct fr;discriminate. }
     destruct (Nat.eq_dec (u mod 4) 0) as [Q|Q].
     * left. right. rewrite V.
       destruct (lin3f56_lean.lean_triple d r u A Rp ltac:(lia) Cl) as (Hp & Hm & He).
       pose proof (lin3f57_rear.guards_from_keep d r u (m-u) A Rp (lin3e735_read.marker_room d R M) ltac:(lia) (F (u-1) ltac:(lia)) Kp) as Gd.
       apply (pair_cut_guard mg d r u m fr lo hi R0 R2 R A M L U9 J F Q Hp Hm He Gd Fr L64);[clear -Fl LL;lia|clear -Ce;lia].
     * left. left. apply lin3f56_rear.row_plain,lin3f57_rear.row_plain2. unfold lin3f57_rear.rowPlain2.
       refine (conj V (conj R0 (conj R2 (conj R (conj A (conj M (conj L (conj U9 (conj F (conj L64 (or_intror _))))))))))).
       split;[exact J|]. split;[exact Q|]. split;[exact Rp|]. split;[exact Cl|]. split;[exact Kp|].
       split;[exact Fr|split;[clear -Fl LL;lia|clear -Ce;lia]].
 - apply IH;[(clear - B M1;lia)|(clear;lia)|exact L64|clear -Fl B;lia| |exact Sc|exact B2|exact Dc].
   pose proof (lin3f27_link.limit_mono (dP d) (Pnx (dP d)) ltac:(unfold Pnx;lia)) as LM. clear -Ce LM. lia.
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
End lin3v23_rows.

Module lin3x04_stop.
Import lin3e221_loop lin3e20_zone lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e787_stop lin3e699_guard lin3e699_pin lin3e705_end
 lin3f01_guard lin3e659_bound lin3e716_iter lin3e787_visit lin3e504_hist lin3e714_train lin3e707_token lin3e696_law lin3e715_saved lin3f18_sweep
 lin3f16_older lin3v19_hbot lin3x04_pass lin3x04_exits.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured rearAfter lin3e653_start.horizonX lin3e712_rest.previousGaps lastTurn
 lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Theorem stop_of_exit n mode hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 trailExit n mode hh cb -> 4<=turnsLeft (S n) hh ->
 childStopH n mode hh cb.
Proof.
 intros k q K7 C0 Lm Choice Gap Ex U4 U h a t g R Fb u m base Seed TD Pay. destruct (Ex _ h a t g R Fb TD Pay) as (-> & e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 pose proof (lin3x04_seed.seed_sweep_pos k U u m base K7 Lm Choice Gap Seed) as Sw. split;[reflexivity|]. split;[exact (proj1 Sw)|]. split;[exact (proj1 (proj2 Sw))|].
 refine (lin3zg_exit.exit_sweep n u m hh cb _ base _ o1 l1 e0 w c x _ K7 C0 Lm U4 Sw _ Run Mg Cc Sz I). unfold lastRear. rewrite Seed. reflexivity.
Qed.
Lemma turns_any6 n z hh :
 let k:=level n in let q:=lastTurn k in
 k=z+6 -> hh<=20+4*q -> 4<=turnsLeft (S n) hh.
Proof.
 intros k q Ek Hh.
 pose proof (lin3v15_turn.turns_four_any6 n z Ek) as U. unfold lin3v08_fold.uT in U. fold k q in U.
 unfold turnsLeft in *.
 refine (Nat.le_trans _ _ _ U (Nat.Div0.div_le_mono _ _ 2 _)). lia.
Qed.
Lemma turns_any n z hh :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> hh<=20+4*q -> 4<=turnsLeft (S n) hh.
Proof.
 intros k q Ek Hh.
 pose proof (lin3v15_turn.turns_four_any n z Ek) as U. unfold lin3v08_fold.uT in U. fold k q in U.
 unfold turnsLeft in *.
 refine (Nat.le_trans _ _ _ U (Nat.Div0.div_le_mono _ _ 2 _)). lia.
Qed.
Theorem child_stop_merge n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3v04_band.fullBand k q -> rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n MergeTwo (20+4*q) (3*PK k+8).
Proof.
 intros k q Ek K4 B Choice Gap. assert (K7:7<=k) by lia.
 pose proof (turns_any n z (20+4*q) Ek (le_n _)) as U4.
 refine (stop_of_exit n MergeTwo (20+4*q) (3*PK k+8) K7 ltac:(fold k;lia) _ Choice Gap (merge_exit n K7 K4 B U4) U4).
 apply (lin3i09_last.two_marker k q (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl).
 pose proof (proj1 B) as X. cbv zeta in X.
 assert (M0:(0<=lin3e699_pin.measured k q)%Z).
 { destruct (Z_le_gt_dec 0 (lin3e699_pin.measured k q)) as [H|H];[exact H|].
   pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). exfalso. destruct B as [_ B2]. cbv zeta in B2. lia. }
 lia.
Qed.
End lin3x04_stop.

Module lin3w32_cthree.
Import lin3e221_loop lin3b2_rle lin3e20_zone lin3e712_rest lin3e220_choice lin3e223_token lin3e223_place lin3e35_kap lin3e700_space lin3e787_stop
 lin3e699_guard lin3e705_end lin3e709_walk lin3f01_site lin3f01_guard lin3f10_guard lin3e714_reserve lin3e707_cost lin3e213_train lin3e216_room
 lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e707_token lin3f11_child lin3e93_sweep lin3x04_pass lin3x04_exits.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem three_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossThree -> tailArith k q CrossThree -> 4<=turnsLeft (S n) (20+4*q) ->
 trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 Stop Ar U4. unfold trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 set (p:=2*PK k+3).
 pose proof (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room. fold k q in Room.
 pose proof (last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 destruct (turn_facts n q Room) as (_ & J & _).
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v16_threes.three_price n q s mm (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res.
 change (S (2+(3+2*(q+2)))) with (2+S (3+2*(q+2))) in Hg.
 rewrite J in HR,Hg,Rg,Cg,Bc,Cr,Res.
 set (i:=20+8*(q+2)) in *. set (d:=3+2*(q+2)) in *.
 set (w:=lowerGap k i d (bigToken s mm)) in *.
 set (cr:=N.of_nat (residueM k (i+2) (2+S d) w)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (Eh:h=18+4*q+2) by lia. assert (Eh2:h=20+4*q) by (clear - Eh Hh q; lia). subst t. rewrite <-Hg in Rg,Cg.
 rewrite <-Eh2 in U4.
 destruct (lin3v16_three.three_series n q g Room Room2 Stop Ar Pay) as (Ser & U1 & Sm & A4 & Xa & N0).
 fold k in Ser. fold d in Ser,Sm. rewrite <-Eh in Ser,Sm. rewrite <-Ea in Ser.
 set (u:=turnsLeft (S n) h) in *. set (b:=lastSide false u).
 destruct (child_entered n h a (S d) g R Fb K7 K4 Ser ltac:(lia) U4 Sm Pay Cg)
   as (e & w0 & c & obj & len & Run & Mg & Cc & Sz & I).
 fold k u b in Run,Mg,Cc,Sz,I. rewrite Rg in Cc.
 assert (HI:den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { rewrite HR. unfold cr. exact (lin3f15_child.older_item k _ O). }
 pose proof (count_small n) as Cs. fold k in Cs.
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Ub:u<=P0K k) by (clear - Big Cs Hh Sm d k q u; lia). assert (Tb:S d<=P0K k) by (clear - Big Cs Room2 d k q; lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;(clear - Big k; lia)).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by (clear - k; lia).
 assert (Lim:w0+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear -Sz Mu Mv Tb Sq. destruct b;nia. }
 assert (Qc:w0+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear -Sz Mu Mv Tb Sq. destruct b;nia. }
 pose proof (small_cost (P0K k) w0 ltac:((clear - Big k; lia)) ltac:(lia)) as V0.
 pose proof (small_cost (P0K k) (w0+p) ltac:((clear - Big k; lia)) ltac:((clear - Qc k p; lia))) as V1.
 pose proof (small_cost (P0K k) (w0+p+1) ltac:(lia) ltac:((clear - Qc k p; lia))) as V2.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe k; lia))) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;(clear - Big PKe UPe k; lia))) as Cu.
 destruct Cr as (Clo & Chi). change (2*PK k+3) with p in Bc,Clo,Chi,Res.
 assert (Hc:if b then (c=3 \/ c=5) /\ margin 18 (p4 (upperP k)) K1 1 w0 c e
            else c=3 /\ margin 18 (p4 (upperP k)) KE 0 w0 c e).
 { destruct b.
   - split;[destruct Cc as [->|(_ & ->)];[left|right];reflexivity|exact Mg].
   - split;[destruct Cc as [->|(X & _)];[reflexivity|discriminate]|exact Mg]. }
 destruct (frozen_entryM 18 (upperP k) (PK k) b w0 c e cr
   ltac:(unfold rOK;lia) ltac:((clear - Big PKe UPe k; lia)) ltac:(fold p;lia) ltac:(destruct b;(first [clear - Big Cc Hc PKe Sz U4 d k q u; lia | clear - Big PKe Sz U4 d k q u; lia | lia])) ltac:(fold p;exact Lim)
   ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) Hc) as (e2 & E & Mf).
 fold p in Mf. rewrite Res in Mf.
 split;[exact Eh2|].
 exists e2,(if b then w0+p+4 else w0+p+2),3,(if b then XV else XK). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vitemVC_okL _ _ _ E))|].
 split;[destruct b;exact Mf|]. split;[left;reflexivity|].
 split;[clear -Sz Tb PKe;unfold p;destruct b;lia|].
 rewrite I,HI. reflexivity.
Qed.
End lin3w32_cthree.

Module lin3w32_cstop.
Import lin3e221_loop lin3e671_law lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_guard lin3e659_bound lin3e504_hist lin3e696_law lin3f18_sweep
 lin3v19_hbot.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e716_iter.rearAfter lin3e653_start.horizonX
 lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Theorem child_stop_three n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> chooseStop k q=CrossThree -> tailArith k q CrossThree ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStopH n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q Ek K4 Stop Ar Lm Choice Gap. assert (K7:7<=k) by lia.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek (le_n _)) as U4.
 exact (lin3x04_stop.stop_of_exit n CrossThree (20+4*q) (3*PK k+8) K7 ltac:(fold k;lia) Lm Choice Gap (lin3w32_cthree.three_exit n K7 K4 Stop Ar U4) U4).
Qed.
End lin3w32_cstop.
