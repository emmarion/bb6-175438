From L3 Require lin3e20_zone lin3e227_upper lin3e257_budget lin3e257_div lin3e257_measured lin3e271_full lin3e288_reserve lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_tow lin3e42_fast lin3e504_hist lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e584_plan lin3e584_row lin3e653_find lin3e659_bound lin3e663_rate lin3e669_origin lin3e714_train lin3e716_iter lin3e722_place lin3e722_price lin3e723_intro lin3e724_save lin3e724_tok lin3e725_tag lin3e729_caller lin3e729_ready lin3e729_row lin3e735_fee lin3e735_plain lin3e763_facts lin3f10_guard lin3f27_fold lin3f27_link lin3f59_rows lin3h101_row lin3h97_row lin3h97_scan lin3i09_fee lin3i12_fee lin3i12_keep lin3i12_rows lin3i38_kept lin3i41_prices lin3i42_link lin3i43_lean lin3i43_slots.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e227_upper lin3e257_measured lin3e504_hist lin3e659_bound lin3e669_origin lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e39_inst lin3e663_rate.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e42_fast lin3e722_price lin3e723_intro lin3e724_save lin3e724_tok lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e42_fast lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_slots lin3e570_block lin3e714_train lin3e725_tag lin3e722_price.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e257_budget.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e257_div.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e35_kap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter lin3e504_hist lin3e714_train lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e257_budget lin3e729_caller lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e20_zone lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e584_row.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e725_tag lin3e729_ready lin3e663_rate lin3f59_rows lin3e735_plain lin3f27_fold lin3e653_find lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e729_ready lin3e763_facts lin3e570_slots lin3e570_block lin3e722_price.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGap := lin3e566_stream.rowGap.
Lemma retreat_two i : 2<=retreat i.
Proof. destruct i as [|j];cbn [retreat];[lia|]. pose proof (Nat.pow_nonzero 4 j ltac:(lia)). lia. Qed.
Lemma profile_form k z a m :
 let d:=lin3e584_row.profile k z in let r:=lin3e584_plan.amount k z in let u:=limitAt d r m in
 1<=z -> k=z+a+6 -> 2*(8*k+64+8*S (S (S z)))<=u -> u<m -> (tollL (dP d)<=rowPrice d r u)%Z ->
 wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) ->
 lin3h97_row.rowOK d r u /\ lin3h97_scan.guardsW d r u (u/2) (m-u) /\
 pricesFit d r m (savedCount d r u (u/2) (m-u)) /\
 savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof.
 intros d r u Z1 Ek U0 J Toll H0 Last. assert (K:7<=k) by lia.
 pose proof (lin3f59_rows.profile_basic k z m K ltac:(lia)) as (_ & _ & Pl & _ & _ & Fund).
 change (plainRow d r) in Pl. change (forall i,i<u -> rowFund d r i) in Fund.
 pose proof (generated_facts k z a Z1 Ek) as F.
 destruct (proj1 (proj1 F)) as (P & Lm & C & _). fold d in P,Lm,C. unfold lin3e584_row.rowIndex in P,Lm,C.
 pose proof (ready_higher k z r a _ m K Ek F ltac:(intro H;exfalso;lia)) as Rd.
 cbv zeta in Rd. change (lin3e729_row.readyRow d r (S (S (S z))) u m) in Rd.
 pose proof (proj1 (proj2 (proj2 (Rd J)))) as Rp.
 pose proof (proj1 (lin3i43_lean.lean_any d r k (S (S (S z))) u K ltac:(lia) P Lm C Pl Rp U0)) as Cl.
 assert (U1:u-1<u) by (clear - U0;lia). assert (U3:3<=u) by (clear - U0;lia).
 refine (lin3i12_keep.row_form d r (S (S (S z))) u m Pl Rp Cl _ U3 J Rd (retreat_two _) Toll (Fund _ U1) H0 Last).
 rewrite P. pose proof (proj1 (regPL k (S (S (S (S z)))) ltac:(lia))). lia.
Qed.
Lemma guard_form mg d r u m (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> u<m ->
 lin3h97_row.rowOK d r u -> lin3h97_scan.guardsW d r u (u/2) (m-u) ->
 pricesFit d r m (savedCount d r u (u/2) (m-u)) -> 0<savedCount d r u (u/2) (m-u) ->
 lin3i42_link.botOKG (dP d) (FE,3) v ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=lin3e714_train.limit (dP d) ->
 lin3i42_link.rowGuardG mg d r u m v (fr,3) lo hi /\
 lin3i42_link.rowFrontG d r u m v (fr,3)=lin3i42_link.botG (FE,3) v.
Proof.
 intros R0 R1 J Ok Gd Pf Pos Bg Lo Hi. split.
 - unfold lin3i42_link.rowGuardG. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|].
   split;[exact Gd|]. split;[exact Pf|].
   destruct (savedCount d r u (u/2) (m-u)) as [|c] eqn:Ec;[exfalso;lia|].
   split;[unfold lin3i42_link.gapsOKG;cbn [fst snd];destruct fr;auto|].
   split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
   split;[|exact (conj Lo Hi)].
   replace (m-u) with (S (m-1-u)) by lia. exact Bg.
 - unfold lin3i42_link.rowFrontG. replace (m-u) with (S (m-1-u)) by lia. reflexivity.
Qed.
Lemma lift_le n : forall P, P<=lin3f27_fold.liftP n P.
Proof.
 induction n as [|n IH];intro P;cbn [lin3f27_fold.liftP];[lia|]. specialize (IH (Pnx P)). unfold Pnx in *. lia.
Qed.
Lemma limit_mono P Q : P<=Q -> lin3e714_train.limit P<=lin3e714_train.limit Q.
Proof. intro H. unfold lin3e714_train.limit. apply Nat.pow_le_mono_l. lia. Qed.
Local Transparent returnFields.
Lemma ret_cut d r j a : a<4 -> returnFields d r (thirdDate j+a)=lin3i38_kept.cutFields d r j a.
Proof.
 intro A. rewrite (lin3i09_fee.fields_at d r j a A).
 destruct a as [|[|[|[|a]]]];try reflexivity. exfalso. lia.
Qed.
Local Opaque returnFields.
Section Slots.
Variables (d:ldat) (r:Z) (j:nat).
Hypothesis R : RegA (dP d).
Hypothesis D4 : dP d mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
Lemma token_row : (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3h101_row.tokenGap (dP d) (rowGap d r j).
Proof.
 intro Pay. rewrite <-(lin3e570_block.kept_gap d r j L).
 unfold lin3e570_slots.keptAt,lin3e570_slots.feeAt,lin3e565_pass.returnGap,lin3e566_core.localDate.
 set (b:=rowPrice d r (S (5+4*j))). set (c:=rowPrice d r (S (S (5+4*j)))). set (x:=rowPrice d r (5+4*j+3)).
 exists (lin3e257_div.token (dP d) x (lin3e271_full.train_cost (dP d) b c)-2)%Z.
 split.
 - apply (lin3e724_tok.returned_band (dP d) b c x R D4);apply Pay;unfold thirdDate;lia.
 - rewrite Z2N.inj_sub by lia. reflexivity.
Qed.
Lemma word_any G a b : lin3h101_row.tokenGap (dP d) G -> earlyPrice (dP d) a -> earlyPrice (dP d) b ->
 lin3e723_intro.priceB (dP d) (lin3e288_reserve.save (dP d) G a b) /\
 lin3e723_intro.residueB (dP d) (lin3e288_reserve.save (dP d) G a b)=3.
Proof. intros (z & Rz & ->) Ea Eb. exact (lin3e724_save.saved_price (dP d) a b z R D4 Ea Eb Rz). Qed.
Theorem slot_none : (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j))=(FE,3).
Proof.
 intro Pay. destruct (lin3i12_rows.none_bottom d r j R D4 L Pay) as [F T]. rewrite F.
 split;[exact (conj T I)|reflexivity].
Qed.
Theorem slot_fee u : u=S (thirdDate (thirdLength u)) -> (forall i,1<=i<u -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r u) /\
 lin3i42_link.botG (FE,3) (returnFields d r u)=(FV,3).
Proof.
 intros Y Pay. destruct (lin3i12_fee.fee_alone d r u R D4 L Y Pay) as (n & y & F & B & Rn & _). rewrite F. split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact B].
 - cbn [lin3i42_link.botG fst snd]. rewrite Rn. reflexivity.
Qed.
Theorem slot_word : (forall i,1<=i<thirdDate j+2 -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j+2)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j+2))=(F1,3).
Proof.
 intro Pay. rewrite (ret_cut d r j 2 ltac:(lia)),(lin3i41_prices.fields_word d r j L).
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d r j)) by (apply token_row;intros i I;apply Pay;lia).
 assert (Ea:earlyPrice (dP d) (rowPrice d r (thirdDate j))) by (apply Pay;unfold thirdDate;lia).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 destruct (word_any _ _ _ Tk Ea Eb) as (Wp & Wr).
 split;[|reflexivity]. split;[reflexivity|]. split;[exact D4|].
 split;[exact (lin3e735_fee.middle_price (dP d) _ R D4 Eb)|].
 split;[exact Wp|]. split;[exact (proj1 (proj2 R))|exact Wr].
Qed.
Theorem slot_pair : (forall i,1<=i<thirdDate j+3 -> earlyPrice (dP d) (rowPrice d r i)) ->
 lin3i42_link.botOKG (dP d) (FE,3) (returnFields d r (thirdDate j+3)) /\
 lin3i42_link.botG (FE,3) (returnFields d r (thirdDate j+3))=(F1,3).
Proof.
 intro Pay. rewrite (ret_cut d r j 3 ltac:(lia)),(lin3i43_slots.fields_pair d r j L).
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d r j)) by (apply token_row;intros i I;apply Pay;lia).
 assert (Ea:earlyPrice (dP d) (rowPrice d r (thirdDate j))) by (apply Pay;unfold thirdDate;lia).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 assert (Ec:earlyPrice (dP d) (rowPrice d r (S (S (thirdDate j))))) by (apply Pay;unfold thirdDate;lia).
 destruct (word_any _ _ _ Tk Ea Eb) as (Wp & Wr).
 split;[|reflexivity]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (lin3e722_place.good_fee (dP d) _ _ R D4 Eb Ec)|].
 split;[exact Wp|]. split;[exact (proj1 (proj2 R))|exact Wr].
Qed.
End Slots.
Section RootPlus.
Variable k : nat.
Hypothesis K : 7<=k.
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Lemma plain_root : plainRow d r.
Proof.
 destruct (lin3e669_origin.bottom_ready k K) as [V A].
 split;[exact V|]. split.
 - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold Pnx. lia.
 - intro x. change (dlam (lowD k 3)) with (lamT 0). change (dkap (lowD k 3)) with (kapT k 0).
   exact (lin3e735_plain.tier_residue k 0 K x).
Qed.
End RootPlus.
