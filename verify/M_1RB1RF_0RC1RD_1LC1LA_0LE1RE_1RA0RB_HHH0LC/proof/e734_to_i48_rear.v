(* 7 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From L3 Require Import d0_to_e12_ret e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e232_to_e493_land e239_to_e506_start e259_to_i38_budget e26_to_e485_digits e27_to_e38_up
 e289_to_f80_f31_ten e30_to_e40_chk e343_to_e695_law e39_to_w08_pow e426_to_f44_endv e445_to_i49_final e448_to_f23_slots e450_to_xi2_site
 e491_to_e706_join e51_to_e111_item e522_to_e566_weight e558_to_h89_step e586_to_e762_edge e619_to_zh0_arrive e648_to_x93_return e674_to_i47_put
 e687_to_x04_spent e713_to_e722_cap e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e735_to_xv5_poly e736_to_x05_slot e74_to_e196_spill
 e786_to_v10_fold f17_to_h93_rows.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e734_prices.
Import lin3e42_fast lin3e723_intro lin3e722_place lin3e41_tow lin3e565_pass lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok
 lin3e724_save lin3e725_tag.
Local Opaque lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend lin3e257_div.token rowPrice lin3e271_full.train_cost
 lin3e93_sweep.p4.
Definition paidWindow d r h :=
 forall i, h<i<h+7 -> earlyPrice (dP d) (rowPrice d r i).
Lemma from_previous d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 -> paidWindow d r h ->
 priceA P (feeAt d r (h+4)) /\
 priceB P (savedAt d r (h+4) (keptAt d r h)) /\
 residueB P (savedAt d r (h+4) (keptAt d r h))=3.
Proof.
 intros P R D Pay. split.
 - exact (good_fee P _ _ R D (Pay (S (h+4)) ltac:(lia)) (Pay (S (S (h+4))) ltac:(lia))).
 - pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
      (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as B.
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2).
   rewrite <-Z2N.inj_sub by lia.
   exact (saved_price P _ _ _ R D (Pay (h+4) ltac:(lia)) (Pay (S (h+4)) ltac:(lia)) B).
Qed.
Lemma paid_window d r h :
 plainRow d r -> (4*dM d<=4^Z.of_nat (dP d))%Z ->
 (forall i,h<i<h+7 -> rowFund d r i) -> paidWindow d r h.
Proof.
 intros A M F i I.
 destruct (price_bounds _ _ _ (F i I)) as [L U].
 split;[exact L|]. split;[lia|].
 exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
End lin3e734_prices.

Module lin3e737_size.
Import lin3e42_fast lin3e38_sz lin3e722_cap lin3e722_gap lin3e722_price lin3e9_inv lin3e227_upper lin3e271_full lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
Lemma half_cap P :
 2048*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (2*P+6).
Proof.
 rewrite p4_eq. replace (Z.of_nat (2*P+6)) with (6+(Z.of_nat P+Z.of_nat P)) by lia.
 rewrite !Z.pow_add_r by lia. change (4^6) with 4096.
 pose proof (Z.square_nonneg (4^Z.of_nat P)). unfold Z.square in *. lia.
Qed.
Lemma small_charge P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 Z.of_N (train_cost P b c)<=p4 (2*P+6).
Proof.
 intros R D (B & U & Digit) (C & V & _).
 pose proof (proj1 R) as L.
 destruct (paid_band _ _ _ _ b c (A_big P L) (L_A _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (og_full P R) B U C V) as [J H].
 pose proof (half_cap P). pose proof (A_big P L).
 unfold train_cost,gz,tollL. rewrite (Z2N.id _ J).
 rewrite (KR_R _ L) in H|-*. rewrite (UK_R _ L). rewrite Z2N.id by lia. lia.
Qed.
End lin3e737_size.

Module lin3e737_slots.
Import lin3e20_zone lin3e42_fast lin3e727_six lin3e41_tow lin3e525_tick lin3e570_row lin3e570_quiet lin3e570_slots lin3e729_quiet lin3e136_foldv
 lin3e734_prices lin3e557_fields lin3e737_size lin3e737_ramp.
Local Opaque lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend lin3e257_div.token lin3e271_full.train_cost lin3e93_sweep.p4.
Lemma odd_offsets u :
 u mod 2=1 ->
 S (u/2)=S u/2 /\ S (u/2)=S (S u)/2 /\ S (S (u/2))=S (S (S u))/2.
Proof.
 intro E. pose proof (Nat.div_mod u 4 ltac:(lia)).
 pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S u)) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S u)) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S (S u))) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S (S (S u))) 2 ltac:(lia)). lia.
Qed.
Lemma odd_slots d r h G :
 h mod 2=1 ->
 slot3 d r h G=((h+3)/2,sixGap (dP d),Some (feeAt d r h),Some (savedAt d r h G)).
Proof.
 intro H. destruct (odd_offsets h H) as (A & B & C).
 unfold slot3. rewrite three_slots. replace (h+3) with (S (S (S h))) by lia.
 unfold feeAt,savedAt,rowPrice. rewrite <-A,<-B,<-C. reflexivity.
Qed.
Lemma odd_quiet d r h :
 h mod 2=1 ->
 advanceFields d r (h+4) 3 ((h+4)/2,keptAt d r h,None,None)=
 ((h+4+3)/2,sixGap (dP d),Some (feeAt d r (h+4)),
   Some (savedAt d r (h+4) (keptAt d r h))).
Proof.
 intro D. apply odd_slots. rewrite Nat.add_mod by lia. rewrite D. reflexivity.
Qed.
End lin3e737_slots.

Module lin3f50_ten.
Import List lin3e570_slots lin3e41_tow lin3e42_fast lin3e227_upper lin3f10_guard lin3e105_skel lin3e20_zone lin3e737_slots lin3e734_prices
 lin3e737_size lin3e735_train lin3e735_read lin3e739_lower lin3e739_pay lin3e738_exact lin3e640_stop lin3e725_tag lin3e594_prefix lin3f31_pair
 lin3f31_ten lin3e551_read lin3e34_tr lin3e11_inv lin3e628_ratio lin3e626_kind lin3e525_tick lin3e572_start lin3e714_train lin3f27_link.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX
 lin3e93_sweep.p4 lin3e111_marg.BQ.
Lemma ten_form d r v w :
 let P:=dP d in let C:=Pnx P in
 atTen d r 3 v w -> exactTen d r 3 w ->
 w=(passGaps d r 10 5++[sixGap P],Some (feeAt d r 7),Some (savedAt d r 7 (keptAt d r 3)))
   ::singleton C (sentAt d r 3 (N.of_nat v)).
Proof.
 intros P C (((Rec & _) & _) & _ & Tl & _) Ex.
 destruct Rec as (rs & G & a & b & t & -> & _ & Led & _).
 unfold exactTen in Ex. change (6-3) with 3 in Ex. rewrite (odd_quiet d r 3 eq_refl) in Ex.
 cbn [tl] in Tl. subst t.
 unfold lvOf,visible in Ex. rewrite last_last,length_app in Ex. cbn [length] in Ex.
 unfold gapsOf in Ex. rewrite length_map in Ex.
 injection Ex as E1 E2 E3 E4. subst G a b.
 assert (L:length rs=5) by (change ((3+4+3)/2) with 5 in E1;lia).
 rewrite L in Led. unfold lvOf,passGaps,saved. rewrite <-Led. reflexivity.
Qed.
Lemma ten_window d r :
 plainRow d r -> (4*dM d<=4^Z.of_nat (dP d))%Z -> lastPrices d r 3 -> paidWindow d r 3.
Proof.
 intros A M [[F _] V]. apply paid_window;[exact A|exact M|].
 intros i I. destruct (lt_dec i 7);[apply F|apply V];lia.
Qed.
Theorem ten_guard0 mg d r fr lo hi yhi s p v w :
 let P:=dP d in let C:=Pnx P in
 RegA P -> plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 128<=P ->
 wordOK P (savedAt d r 7 (keptAt d r 3)) ->
 rOK mg -> rOK (mg+3) -> 64<=lo -> afterGaps fr 5=F1 ->
 Z.to_nat (mg-536870912)+(P+40)<=lo+5-gapAdj fr 5 ->
 hi+5+3*P+12<=limit P -> hi+5+3*P+C+10<=limit C -> hi+5+3*P+C+13<=yhi ->
 stableSize s p (S C) -> payBand p (S C) v -> atTen d r 3 v w -> exactTen d r 3 w ->
 lastPrices d r 3 ->
 exists bd,tenGuard1 mg P fr w lo hi F1 bd yhi.
Proof.
 intros P C R A M L W R1 R2 Lo AG Room H1 H2 H3 St Band Ten Ex LP.
 pose proof (ten_window d r A M LP) as Pay.
 pose proof (proj1 (proj2 A)) as M4. fold P in M4.
 destruct (from_previous d r 3 R M4 Pay) as ((FA & FR) & _ & _).
 pose proof (small_charge P _ _ R M4 (Pay 8 ltac:(lia)) (Pay 9 ltac:(lia))) as SC.
 assert (Tg:pricesFit d r 10 5).
 { refine (original_prices d r 10 A ltac:(lia) (marker_room d R M) _).
   destruct LP as [_ V]. exact (V 9 ltac:(lia)). }
 destruct Tg as [Len Tg].
 assert (LB:looseBand C (Z.to_N (sentAt d r 3 (N.of_nat v)-tollL C))).
 { destruct Ten as (_ & _ & _ & Nar & _).
   exact (paid_loose d r 3 v p R (proj1 (proj2 St)) Band (proj1 LP) Nar). }
 rewrite (ten_form d r v w Ten Ex). fold P C.
 exists (rN (Z.to_N (sentAt d r 3 (N.of_nat v)-tollL C))).
 exists (passGaps d r 10 5),(sixGap P),(Some (feeAt d r 7)).
 exists (Some (savedAt d r 7 (keptAt d r 3))),(sentAt d r 3 (N.of_nat v)).
 rewrite Len. fold C.
 split;[reflexivity|]. split;[exact R1|]. split;[exact R2|]. split;[exact L|]. split;[exact Lo|].
 split;[cbn [botRoom];clear -Room;lia|].
 split;[cbn [botLow];unfold C,Pnx in *;lia|].
 split;[exact H1|]. split;[exact H2|]. split;[exact H3|]. split;[exact Tg|].
 split.
 { rewrite AG. split;[reflexivity|]. split;[reflexivity|]. split;[|exact W].
   exact (fee_small P _ L (conj (proj1 FA) SC) FR). }
 split;[rewrite AG;reflexivity|]. split;[discriminate|]. split;[exact LB|reflexivity].
Qed.
End lin3f50_ten.

Module lin3i13_word.
Import lin3e0_fastphi lin3e714_train lin3e35_hcr lin3e42_fast lin3e123_chk lin3e51_wakef lin3e722_gap lin3e723_intro lin3e93_sweep lin3f23_bottom.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker p4 lin3e111_marg.BQ.
Lemma word_low P g :
 let p:=2*P+3 in
 RegA P -> 128<=P -> priceB P g -> residueB P g=3 ->
 (p4 P<=Z.of_N (g-bneed p))%Z.
Proof.
 intros p R L Pr Rs.
 destruct (square_scale P) as (S1 & S4 & S3).
 pose proof (paid_space P L) as Sp. pose proof (big_price P L) as Bp.
 pose proof (pow4_L p) as E1. rewrite <-p4_eq in E1.
 replace (S p) with (2*P+4) in E1 by (unfold p;lia). rewrite S4 in E1.
 pose proof (pow4_L (p-1)) as E2. rewrite <-p4_eq in E2.
 replace (S (p-1)) with (2*P+3) in E2 by (unfold p;lia). rewrite S3 in E2.
 pose proof (bneed_Z p) as N1. pose proof (bneedV_Z p ltac:(unfold p;lia)) as N2.
 rewrite LpF_eq in N1,N2.
 unfold priceB,frozenCost in Pr. fold p in Pr.
 set (T:=(p4 P*p4 P)%Z) in *. assert (T0:(4096<=T)%Z) by (unfold T;nia).
 assert (T1:(p4 P<=T)%Z) by (unfold T;nia).
 assert (Le:(bneed p<=g)%N) by lia.
 lia.
Qed.
End lin3i13_word.

Module lin3i13_top.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_slots lin3e626_kind lin3e640_stop String lin3e105_skel lin3e51_wakef lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e696_law.rootCase.
Definition topFacts P (gs:list N) (yy g:N) : Prop :=
 Datatypes.length gs=5 /\ Forall (lin3h100_zone.between P (2*P+6)) gs /\
 lin3h100_zone.between P (2*P+6) yy /\ rN yy=1 /\
 bchk (2*P+3) g=true /\ lin3h100_zone.between P (Pnx P) (g-bneed (2*P+3)) /\ rN (g-bneed (2*P+3))=3.
Theorem top_pin d r s p v w :
 let P:=dP d in let C:=Pnx P in
 RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 128<=P ->
 lin3e628_ratio.stableSize s p (S C) -> payBand p (S C) v ->
 lin3e640_stop.atTen d r 3 v w -> lin3e738_exact.exactTen d r 3 w -> lin3e640_stop.lastPrices d r 3 ->
 w=(List.app (lin3e594_prefix.passGaps d r 10 5) [lin3e525_tick.sixGap P],
    Some (lin3e570_slots.feeAt d r 7),
    Some (lin3e570_slots.savedAt d r 7 (lin3e570_slots.keptAt d r 3)))
   ::lin3e572_start.singleton C (lin3e570_slots.sentAt d r 3 (N.of_nat v)) /\
 topFacts P (lin3e594_prefix.passGaps d r 10 5) (lin3e570_slots.feeAt d r 7)
   (lin3e570_slots.savedAt d r 7 (lin3e570_slots.keptAt d r 3)) /\
 lin3e739_pay.looseBand C (Z.to_N (lin3e570_slots.sentAt d r 3 (N.of_nat v)-lin3e227_upper.tollL C)).
Proof.
 intros P C R A M L St Band Ten Ex LP.
 pose proof (lin3f50_ten.ten_window d r A M LP) as Pay.
 pose proof (proj1 (proj2 A)) as M4. fold P in M4.
 destruct (lin3e734_prices.from_previous d r 3 R M4 Pay) as ((FA & FR) & Pb & Rb).
 change (3+4) with 7 in FA,FR,Pb,Rb.
 pose proof (lin3e737_size.small_charge P _ _ R M4 (Pay 8 ltac:(lia)) (Pay 9 ltac:(lia))) as SC.
 assert (Tg:lin3e725_tag.pricesFit d r 10 5).
 { refine (lin3e735_train.original_prices d r 10 A ltac:(lia) (lin3e735_read.marker_room d R M) _).
   destruct LP as [_ V]. exact (V 9 ltac:(lia)). }
 destruct Tg as [Len Tg].
 split;[exact (lin3f50_ten.ten_form d r v w Ten Ex)|]. split.
 - pose proof (lin3f31_pair.p4_le P (2*P+6) ltac:(lia)) as Mo.
   pose proof (lin3f27_link.p4_nonneg (2*P+6)) as N0.
   split;[exact Len|]. split.
   { refine (Forall_impl _ _ Tg). intros a [[X Y] _]. fold P in X,Y. unfold lin3h100_zone.between. lia. }
   split;[fold P in FA;change (Z.of_N (lin3e570_slots.feeAt d r 7)<=p4 (2*P+6))%Z in SC;unfold lin3h100_zone.between;lia|].
   split;[exact FR|].
   destruct (lin3f23_bottom.merged_word P _ 0 R L Pb Rb ltac:(lia)) as (Bc & [_ Up] & Rn).
   pose proof (lin3i13_word.word_low P _ R L Pb Rb) as Lw.
   split;[exact Bc|]. split;[split;[exact Lw|exact Up]|exact Rn].
 - destruct Ten as (_ & _ & _ & Nar & _).
   exact (lin3e739_lower.paid_loose d r 3 v p R (proj1 (proj2 St)) Band (proj1 LP) Nar).
Qed.
End lin3i13_top.

Module lin3i48_rear.
Import lin3e20_zone lin3e41_tow lin3e584_row String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e699_pin.measured lin3e786_test.secondOK
 lin3e696_law.rootCase lin3e716_rise.rootRear.
Theorem top_fullT k z w :
 let d:=lin3e584_row.profile k (S z) in let P:=dP d in let C:=Pnx P in
 6<=k -> z+7<=k -> lin3f49_tail.tenFull k z w ->
 exists gs yy g u,
  w=(List.app gs [lin3e525_tick.sixGap P],Some yy,Some g)::lin3e572_start.singleton C u /\
  128<=P /\ lin3i13_top.topFacts P gs yy g /\ Forall (lin3h100_zone.between P P) gs /\
  lin3e739_pay.looseBand C (Z.to_N (u-lin3e227_upper.tollL C)).
Proof.
 intros d P C K Z0 (s & p & v & St & Band & Ten & Ex & LP).
 cbv zeta in St,Band.
 destruct (lin3f59_rows.origin_basic k z K Z0) as (A & M & L & R & _).
 destruct (lin3i13_top.top_pin _ _ s p v w R A M L St Band Ten Ex LP) as (Ew & TF & LB).
 pose proof (lin3e735_train.original_prices _ _ 10 A ltac:(lia) (lin3e735_read.marker_room _ R M)
   (proj2 LP 9 ltac:(lia))) as Tg.
 do 4 eexists. split;[exact Ew|]. split;[exact L|]. split;[exact TF|]. split;[|exact LB].
 exact (Forall_impl _ (fun g H=>lin3h100_tail.tagged_between _ g H) (proj2 Tg)).
Qed.
End lin3i48_rear.
