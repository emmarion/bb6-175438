(* 18 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e0_to_e0_fastphi e107_to_e472_return e111_conv_to_int e126_to_e402_gate e131_to_f79_base e134_to_i06_rear
 e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf
 e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow
 e415_to_e415_join e619_band_to_band e445_to_i49_final e478_to_e478_gen e495_to_e498_short e516_to_e581_gate e51_to_e107_sweep e53_to_e231_rear e540_to_e559_prefix e556_to_i44_tape e595_to_e595_mass e741_to_v07_marg
 e77_to_e98_inst e84_to_e734_frozen e9_to_e16_pi f10_to_f10_stage.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e735_band.
Import lin3e20_zone lin3e51_wakef lin3e105_skel lin3e723_intro lin3e722_gap lin3e724_save lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma full_cost P g :
 (128<=P)%nat -> priceB P g -> residueB P g=3%nat ->
 let p:=(2*P+3)%nat in
 (bneed p<=g)%N /\ p4 p<=Z.of_N (g-bneed p)<=64*p4 (Pnx P) /\ rN (g-bneed p)%N=3%nat.
Proof.
 intros L A B p. destruct (word_charges P) as (E & F & _). fold p in E,F.
 pose proof (paid_space P L) as S. rewrite p4_eq in S. unfold priceB in A.
 split;[lia|]. split;[lia|].
 unfold residueB,rN in *. apply (f_equal Z.of_nat) in B. apply Nat2Z.inj.
 rewrite N_nat_Z,N2Z.inj_mod in B|-*. change (Z.of_N 4) with 4 in B|-*. lia.
Qed.
End lin3e735_band.

Module lin3e735_fee.
Import lin3e9_unit lin3e20_zone lin3e42_fast lin3e105_skel lin3e722_place lin3e27_merge lin3e722_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition middleFee P x := Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true).
Lemma middle_band P x :
 RegA P -> (P mod 4=0)%nat -> 0<=x<=11*4^Z.of_nat P -> x mod 4=3 ->
 priceA P (middleFee P x).
Proof.
 intros R D (B & U) M. destruct (gain_band P x R B) as (J & _ & H & E).
 specialize (H U). specialize (E D).
 pose proof (paid_space P ltac:(pose proof (proj1 (proj1 R));lia)) as C.
 rewrite p4_eq in C. unfold priceA,middleFee. split.
 - rewrite Z2N.id by lia. rewrite p4_eq. lia.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   change (Z.of_N 4) with 4. lia.
Qed.
Local Open Scope nat_scope.
End lin3e735_fee.

Module lin3e735_only.
Import lin3e41_tow lin3e570_row lin3e570_slots lin3e570_quiet lin3e735_fee lin3e93_sweep.
Lemma just_two d r h G :
 h mod 4=1 ->
 advanceFields d r h 2 (h/2,G,None,None)=
 (S (h/2),middleFee (dP d) (rowPrice d r (S h)),None,Some (savedAt d r h G)).
Proof.
 intro D. assert (N:S h/2=S (h/2)).
 { pose proof (Nat.div_mod h 4 ltac:(lia)).
   pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
   pose proof (Nat.div_mod (S h) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S h) 2 ltac:(lia)). lia. }
 unfold savedAt,rowPrice. rewrite N. reflexivity.
Qed.
End lin3e735_only.

Module lin3e735_read.
Import lin3r_rules lin3e9_unit lin3e42_fast lin3e41_tow lin3e38_sz.
Lemma marker_room d :
 RegA (dP d) -> (4*dM d<=4^Z.of_nat (dP d))%Z -> (dM d<=AP (dP d))%Z.
Proof.
 intros [L _] D. rewrite (AP_R _ L).
 pose proof (A_big _ L). pose proof (L_A _ L). pose proof (n_A _ L). lia.
Qed.
End lin3e735_read.

Module lin3f23_read.
Import lin3b1_jump lin3e105_skel lin3e714_reserve lin3e714_train lin3e111_marg lin3f10_guard lin3e714_step lin3e707_cost
 lin3e35_hcr lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Lemma lift_any r X a k h q b s :
 rOK r -> (0<=X)%Z -> a+35+Z.to_nat (r-536870912)<=q ->
 margin r X k h q b s -> margin (r+1) (p4 a) k h q b s.
Proof.
 intros (R0 & _) X0 Room. apply (lin3xs6_rel.liftF_R r X (p4 a) k h q b s R0 X0).
 - rewrite p4_eq. apply Z.pow_nonneg;lia.
 - apply lin3xs6_rel.liftR_ok. lia.
Qed.
Lemma upper_room P q :
 let p:=2*P+3 in 128<=P -> q<=limit (2*P+1) ->
 (BQ q<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 (2*P+4))%Z /\
 (BQ q<=p4 (2*P+4))%Z.
Proof.
 intros p L Q. pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 pose proof (pow4_L p) as E. rewrite <-p4_eq in E.
 replace (S p) with (2*P+4) in E by (unfold p;lia).
 replace (2*P+4) with (S (S (S (2*P+1)))) in * by lia. rewrite !p4S' in *.
 rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia.
Qed.
(* Two parts of every fee and every pair of the bottom: the train sixGap P::dtsN P read from the state KV, and a payment y after a train, with the credit lifted to a higher place Q. *)
Import lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e525_tick lin3e707_train.
Lemma six_from_V r P h q s :
 rOK r -> 128<=P -> 64<=q -> q+P<=limit P -> margin r (p4 P) KV h q 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ margin r (p4 P) KE h (q+P) 2 d.
Proof.
 intros R0 L Q U H. pose proof (big_price P L) as Y. pose proof (small_cost P q L ltac:(unfold limit in U;lia)) as S0.
 assert (Ga:(p4 P<=Z.of_N (sixGap P))%Z).
 { unfold sixGap. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z. pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E. lia. }
 destruct (lin3i05_turn.turn_v r (p4 P) h q s (sixGap P) R0 Y Q H ltac:(lia) (proj2 (six_bound P P (le_n _)))) as (a & E & V).
 unfold sixGap in V. rewrite lin3e111_int.six_res in V. fold (sixGap P) in E.
 destruct (scale_six r P KE h P ltac:(unfold rOK in R0;lia) L ltac:(discriminate) (le_n _) q a Q U V) as (d & T & M).
 exists d. split;[cbn [vtrain];rewrite E;exact T|exact M].
Qed.
(* the train of the place P from either arrival: KE at q or KV one later *)
Lemma six_arrive r P h q s : rOK r -> 128<=P -> 64<=q -> q+P+1<=limit P -> margin r (p4 P) KE h q 3 s \/ margin r (p4 P) KV h (S q) 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ margin r (p4 P) KE h (q+P+1) 2 d.
Proof.
 intros R0 L Q U [H|H];[exact (lin3f17_item.paid_train r KE h ltac:(unfold rOK in R0;lia) ltac:(discriminate) P q s L Q U H)|].
 replace (q+P+1) with (S q+P) by lia. exact (six_from_V r P h (S q) s R0 L ltac:(lia) ltac:(lia) H).
Qed.
Lemma unit_end mg P Q k h w k' h' w' a y s :
 rOK mg -> 128<=P -> P<=Q -> Z.to_nat (mg-536870912)+(Q+35)<=w -> w<=limit P -> k<>KV ->
 (p4 P<=Z.of_N y)%Z \/ (BQ w<=Z.of_N y)%Z -> (Z.of_N y<=64*p4 Q)%Z -> kend (k,h,w,2) true (rN y)=Some (k',h',w',rN y) ->
 vtrain s (sixGap P::dtsN P)=Some a -> margin mg (p4 P) k h w 2 a ->
 exists b,vobj s (OA (sixGap P::dtsN P) y)=Some b /\ margin (mg+1) (p4 Q) k' h' w' (rN y) b.
Proof.
 intros R0 L LQ W U K Fl Fu E Tr Va. pose proof (small_cost P w L U) as S0. pose proof (big_price P L) as Y.
 assert (Mono:(p4 P<=p4 Q)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 destruct (bank_end (mg+1) (p4 Q) k h w a y k' h' w' ltac:(unfold rOK in R0;lia) ltac:(lia) ltac:(lia) ltac:(lia) K
   (lift_any mg (p4 P) Q k h w 2 a R0 ltac:(lia) ltac:(lia) Va) ltac:(lia) Fu E) as (b & O & F).
 exists b. split;[cbn [vobj];rewrite Tr;exact O|exact F].
Qed.
End lin3f23_read.

Module lin3f31_pair.
Import lin3e17_val lin3e20_zone lin3e51_sweepv lin3e111_marg lin3e525_tick lin3e707_cost lin3e714_reserve lin3e51_wakef lin3e734_hold
 lin3f10_guard lin3e714_train lin3e105_skel lin3f14_frozen lin3f17_item lin3f23_read lin3f27_link lin3e93_sweep.
Local Opaque p4 BQ.
Definition feeOK1 P y :=
 (forall q,q<=limit P -> (BQ q<=Z.of_N y)%Z) /\ (Z.of_N y<=64*p4 (2*P+6))%Z /\ rN y=1.
Lemma p4_le a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma fee_small P y :
 128<=P -> (p4 P<=Z.of_N y<=p4 (2*P+6))%Z -> rN y=1 -> feeOK1 P y.
Proof.
 intros L [A B] R. split;[|split;[|exact R]].
 - intros q Q. pose proof (lin3e707_cost.small_cost P q L ltac:(unfold limit in Q;lia)). lia.
 - pose proof (p4_nonneg (2*P+6)). lia.
Qed.
(* Record the head on the KE side. The K1 head faces the other way.
   Only a K1 entry spends that bit here, and the next word pays it back. *)
Definition feeWidth h fr q := match fr with F1=>q-h | _=>q end.
Lemma bottom_unit1 mg P fr h y q s : h<=1 ->
 rOK mg -> 128<=P -> fr<>FV -> feeOK1 P y -> Z.to_nat (mg-536870912)+(P+40)<=q -> q+P+4<=limit P ->
 margin mg (p4 P) (fK fr) (headDigit fr h) q 3 s ->
 exists e,vobj s (OA (sixGap P::dtsN P) y)=Some e /\
  margin (mg+1) (p4 (2*P+6)) (match fr with FE=>KV | _=>KE end) h (feeWidth h fr (q+P+4)) 1 e.
Proof.
 intros Hh R0 L J (Fl & Fu & Fr) Q Lim H.
 destruct (lin3f17_item.paid_train mg (fK fr) (headDigit fr h) ltac:(unfold rOK in R0;lia) ltac:(destruct fr;try discriminate;congruence) P q s L ltac:(lia) ltac:(lia) H) as (a & Tr & Va).
 destruct (lin3f23_read.unit_end mg P (2*P+6) (fK fr) (headDigit fr h) (q+P+1) (match fr with FE=>KV | _=>KE end) h (feeWidth h fr (q+P+4)) a y s R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(destruct fr;try discriminate;congruence)
   (or_intror (Fl (q+P+1) ltac:(lia))) Fu ltac:(rewrite Fr;destruct fr;[| |contradiction];
     destruct h as [|[|h]];try lia;cbn [fK headDigit feeWidth kend flipH Nat.sub Nat.eqb Nat.ltb Nat.leb orb];do 3 f_equal;lia) Tr Va) as (b & O & F).
 rewrite Fr in F. exists b. exact (conj O F).
Qed.
Lemma word_one r P h q s g : h<=1 ->
 let p:=2*P+3 in
 rOK r -> rOK (r+1) -> 128<=P -> Z.to_nat (r-536870912)+(Pnx P+35)<=q+h+p -> q+h+p<=limit (2*P+1) -> 64<=q ->
 bchk p g=true -> (BQ (q+h+p)<=Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z ->
 margin r (p4 (2*P+6)) KE h q 1 s ->
 exists b,BRead s P g b /\
  margin (r+1) (p4 (Pnx P)) K1 (1-h) (q+h+p+2) (rN (g-bneed p)) b.
Proof.
 intros Hh p R0 R1 L Q U Q64 Chk Gp H. destruct (upper_room P q L ltac:(unfold p in U;lia)) as (Rm & Sc & _). pose proof (p4_le (2*P+4) (2*P+6) ltac:(lia)) as Mn. pose proof (limit_mono (2*P+1) (2*P+6) ltac:(lia)) as Lm.
 pose proof (frozen_E r (2*P+6) P true h q 1 s g (r+1)%Z (p4 (Pnx P))) as T. cbv zeta in T.
 apply T;auto;fold p;try lia;[unfold Pnx,p in *;lia|unfold p;lia|]. right. split;[reflexivity|]. split;[apply big_price;unfold Pnx;lia|]. apply lin3xs6_rel.liftR_ok. lia.
Qed.
End lin3f31_pair.

Module lin3i13_top.
(* At the tenth visit the lower row carries the new arrival u. *)
Import List lin3e20_zone lin3e41_tow lin3e42_fast lin3e626_kind lin3e93_sweep.
Definition contact P w u : Prop := let C:=Pnx P in
 exists gs yy g,w=(gs++[lin3e525_tick.sixGap P],Some yy,Some g)::lin3e572_start.singleton C u /\
 length gs=5 /\ Forall (lin3e715_saved.taggedGap P) gs /\ lin3e737_ramp.smallFee P yy /\
 lin3e723_intro.priceB P g /\ RegA P /\ lin3e723_intro.residueB P g=3 /\
 lin3e739_pay.looseBand C (Z.to_N (u-lin3e227_upper.tollL C)).
Definition holdAt P w := exists u,contact P w u.

Import lin3r_rules lin3e725_tag lin3e734_prices lin3e583_lift lin3e570_lift lin3e570_quiet lin3e570_slots
 lin3e570_row lin3e583_pass lin3e636_ports.
(* The payment at date three buys a four-step call and three quiet
   visits. At date ten the ledger, both fees and the child are fixed. *)
Theorem contact_plan fees d r p v z a :
 let P:=dP d in let C:=Pnx P in
 RegA P -> plainRow d r -> 20<=p -> p+6<=S C ->
 payBand p (S C) v -> lastPrices d r -> emptySlots d r 3 (N.of_nat v) z [] ->
 exists w,rowPlan fees P (rowIn d r) 3 7 a 0 z a 0 w /\ holdAt P w.
Proof.
 intros P C R A L H Pay [F Last] E.
 destruct (lin3e583_nine.narrow_gate d r 3 _ R F (lin3e630_band.direct_band C p v L H Pay))
   as (Gate & Seed & Low).
 set (u:=sentAt d r 3 (N.of_nat v)) in *.
 pose proof (lin3e572_nine.new_rise P u R (proj1 Seed)) as Rise.
 destruct (lin3e583_lift.route_four fees d r 3 _ z a 0 [] a 0 _ R eq_refl Gate E
   (lin3e540_visit.ascendAt fees _ _ _ _ _ _ Rise))
   as (s & Call & (P7 & V7 & T7)).
 destruct (row_three fees d r 7 _ s a 0 Last P7 V7) as (w & Rest & P10 & T10 & V10).
 rewrite (odd_slots d r 7 _ eq_refl) in V10.
 pose proof (row_view d r 10 w _ _ _ P10 V10) as View. rewrite T10,T7 in View.
 exists w. split;[exact (plan_join fees _ _ 3 4 3 _ _ _ _ _ _ _ _ _ Call Rest)|].
 pose proof (lin3e288_class.max_width d (proj1 (proj1 A))) as M.
 assert (Prices:paidWindow d r 3).
 { apply paid_window;[exact A|exact M|]. intros i I.
   destruct (lt_dec i 7);[apply (proj1 F)|apply Last];lia. }
 pose proof (proj1 (proj2 A)) as M4.
 destruct (from_previous d r 3 R M4 Prices) as ((FA & FR) & Pb & Rb).
 destruct (lin3e722_place.train_band P _ _ R M4 (Prices 8 ltac:(lia)) (Prices 9 ltac:(lia))) as (_ & _ & _ & SC).
 destruct (lin3e735_train.original_prices d r 10 A ltac:(lia)
    (lin3e735_read.marker_room d R M) (Last 9 ltac:(lia))) as [Len Gs].
 exists u. do 3 eexists. split;[exact View|]. split;[exact Len|]. split;[exact Gs|].
 split;[exact (conj (conj (proj1 FA) SC) FR)|]. split;[exact Pb|]. split;[exact R|].
 split;[exact Rb|]. unfold lin3e739_pay.looseBand. unfold lin3e536_flow.narrowSeed in Seed.
 unfold C,P in *. rewrite Z2N.id by lia. lia.
Qed.

Import lin3e614_save lin3e619_place lin3e614_seed lin3h50_lift lin3ex6u_c_h50_bridge.
(* The merge and placement set up the first price pair. Its exit
   uses the same test as a four-visit block farther along the row. *)
Lemma pair_plan fees d W r U u a :
 let P:=dP d in let g:=rowIn d r in
 lin3x17_row.rowPrefix d W r U -> 2<=U -> largeEntry P u ->
 rowPlan fees P g 0 2 a 0 (lin3e572_start.singleton P u) a 0 (readyPair P (g 0) (g 1) u) /\
 lin3e526_stop.shortPath d [] (pairRow P (g 0) (g 1) u) [] (g 2) /\ [g 1]=rowList d r 2.
Proof.
 intros P g R Bound Entry. pose proof (proj1 (proj2 R)) as Reg.
 pose proof (rect_lone _ _ _ _ R) as Lone.
 destruct (lin3e619_band.transfer_short d (g 0) u Reg Lone Entry) as [Gap Seed].
 destruct (arm_pair d (g 0) (g 1) u Seed Lone (proj1 (rect_fund _ _ _ _ R 1 ltac:(lia))))
   as (First & Second & Big).
 split.
 - exists a,0,(merged P (g 0) u). split;[apply lin3e540_visit.ascendAt;exact First|].
   exists a,0,(readyPair P (g 0) (g 1) u).
   split;[apply lin3e540_visit.ascendAt;exact Second|]. repeat split;reflexivity.
 - pose proof (proj1 (proj2 (proj1 R))) as L.
   pose proof (lin3e530_ledger.first_tagged _ (lin3e41_tow.dkap d) r L 0) as X.
   pose proof (lin3e530_ledger.first_tagged _ (lin3e41_tow.dkap d) r L 1) as Y.
   change (rowPrice d r 0=g 0) in X. change (rowPrice d r 1=g 1) in Y.
   assert (List:[g 1]=rowList d r 2) by (rewrite <-Y;reflexivity).
   split;[|exact List].
   pose proof (row_slots_paid _ _ _ (rect_fund _ _ _ _ R 2 Bound)) as Scan.
   pose proof (proj1 (price_position d r 2 L)) as Price. rewrite <-List in Scan,Price.
   destruct (rect_pair _ _ _ _ R 0 eq_refl Bound) as [Route Hit]. rewrite X,Y in Route,Hit.
   exact (lin3e583_four.short_row d (g 2) [g 1] (rowPrice d r 2) _ _
     ltac:(pose proof (proj1 (proj1 Reg));lia) Scan Price Big Route Hit Gap).
Qed.
(* Every contact consists of two visits to prepare the pair, one
   exit, and seven visits paid for by the returning token. *)
Theorem ten_plan fees d W r U u p a :
 let P:=dP d in let g:=rowIn d r in let v:=readyPair P (g 0) (g 1) u in
 lin3x17_row.rowPrefix d W r U -> 9<=U -> plainRow d r -> largeEntry P u ->
 20<=p -> p+6<=S (Pnx P) ->
 exists wf,rowPlan fees P g 0 2 a 0 (lin3e572_start.singleton P u) a 0 v /\
   exitTok P (g 2) (S (Pnx P)) v wf /\
   forall token,payBand p (S (Pnx P)) (N.to_nat (token-2)) ->
   exists w,rowPlan fees P g 3 7 a 0 (wf token) a 0 w /\ holdAt P w.
Proof.
 intros P g v R HU Plain Entry L H.
 pose proof (proj1 (proj2 R)) as Reg.
 destruct (pair_plan fees d W r U u a R ltac:(lia) Entry) as (Plan & Short & List).
 eexists. split;[exact Plan|]. split;[exact (tok_top d _ _ Short)|].
 intros token Pay. apply (contact_plan fees d r p _ _ a Reg Plain L H Pay (rect_last _ _ _ _ R HU)).
 destruct Pay as [Y _]. rewrite N2Nat.id.
 apply (lin3e583_four.short_slots d r 2 (pairRow P (g 0) (g 1) u) token (p+S (Pnx P))
     Reg eq_refl List Short).
 - unfold Pnx. lia.
 - rewrite N_nat_Z in Y. lia.
Qed.
End lin3i13_top.

Module lin3v04_frozen.
Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_sweep lin3e714_reserve lin3e714_train lin3e126_foldz
 lin3e734_hold lin3e131_tgw lin3e111_marg lin3f10_guard lin3e93_sweep lin3e714_step.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition end_false_k r X h q s g (R:rOK r) := end_K1 r X h q s g (proj1 R).
Theorem frozen_K r P Pw h q c s g : let p:=2*Pw+3 in h<=1 -> rOK r -> 128<=P -> p<=P -> 64<=q -> q+h+p<=limit P -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (BQ (q+h+p)<=Z.of_N (g-bneed p)<=64*p4 P)%Z -> c=1 \/ c=3 \/ c=5 -> margin r (p4 P) K1 h q c s ->
 exists a,BRead s Pw g a /\ margin r (p4 P) KV (1-h) (q+h+p+3) (rN (g-bneed p)) a.
Proof.
 intros p H1 R0 L J Q U Rm Sc G Gp Cc H. pose proof (big_price _ L) as X.
 destruct (frozen_any r _ lin3e131_frzt1.FromOdd h q c p s g _ (proj1 R0) X Q H Rm Sc (charge_long p g G)
   ltac:(unfold bokP;cbn [lin3e131_frzt1.accepts];intuition lia)) as (a & Eq & N1).
 destruct (pay_train r P K1 (1-h) (q+h) 0 a p (proj1 R0) L ltac:(discriminate) ltac:(unfold p in *;lia) ltac:(lia) (N2Z.is_nonneg _) N1) as (d & V & Last).
 destruct (end_false_k r _ (1-h) (q+h+p) d (g-bneed p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
 exists y. exact (conj (finish_contact _ _ _ _ _ _ _ _ Eq V O) End).
Qed.
End lin3v04_frozen.

Module lin3f31_ten.
(* Five tagged gaps precede the final pair. An FV front spends one gap
   to reach FE and the pair leaves two fewer units than at F1. *)
Import List lin3e20_zone lin3f10_guard lin3f27_link lin3e714_train.
Definition tenGuard1 (mg:Z) D (w:list lev) lo hi yhi (fr:front) : Prop :=
 let C:=Pnx D in
 lin3i13_top.holdAt D w /\
 rOK mg /\ rOK (mg+3) /\ 128<=D /\ 64<=lo /\
 Z.to_nat (mg-536870912)+(D+40)+(match fr with FE=>1 | F1=>0 | FV=>2 end)<=lo+5 /\
 hi+5+3*D+12<=limit D /\ hi+5+3*D+C+10<=limit C /\ hi+5+3*D+C+13<=yhi.
End lin3f31_ten.

Module lin3e724_origin.
Import List lin3e20_zone lin3e35_kap lin3e42_fast lin3e223_place lin3e257_div lin3e271_full lin3e722_price lin3e27_geo lin3e38_k2 lin3e39_link
 lin3e259_index lin3e504_hist lin3e530_ledger lin3e548_cut lin3e549_four lin3e549_bounds lin3e549_second lin3e724_tok.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lam2 kap2K lin3h15_e504_hist.due token train_cost.
Lemma preceding k C v j :
 4<=k -> lin3e548_cut.firstOver k C -> 2<=v -> v<C -> j=markerAt 2 v ->
 earlyPrice (upperP k) (passAt lam2 (kap2K k) (due k 0) v j).
Proof.
 intros K F L U ->. unfold passAt. rewrite starting_at by lia.
 exact (earlier k C v K F L U).
Qed.
Local Transparent lam2.
Lemma lam2_min : (2<=lam2)%Z.
Proof. unfold lam2;lia. Qed.
Local Opaque lam2.
Theorem return_price k C u :
 4<=k -> lin3e548_cut.firstOver k C -> 4*u+7<C ->
 richToken (upperP k) (normalGap k u).
Proof.
 intros K F V. set (q:=4*u+3). set (j:=2*u+1).
 destruct (cycle_payments lam2 (kap2K k) (due k 0) lam2_min
   q j ltac:(unfold q,j;lia)) as (_ & B & D & X & _).
 set (v:=passAt lam2 (kap2K k) (due k 0) q j) in *.
 change (richToken (upperP k)
   (token (upperP k) (rdG lam2 (kap2K k) v)
     (train_cost (upperP k) (rbG lam2 (kap2K k) v) (rcG lam2 (kap2K k) v))-2)).
 rewrite <-B,<-D,<-X. apply returned_band.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=0);unfold q,j;lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=1);unfold q,j;lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=0);unfold q,j;lia.
Qed.
End lin3e724_origin.

Module lin3i09_fee.
Import lin3e729_caller lin3e570_quiet lin3e565_seed lin3e565_tail lin3e566_stream.
Lemma third_len j a : a<4 -> thirdLength (thirdDate j+a)=j.
Proof.
 intro A. unfold thirdLength,thirdDate. replace (9+4*j+a-9) with (a+j*4) by lia.
 rewrite Nat.div_add by lia. rewrite (Nat.div_small a 4 A). reflexivity.
Qed.
Local Transparent returnFields.
Lemma fields_at d r j a : a<4 ->
 returnFields d r (thirdDate j+a)=advanceFields d r (thirdDate j) a (thirdDate j/2,rowGap d r j,None,None).
Proof.
 intro A. unfold returnFields. cbv zeta. rewrite (third_len j a A).
 replace (thirdDate j+a-thirdDate j) with a by lia. reflexivity.
Qed.
Theorem fields_none d r j : returnFields d r (thirdDate j)=(thirdDate j/2,rowGap d r j,None,None).
Proof.
 pose proof (fields_at d r j 0 ltac:(lia)) as H. rewrite Nat.add_0_r in H. exact H.
Qed.

(* The same recurrence gives the two nonempty rear fields.
   The third step only adds the fee in front of the saved amount. *)
Theorem fields_word d r j : let h:=thirdDate j in
 returnFields d r (h+2)=(S (h/2),lin3e735_fee.middleFee (lin3e41_tow.dP d)
   (lin3e570_row.rowPrice d r (S h)),None,Some (lin3e570_slots.savedAt d r h (rowGap d r j))).
Proof.
 intro h. unfold h. rewrite (fields_at d r j 2 ltac:(lia)).
 apply lin3e735_only.just_two. unfold thirdDate. rewrite Nat.add_mod by lia.
 replace (4*j) with (j*4) by lia. now rewrite Nat.mod_mul by lia.
Qed.
Theorem fields_pair d r j : let h:=thirdDate j in
 returnFields d r (h+3)=((h+3)/2,lin3e525_tick.sixGap (lin3e41_tow.dP d),
   Some (lin3e570_slots.feeAt d r h),Some (lin3e570_slots.savedAt d r h (rowGap d r j))).
Proof.
 intro h. unfold h. rewrite (fields_at d r j 3 ltac:(lia)).
 apply lin3e570_slots.odd_slots. unfold thirdDate. rewrite Nat.add_mod by lia.
 replace (4*j) with (2*j*2) by lia. now rewrite Nat.mod_mul by lia.
Qed.
End lin3i09_fee.

Module lin3f23_bottom.
Import lin3b2_rle lin3e20_zone lin3e17_ret lin3e77_real lin3e734_hold.
Lemma frozen_rear P g T :
 den (runsB P (Some g) T) 0inf=Bword P g (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den.
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 unfold Bword. cbn. reflexivity.
Qed.
End lin3f23_bottom.

Module lin3f30_ten.
Import List lin3e20_zone lin3e105_skel lin3e93_sweep.
Definition looseK (k:kd) := match k with KE=>KV | _=>KE end.
Definition looseH (k:kd) h := match k with K1=>flipH h | _=>h end.
Definition looseQ (k:kd) h q := match k with K1=>if Nat.eqb h 1 then 3+q else 2+q | _=>3+q end.
Lemma loose_end k h q b : k<>KV ->
 kend (k,h,q,2) true b=Some (looseK k,looseH k h,looseQ k h q,b).
Proof. destruct k;intro J;[reflexivity|reflexivity|congruence]. Qed.
Lemma trailRuns_cat a : forall b R,trailRuns (a++b) R=trailRuns a (trailRuns b R).
Proof. induction a as [|x a IH];intros b R;[reflexivity|]. cbn [app trailRuns]. rewrite IH. reflexivity. Qed.
End lin3f30_ten.

Module lin3f55_class.
Import lin3e723_intro lin3e42_fast lin3f27_link lin3e714_train lin3e735_band lin3e723_word lin3e707_cost lin3e131_tgw.
Lemma word_from_price D g : RegA D -> 128<=D -> priceB D g -> residueB D g=3 -> wordOK D g.
Proof.
 intros R L Pr Rs. destruct (full_cost D g L Pr Rs) as (J & (U & V) & M).
 split;[exact (bchk_fz _ _ (child_length _ (proj1 (proj2 R))) ltac:(lia) J)|].
 split;[|exact (conj V M)]. intros q Q.
 eapply Z.le_trans;[|exact U]. apply small_cost;[lia|].
 exact (Nat.le_trans _ _ _ Q (limit_mono (2*D+1) (2*D+3) ltac:(lia))).
Qed.
End lin3f55_class.

Module lin3f80_f30_ten.
Import List lin3f23_read lin3b2_rle lin3e17_val lin3e20_zone lin3f10_guard lin3e714_reserve lin3e105_skel lin3e93_sweep lin3e739_pay lin3e525_tick
 lin3e718_object lin3e714_train lin3f17_item lin3f30_ten.
Local Opaque p4.
Theorem loose_link mg C k h q s g :
 rOK mg -> 128<=C -> k<>KV -> looseBand C g -> Z.to_nat (mg-536870912)+(C+38)<=q -> q+C+1<=limit C ->
 margin mg (p4 C) k h q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (mg+1) (p4 (PEof C)) (looseK k) (looseH k h) (looseQ k h (q+C+1)) (rN g) e /\
  forall T,den (trailRuns [sixGap C] (runsA C (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L J [G B] Q U H.
 destruct (lin3f17_item.paid_train mg k h ltac:(unfold rOK in R0;lia) J C q s L ltac:(lia) U H) as (a & Tr & Va).
 destruct (lin3f23_read.unit_end mg C (PEof C) k h (q+C+1) _ _ _ a g s R0 L ltac:(unfold PEof;lia) ltac:(unfold PEof;lia) U J (or_introl G) ltac:(lia) (loose_end k h (q+C+1) (rN g) J) Tr Va) as (b & O & F).
 do 2 eexists. exists b. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split;[exact F|].
 intro T. rewrite (view_unit [sixGap C] C g T ltac:(lia)). reflexivity.
Qed.
End lin3f80_f30_ten.

Module lin3f80_f31_pair.
Import lin3b2_rle lin3e20_zone lin3e525_tick lin3f10_guard lin3e714_train lin3e718_object lin3f23_bottom lin3f27_link lin3f31_pair lin3e93_sweep
 lin3e714_reserve.
Local Opaque lin3e93_sweep.p4.
Theorem bottom_pair1 mg P h y g q s : h<=1 ->
 rOK mg -> rOK (mg+2) -> 128<=P -> feeOK1 P y -> wordOK P g ->
 Z.to_nat (mg-536870912)+(P+40)<=q -> q+3*P+12<=limit P ->
 margin mg (p4 P) K1 (1-h) q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (mg+2) (p4 (Pnx P)) K1 (1-h) (q+3*P+9) 3 e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros Hh R0 R2 L Fee (Chk & Wl & Wu & Wr) Q Lim H.
 assert (R1:rOK (mg+1)) by (unfold rOK in *;lia).
 destruct (bottom_unit1 mg P F1 h y q s Hh R0 L ltac:(discriminate) Fee Q ltac:(lia) H) as (e & O & M).
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L1.
 destruct (word_one (mg+1) P h (q+P+4-h) e g Hh R1 ltac:(replace (mg+1+1)%Z with (mg+2)%Z by (clear;lia);exact R2) L
   ltac:(unfold Pnx;lia) ltac:(clear - Hh Q L1 Lim;lia) ltac:(clear - Hh L Q;lia) Chk
   (conj (Wl (q+P+4-h+h+(2*P+3)) ltac:(clear - Hh Q L1 Lim;lia)) Wu) M) as (a & It & End).
 rewrite Wr in End. replace (mg+1+1)%Z with (mg+2)%Z in End by lia.
 do 2 eexists. exists a.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) It)|].
 split.
 - replace (q+3*P+9) with (q+P+4-h+h+(2*P+3)+2) by lia. exact End.
 - intro T. rewrite (view_unit [sixGap P] P y _ ltac:(clear - L;lia)),frozen_rear. reflexivity.
Qed.
End lin3f80_f31_pair.

Module lin3v23_word.
(* The same frozen word begins at K1 or at KE, according to its prefix. *)
Import lin3e20_zone lin3e714_reserve lin3e39_sz lin3f10_guard lin3f23_read lin3e723_intro lin3e723_word lin3e707_cost lin3f27_link lin3f14_frozen
 lin3e734_hold lin3e51_wakef lin3e93_sweep lin3e714_train lin3e131_tgw lin3e105_skel lin3e735_band
 lin3v04_frozen lin3e111_marg.
Local Opaque p4 BQ.
Lemma word_ready P g q x :
 128<=P -> ChSz P -> priceB P g -> residueB P g=3 -> q+1<=limit P -> x<=1 ->
 let p:=2*P+3 in
 q+x+p<=limit (Pnx P) /\ (BQ q<=Z.of_N (6*lin3b1_jump.LpN p))%Z /\
 (Z.of_N (6*lin3b1_jump.LpN p)+40<=32*p4 (Pnx P))%Z /\ bchk p g=true /\
 (BQ (q+x+p)<=Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z /\ rN (g-bneed p)=3.
Proof.
 intros L Ch Pb Rb Q X p.
 destruct (full_cost P g L Pb Rb) as (J & W & Z0).
 destruct (upper_room P q L ltac:(pose proof (limit_mono P (2*P+1) ltac:(lia));lia)) as (Rm & Sc & _).
 pose proof (lin3f31_pair.p4_le (2*P+4) (Pnx P) ltac:(unfold Pnx;lia)) as M.
 fold p in Rm,Sc,J,W,Z0.
 assert (A:q+x+p<=limit p) by (unfold limit,p in *;rewrite !Nat.pow_2_r in *;nia).
 pose proof (small_cost p (q+x+p) ltac:(unfold p;lia) A).
 split;[exact (Nat.le_trans _ _ _ A (limit_mono p (Pnx P) ltac:(unfold p,Pnx;lia)))|].
 split;[exact Rm|]. split;[lia|]. split;[exact (bchk_fz _ _ (child_length _ Ch) ltac:(lia) J)|].
 split;[lia|exact Z0].
Qed.
Theorem lone_word r P h q s g : let p:=2*P+3 in h<=1 ->
 (1<=r)%Z -> 128<=P -> ChSz P -> 64<=q -> q+1<=limit P ->
 priceB P g -> residueB P g=3 -> margin r (p4 (Pnx P)) K1 h q 1 s ->
 exists a,BRead s P g a /\ margin r (p4 (Pnx P)) KV (1-h) (q+h+p+3) 3 a.
Proof.
 intros p H1 R L Word Q U B T H.
 destruct (word_ready P g q h L Word B T U H1) as (A & Rm & Sc & G & W & Z0).
 fold p in A,Rm,Sc,G,W,Z0.
 pose proof (frozen_K r (Pnx P) P h q 1 s g H1 (conj R (Z.le_refl _))
   ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) Q A Rm Sc G W (or_introl eq_refl) H) as T0.
 fold p in T0. rewrite Z0 in T0. exact T0.
Qed.
Lemma word_from_E x r P (g:N) q a : x<=1 ->
 rOK r -> 128<=P -> priceB P g -> ChSz P -> residueB P g=3 ->
 65<=q -> q+1<=limit P ->
 margin r (p4 (Pnx P)) KE x q 1 a ->
 exists y,BRead a P g y /\ margin r (p4 (Pnx P)) K1 (1-x) (q+2*P+5+x) 3 y.
Proof.
 intros X0 R1 L Pb Ch Rb Q Lim H2.
 destruct (word_ready P g q x L Ch Pb Rb Lim X0) as (A & Rm & Sc & G & W & Z0).
 replace (q+2*P+5+x) with (q+x+(2*P+3)+2) by lia.
 pose proof (frozen_E r (Pnx P) P true x q 1 a g r (p4 (Pnx P)) X0 R1
   ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) Q
   A Rm Sc G (or_introl (conj eq_refl eq_refl)) W (conj (or_introl eq_refl) H2)) as T0.
 rewrite Z0 in T0. exact T0.
Qed.
End lin3v23_word.

Module lin3xv5_poly.
(* The two nonempty rear fields have the same prerequisites at the
   root and on higher rows. The word alone allows a larger price. *)
Import lin3e42_fast lin3e288_reserve lin3e722_price lin3e722_place lin3e724_save lin3e735_fee
 lin3e271_full lin3e525_tick lin3h101_row lin3i42_link lin3f27_link.
Lemma gap_of_token P G : lin3e724_tok.richToken P (Z.of_N G) -> tokenGap P G.
Proof. intro H. exists (Z.of_N G). split;[exact H|symmetry;apply N2Z.id]. Qed.
Lemma word_slot P n G a b :
 RegA P -> P mod 4=0 -> earlyPrice P a -> (0<=b<=11*4^Z.of_nat P)%Z -> (b mod 4=3)%Z ->
 tokenGap P G -> botOKG P (FE,3) (n,middleFee P b,None,Some (save P G a b)).
Proof.
 intros R D A B M (z & T & ->).
 destruct (save_wide P a b z R D A B T) as (U & V).
 split;[reflexivity|]. split;[exact D|]. split;[exact (middle_band P b R D B M)|].
 exact (conj U (conj (proj1 (proj2 R)) V)).
Qed.
Lemma pair_slot P n G a b c :
 RegA P -> P mod 4=0 -> earlyPrice P a -> earlyPrice P b -> earlyPrice P c ->
 tokenGap P G -> botOKG P (FE,3) (n,sixGap P,Some (train_cost P b c),Some (save P G a b)).
Proof.
 intros R D A B C (z & T & ->).
 destruct (saved_price P a b z R D A B T) as (U & V).
 split;[reflexivity|]. split;[reflexivity|]. split;[exact (good_fee P b c R D B C)|].
 exact (conj U (conj (proj1 (proj2 R)) V)).
Qed.
End lin3xv5_poly.
