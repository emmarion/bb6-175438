(* 14 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb e105_to_e107_skel e105_to_e608_balance e110_to_h08_path e111_to_e612_bound
 e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e138_to_e758_atom e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e206_to_e742_upper
 e20_to_ex5_tie e232_to_e493_land e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge
 e30_to_e40_chk e343_to_e695_law e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e448_to_f23_slots
 e472_to_e741_even e476_to_e683_wake e491_to_e706_join e51_to_e111_item e544_to_h24_row e586_to_e762_edge e601_to_zh2_arm e683_to_e758_ice
 e713_to_e722_cap e714_to_x04_gap e74_to_e196_spill e77_to_perf_ta e84_to_e714_step e84_to_zq_form e93_to_e612_life.
From L3 Require lin3e724_tok.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e687_gate.
Import lin3e584_space lin3e687_row lin3e687_plan lin3e597_height.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e584_plan.amount lin3e642_pay.visits_left lin3h17_e546_gate.rootLimit lin3e606_gate.LevelInv
 lin3e93_sweep.p4 dbAt lin3e197_guard.minGap lin3e91_chain.thrD.
Lemma contact_increases k z :
 contactHeight k<=dbAt k z.
Proof.
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as A.
 pose proof (altitude_mono k 1 (S z) (le_n_S _ _ (Nat.le_0_l _))) as B.
 destruct (touch_prices k z) as [C D]. destruct (touch_prices k 0) as [F G].
 change (dbAt k 0<=dbAt k z). lia.
Qed.
End lin3e687_gate.

Module lin3e690_price.
Import lin3e476_step lin3e584_plan lin3e687_row lin3e618_range lin3e687_range lin3e213_train lin3e93_sweep.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left lin3h17_e546_gate.rootLimit lin3e606_gate.LevelInv p4 dbAt lin3e197_guard.minGap
 lin3e91_chain.thrD.
Definition lowAt k z (t:bool) := dbAt k z+(if t then 20 else 19).
Definition highAt k z t := sizeLimit t (altitude k (S z)).
Definition affordable k z t u := lowAt k z t<=u<=highAt k z t.
Lemma bracket k z t u g :
 fitsDepth k z t u g <->
 affordable k z t u /\ (Z.of_nat g<=p4 (altitude k (S z)-3))%Z.
Proof.
 unfold fitsDepth,affordable,lowAt,highAt,reserve_at. destruct t;intuition lia.
Qed.
End lin3e690_price.

Module lin3e694_law.
Import lin3r_rules lin3e221_loop lin3e476_step lin3e584_plan lin3e584_space lin3e525_depth lin3e548_count lin3e606_gate lin3e687_row lin3e687_plan
 lin3e91_chain lin3e93_sweep.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left lin3h17_e546_gate.rootLimit lin3e602_seed.measuredSeed LevelInv dbAt.
Definition driveSize k z t u :=
 altitude k z+3<=reserve_at t u /\ u+3<=dbAt k z.
End lin3e694_law.

Module lin3e721_restore.
Import lin3r_rules lin3e221_loop lin3e584_plan lin3e606_gate lin3e683_rank lin3e683_fold lin3e608_fold lin3e684_sweep lin3e681_map lin3e618_gap
 lin3e618_stamp lin3e599_paid lin3e136_foldv lin3e684_advance lin3e721_fund lin3e93_sweep.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight lin3e476_step.reserve_at countItems lin3e605_dispatch.inRange
 lin3e573_guard.nextHeight p4 vsweepV mass rank outDigit outGap restored LevelInv entryGap lin3e626_kind.suffix.
Theorem rank_gate m z xs s W G a y t u I :
 let k:=level m in let T:=mass s W G a (ilenV xs) in
 8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=rank s+countItems xs ->
 Rep s W G -> vsweepV s xs=Some y -> endTests m T I u t y ->
 funded m t u /\ foldGate m t u T I (counted m s W G a (itemsV xs)).
Proof.
 intros k T K HZ DZ L R V E. destruct E as [h H P B|c r O C F A].
 - pose proof (price_from_rank m z _ _ _ _ _ _ K HZ DZ L V false) as D.
   split;[exact D|]. apply proj1 in D. exact (toMarker _ _ _ _ _ _ _ _ _ _ (proj1 D) R (sweep_lawCV _ _ _ V) H P B).
 - pose proof (price_from_rank m z _ _ _ _ _ _ K HZ DZ L V true) as D.
   split;[exact D|]. apply proj1 in D. exact (toFrozen _ _ _ _ _ _ _ _ _ _ _ (proj1 D) R (sweep_lawCV _ _ _ V)
      O (proj1 (proj2 D)) C F A).
Qed.
Theorem rank_return m z xs s W G a y t u I c :
 let k:=level m in let T:=mass s W G a (ilenV xs) in
 8<=k -> 1<=z -> k-8<=z -> altitude k z+100<=rank s+countItems xs ->
 c0 -[tm]->+ c -> c=counted m s W G a (itemsV xs) ->
 Rep s W G -> vsweepV s xs=Some y -> endTests m T I u t y ->
 exists dst,c -[tm]->+ dst /\ afterSweep m t u T I dst.
Proof.
 intros k T K H D L B Eq R V E. subst c.
 destruct (rank_gate m z xs s W G a y t u I K H D L R V E) as [[Long Pay] Gate].
 pose proof (proj1 (proj2 (proj2 Long))) as N.
 destruct (exact_fields m t u T I _ ltac:(unfold k,level in K;lia) B Gate N)
   as (gd & dst & P & Eq & A).
 pose proof (restore_request _ _ _ (fields_full _ _ _ _ _ _ A) Pay) as Restore.
 exists dst. split;[exact P|].
 assert (F:outGap m t u T I=gd).
 { change (Z.to_nat (entryGap m t u T I)=gd). rewrite <-Eq. apply Nat2Z.id. }
 unfold afterSweep. rewrite F. exact (conj Eq (conj A (conj Long Restore))).
Qed.
End lin3e721_restore.

Module lin3e724_save.
Import List lin3e0_fastphi lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge lin3e35_kap lin3e35_hcr lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper
 lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e723_intro lin3e105_skel lin3e123_chk lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma cost_frozen P :
 (P mod 4=0)%nat ->
 let h:=Z.of_N (frozenCost P) in let A:=4^Z.of_nat P in
 0<=h<=512*(A*A) /\ h mod 4=0.
Proof.
 intros D h A. unfold h,frozenCost. rewrite bneedV_Z,LpF_eq by lia.
 pose proof (pow4_L (2*P+2)) as E.
 replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P)) in E by lia.
 rewrite !Z.pow_add_r in E by (clear;lia).
 change (4^3) with 64 in E. pose proof (LpN_lin (2*P+2)). unfold A. replace (2*P+3-1)%nat with (2*P+2)%nat by lia. split;[split;lia|].
 apply Nat.mod_divide in D;[|lia]. destruct D as [w ->]. lia.
Qed.
Lemma saved_poly A p L O E b a Y h z :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> b<=11*A -> 0<=a -> 4*a<=A ->
 16384*(A*A)<=Y -> 0<=h<=512*(A*A) -> 5*Y<=4*z<=128*Y ->
 let g:=z-4+4*a-(24*L-9*p-4)-(8*L-3*p-4) in
 0<=g /\ Y<=g-4-(128*A*b+E-(-(14*p+36)))-4-h<=64*Y.
Proof.
 intros H U V J B F D M L0 W S0 C Z0 g.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) M).
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) D).
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold g. split;lia.
Qed.
(* The price saved for the next row, for any second price up to 11 * 4^P and any token between 5/4 and 32 times 4^(Pnx P). *)
Theorem save_wide P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> 0<=b<=11*4^Z.of_nat P ->
 (5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P))%Z /\ (z mod 4=3)%Z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D (A & X & _) (B & H) (Z0 & V) g.
 pose proof (proj1 R) as L. pose proof (proj1 L) as W.
 destruct (cost_frozen P D) as [Cost Digit].
 assert (U:16384*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite p4_eq. unfold Pnx. replace (Z.of_nat (4*P+8)) with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8)) by lia.
   rewrite !Z.pow_add_r by (clear - W;lia). change (4^8) with 65536.
   pose proof (Z.pow_pos_nonneg 4 (2*Z.of_nat P) ltac:(clear;lia) ltac:(clear - W;lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(clear;lia) ltac:(clear - W;lia)). nia. }
 destruct (saved_poly _ _ _ _ _ b a _ _ _ (A_big _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (L_A _ L) (og_full P R) (OGPE_R _ L) B H A X U Cost Z0) as [F E].
 pose proof (A_big _ L). assert (0<p4 (Pnx P)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;(clear;lia)).
 assert (T:Z.of_N g=z-4+4*a-KR P-tollL P-4-
   (128*4^Z.of_nat P*b+PEc (S P) (KR P) true-psiE0f P)-4).
 { unfold g,save,hold,gz. rewrite <-(psiE0f_eq P R),<-(cOv4_eq P R).
   rewrite (Z2N.id z) by lia. unfold tollL.
   assert (K:0<=z-4+4*a-KR P-(lin3d25_window.UoN P+lin3s6_kd.KdC P)).
   { rewrite (KR_R P L),(UK_R P L). exact F. }
   rewrite (Z2N.id _ K). apply Z2N.id.
   rewrite (KR_R P L) at 1. rewrite (UK_R P L). unfold psiE0f. lia. }
 unfold tollL in T. rewrite (KR_R P L) in T at 1. rewrite (UK_R P L) in T. unfold psiE0f in T.
 split;[unfold priceB;(clear - E T g;lia)|].
 assert (M:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;lia).
 apply Nat2Z.inj. unfold residueB,rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 apply Nat.mod_divide in D;[|(clear;lia)]. destruct D as [w D].
 pose proof (f_equal Z.of_nat D) as N. rewrite Nat2Z.inj_mul in N.
 change (Z.of_nat 4) with 4 in N. clear - D Digit E H0 M T U V g;lia.
Qed.
Theorem saved_price P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> earlyPrice P b ->
 richToken P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D A (B & H & _) (Z0 & V). pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as F. assert (N:0<=p4 (Pnx P)) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 assert (Z1:5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P)) by (clear - Z0 N;lia).
 exact (save_wide P a b z R D A ltac:(clear - B H F;lia) (conj Z1 V)).
Qed.
End lin3e724_save.

Module lin3e740_finish.
Import lin3r_rules lin3e221_loop lin3e584_plan lin3e683_rank lin3e683_fold lin3e608_fold lin3e105_skel lin3e626_kind lin3b2_rle lin3e136_foldv
 lin3e684_advance lin3e714_reserve lin3e714_train lin3e740_train lin3e740_end lin3e721_restore lin3e740_test lin3e233_pass lin3e131_foldw
 lin3e126_foldz lin3e727_six lin3e93_sweep.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight lin3e476_step.reserve_at countItems lin3e605_dispatch.inRange
 lin3e573_guard.nextHeight p4 mass lin3e681_map.outDigit lin3e681_map.outGap lin3e599_paid.restored lin3e606_gate.LevelInv lin3e618_gap.entryGap
 suffix.
Definition finalItems P p := [VW (WO (ZO (lastObj p (finishPay P))))].
End lin3e740_finish.

Module lin3e756_wide.
Import String lin3r_rules lin3e584_plan lin3e687_row lin3e221_loop lin3e476_step lin3e606_gate lin3e605_dispatch lin3e687_range lin3e690_price
 lin3e694_law lin3e643_bridge lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque LevelInv altitude p4 inRange.
Section Far. Context {ic:lin3e476_step.Far}.
Inductive route := Outer | Inner | Early.
Definition band k z t u g (h:route) :=
 match h with
 | Early => z+6<=k /\ driveSize k z t u /\ (Z.of_nat g<=p4 (dbAt k z-1))%Z
 | _ => (match h with Outer => z=0 | _ => 0<z end) /\ z+7<=k /\
        affordable k z t u /\ (Z.of_nat g<=p4 (altitude k (S z)-3))%Z
 end.
Definition Wide n t u g r z h src :=
 LevelInv n t u g r src /\ band (level n) z t u g h.
End Far.
End lin3e756_wide.

Module lin3e757_bound.
Import String lin3b2_rle lin3e584_plan lin3e687_row lin3e221_loop lin3e476_step lin3e687_range lin3e690_price lin3e608_fold lin3e681_map
 lin3e684_advance lin3e740_train lin3e740_finish lin3e98_frz0 lin3e38_lvk lin3e107_cfold lin3e213_train lin3e216_room lin3e246_mass lin3e618_low
 lin3e618_room lin3e618_gap lin3e687_gate lin3e740_end lin3e727_six lin3e756_wide lin3e136_foldv lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv altitude p4 lin3e605_dispatch.inRange lin3e626_kind.suffix trainRoom endSize afterSweep dbAt.
Definition span s W G a := a+clS s W+N.to_nat G.
Lemma paid_length P e a L :
 P+8<=e -> (Z.of_nat a<=p4 (e-5))%Z -> (Z.of_nat L<=17*p4 P)%Z ->
 (Z.of_nat (a+L)<=p4 (e-4))%Z.
Proof.
 intros E A B.
 pose proof (compare_p4 (S (S (S P))) (e-5) ltac:(lia)) as X.
 rewrite !fourS in X. replace (e-4) with (S (e-5)) by lia. rewrite fourS. lia.
Qed.
Lemma marker_length P q p :
 trainRoom P q p -> (Z.of_nat (ilenV (finalItems P p))<=17*p4 P)%Z.
Proof.
 intros (L & D & _).
 change (Z.of_nat (trainMass (S (S p))+(15+N.to_nat (N.of_nat (finishPay P)))+0)<=17*p4 P)%Z.
 unfold finishPay. pose proof (mass_formula (S (S p))).
 pose proof (compare_p4 (S (S p)) P ltac:(lia)).
 pose proof (p4_lin P ltac:(lia)) as J. rewrite <-p4_eq in J. lia.
Qed.
Lemma word_length P q p :
 trainRoom P q p ->
 (Z.of_nat (List.length (fzBL (S p) (Nfz (S p)))+finishPay P)<=17*p4 P)%Z.
Proof.
 intros (L & D & _). pose proof (frozen_cells (S p) ltac:(lia)).
 pose proof (compare_p4 (S p) P ltac:(lia)). unfold finishPay. lia.
Qed.
Definition ceiling m z t u P :=
 let k:=level m in let e:=altitude k (S z) in
 z+7<=k /\ dbAt k z+3<=reserve_at t u /\ u+5<=e /\ P+8<=e.
Theorem span_renew m z t u P T I dst :
 let e:=altitude (level m) (S z) in
 ceiling m z t u P -> (Z.of_nat T<=p4 (e-4))%Z -> (I<=p4 (S u))%Z ->
 afterSweep m t u T I dst ->
 Wide m t u (outGap m t u T I) (outDigit t T I) z (if z =? 0 then Outer else Inner) dst.
Proof.
 intros e (K & H & U & _) A B (E & Inv & _).
 pose proof (change_cap t u). pose proof (contact_increases (level m) z).
 pose proof (small_offset m u (contact_floor m t u ltac:(lia))).
 pose proof (total_room u e T U A).
 assert (F:fitsDepth (level m) z t u (outGap m t u T I)).
 { split;[exact H|]. split.
   - unfold lin3e618_range.sizeLimit. fold e. destruct t;lia.
   - rewrite E. unfold entryGap. fold e. lia. }
 pose proof (proj1 (bracket _ _ _ _ _) F) as R.
 split;[exact Inv|]. destruct (Nat.eqb_spec z 0);cbn [band];split;try lia;exact (conj K R).
Qed.
End lin3e757_bound.

Module lin3e758_law.
Import lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e683_rank lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_ice lin3e136_foldv lin3e93_sweep.
Local Opaque p4 rank vmk vtrain vend vendV vfrzW lin3e133_foldv.vfrzV cash delta expense.
Lemma object_cost s o t :
 valid s -> vobjW s o=Some t -> expense s (olenZ1 o) t.
Proof.
 intros A H. destruct o as [[hs g|p g|hs g]|hs g].
 2:exact (frozen_B_cost _ _ _ _ A H).
 all:cbn [vobjW vobjZ vobj olenZ1 olen1] in *;
     destruct (vtrain s hs) as [u|] eqn:D;[|discriminate];
     refine (plus_cost _ _ _ _ _ (train_cost _ _ _ A D) _).
 - exact (end_cost _ _ _ _ 15 (train_paid _ _ _ A D) H ltac:(lia)).
 - exact (end_cost _ _ _ _ 14 (train_paid _ _ _ A D) H ltac:(lia)).
 - exact (endV_cost _ _ _ (train_paid _ _ _ A D) H).
Qed.
Lemma item_cost s x t :
 valid s -> vitemV s x=Some t -> expense s (ilenV1 x) t.
Proof.
 intros A H. destruct x as [[o|g]|p g].
 - exact (object_cost _ _ _ A H).
 - change (vmk s g=Some t) in H. pose proof (marker_rank _ _ _ H).
   exact (atom_cost s g t 6 ltac:(lia) (marker_atom _ _ _ A H) ltac:(lia)).
 - cbn [vitemV] in H. destruct (1<=?p) eqn:L;[|discriminate].
   exact (frozen_V_cost _ _ _ _ A (proj1 (Nat.leb_le _ _) L) H).
Qed.
Local Transparent expense.
Theorem sweep_cost s xs t :
 valid s -> vsweepV s xs=Some t ->
 (Z.of_nat (ilenV xs)+delta t-delta s<=8192*(cash t-cash s))%Z.
Proof.
 change (valid s -> vsweepV s xs=Some t -> expense s (ilenV xs) t).
 induction xs as [|x xs IH] in s |- *;intros A H;cbn [vsweepV ilenV] in *.
 - injection H as <-. unfold expense. lia.
 - destruct (vitemV s x) as [u|] eqn:D;[|discriminate].
   exact (plus_cost _ _ _ _ _ (item_cost _ _ _ A D)
     (IH u (stay_valid _ _ _ _ A (vitemVC_ok _ _ _ D)) H)).
Qed.
Local Transparent cash delta.
Lemma initial_cap s : valid s -> (delta s<=4*cash s)%Z.
Proof.
 destruct s as [[[k hd] q] I]. intro V.
 pose proof (proj1 (valid_bound _ _ _ _ V)). pose proof (rank_base k hd q I).
 cbn [delta snd]. lia.
Qed.
End lin3e758_law.

Module lin3e769_width.
Import String lin3e584_plan lin3e687_row lin3e221_loop lin3e476_step lin3e606_gate lin3e694_law lin3e681_map lin3e684_advance lin3e20_zone
 lin3e618_low lin3e618_room lin3e618_gap lin3e756_wide lin3e757_bound lin3e596_reserve lin3e514_deficit lin3e223_place lin3e565_seed lin3e35_kap
 lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque LevelInv altitude p4 lin3e605_dispatch.inRange lin3e626_kind.suffix lin3e740_train.trainRoom lin3e740_train.endSize afterSweep dbAt.
Definition upperLimit k z (early:bool) :=
 if early then dbAt k z+2 else altitude k (S z).
Definition outputRoute z (early:bool) :=
 if early then Early else if Nat.eqb z 0 then Outer else Inner.
Definition sweepRoom m z (early:bool) t u P :=
 let k:=level m in
 if early then z+6<=k /\ driveSize k z t u /\ P+8<=dbAt k z+2
 else ceiling m z t u P.
Lemma scale_room m z early t u P :
 sweepRoom m z early t u P -> P+8<=upperLimit (level m) z early.
Proof.
 destruct early;unfold sweepRoom,ceiling,upperLimit;cbv zeta;tauto.
Qed.
Lemma reserve_floor m t u g r c :
 LevelInv m t u g r c -> S (P0K (level m))<=u.
Proof.
 intros (_ & _ & _ & _ & _ & H & _).
 pose proof (proj2 (reserve_prices (level m))) as Size.
 unfold thirdSize,upstairs,upperP,Pnx,PK in Size. unfold reserve_at in H. lia.
Qed.
Theorem span_all m z early t u P T I dst :
 let e:=upperLimit (level m) z early in
 sweepRoom m z early t u P -> (Z.of_nat T<=p4 (e-4))%Z -> (I<=p4 (S u))%Z ->
 afterSweep m t u T I dst ->
 Wide m t u (outGap m t u T I) (outDigit t T I) z (outputRoute z early) dst.
Proof.
 destruct early;[|exact (span_renew m z t u P T I dst)].
 intros e (K & H & _) A B (E & Inv & _).
 pose proof (change_cap t u).
 pose proof (small_offset m u (reserve_floor _ _ _ _ _ _ Inv)).
 assert (U:u+5<=e) by (unfold e,upperLimit;pose proof (proj2 H);lia).
 pose proof (total_room u e T U A).
 split;[exact Inv|]. split;[exact K|]. split;[exact H|].
 rewrite E. unfold entryGap.
 replace (dbAt (level m) z-1) with (e-3) by (unfold e,upperLimit;lia).
 lia.
Qed.
End lin3e769_width.

Module lin3i14_entry.
Import String lin3r_rules lin3e584_plan lin3e221_loop lin3e476_step lin3e606_gate lin3e690_price lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque altitude p4 lin3e605_dispatch.inRange.
Definition iceAfter m u gd (src:Q*tape) :=
 (lin3e606_gate.LevelInv (ic:=true)) m true u gd (gd mod 4) src /\
 lin3e684_fund.longReserve m true u /\
 (lin3e599_paid.restored (ic:=true)) m (lin3e476_step.reserve_at true u) src.
Theorem ice_after m u gd (src:Q*tape) :
 3<=m -> 8<=level m -> c0 -[tm]->+ src ->
 src=lin3e96_ind.DthAt (S m) (lin3e91_chain.Fb1R (S m)) false gd (lin3h84_ice.iceFar (S u)) ->
 lin3e358_entry.room_after m gd (3*p4 (u-17))%Z ->
 lin3e584_plan.altitude (level m) (S (level m-8))+80<=u-17 ->
 iceAfter m u gd src.
Proof.
 intros M K B E Rm A.
 assert (RA:lin3e476_step.reserve_at true u=u-17) by reflexivity.
 pose proof (lin3e721_fund.reserve_depth m true u (S (level m-8)) K ltac:(clear;lia) ltac:(clear;lia) ltac:(rewrite RA;exact A)) as (L & D1).
 pose proof L as (Fit & _ & N & D & _).
 assert (V:(lin3e606_gate.LevelInv (ic:=true)) m true u gd (gd mod 4) src).
 { unfold lin3e606_gate.LevelInv. cbv zeta. rewrite RA in *.
   split;[exact M|]. split;[exact B|]. split;[exact Fit|]. split;[exact Rm|]. split;[exact E|].
   split;[exact N|reflexivity]. }
 split;[exact V|]. split;[exact L|].
 exact ((lin3e599_paid.restore_request (ic:=true)) m _ src ((lin3e606_gate.fields_full (ic:=true)) _ _ _ _ _ _ V) D1).
Qed.
Lemma room_less m gd (d d':Z) : (d'<=d)%Z -> lin3e358_entry.room_after m gd d -> lin3e358_entry.room_after m gd d'.
Proof. intros L H k K. specialize (H k K). lia. Qed.
Lemma ice_wide m u gd z (src:Q*tape) :
 iceAfter m u gd src -> 0<z -> z+7<=level m -> lin3e690_price.affordable (level m) z true u ->
 (Z.of_nat gd<=p4 (lin3e584_plan.altitude (level m) (S z)-3))%Z ->
 (lin3e756_wide.Wide (ic:=true)) m true u gd (gd mod 4) z lin3e756_wide.Inner src.
Proof.
 intros (V & _) Z0 Z7 Af G. split;[exact V|]. cbn [lin3e756_wide.band].
 exact (conj Z0 (conj Z7 (conj Af G))).
Qed.
End lin3i14_entry.

Module lin3v17_cstep.
Import List lin3e221_loop.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund.
Definition WkI n z (t:bool) u : Prop :=
 lin3e690_price.affordable (level n) z t u \/
 (t=true /\ exists u',u=S u' /\ lin3e690_price.affordable (level n) z true u').
End lin3v17_cstep.

Module lin3f78_len.
Import List lin3r_round lin3k_phi lin3e17_val lin3e98_frz0 lin3s3_vdesc lin3e133_vlife lin3e106_cons lin3b1_jump lin3e0_fastphi lin3e105_skel
 lin3e136_foldv lin3e131_foldw lin3e126_foldz lin3e107_cfold lin3e133_foldv lin3e740_finish lin3e740_end lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX lin3e107_sweep.vfrzX vmk vend p4
 lin3e111_marg.BQ.
Lemma train_cells n : tlenN (dtsN n)+4<=3*Lp n+1.
Proof.
 induction n as [|n IH];[cbn;lia|].
 cbn [dtsN tlenN Lp]. rewrite N2Nat.inj_mul,LpF_eq,LpN_eq,Nat2N.id.
 change (N.to_nat 6) with 6. lia.
Qed.
Lemma Lp_p4 n : (3*Z.of_nat (Lp n)+1=p4 (S n))%Z.
Proof.
 induction n as [|n IH].
 - rewrite p4S',p4_eq. cbn. lia.
 - cbn [Lp]. rewrite (p4S' (S n)). lia.
Qed.
Lemma p4_up a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma p4_lin n : (4*Z.of_nat n+40<=p4 (n+3))%Z.
Proof.
 induction n as [|n IH].
 - rewrite p4_eq. cbn. lia.
 - change (S n+3) with (S (n+3)). rewrite p4S'. lia.
Qed.
Lemma p4_lin' P : 3<=P -> (4*Z.of_nat P+28<=p4 P)%Z.
Proof. intro H. pose proof (p4_lin (P-3)) as E. replace (P-3+3) with P in E by lia. lia. Qed.
Lemma pay_Z P : Z.of_nat (finishPay P)=p4 P.
Proof. unfold finishPay. pose proof (p4_up 0 P ltac:(lia)) as E. rewrite (p4_eq 0) in E. cbn in E. lia. Qed.
Lemma train_len P p : p+2<=P -> 3<=P -> (Z.of_nat (ilenV (finalItems P p))<=6*p4 P)%Z.
Proof.
 intros H H3. cbn [finalItems ilenV ilenV1 ilenW1 olenZ1 olen1 lin3e233_pass.lastObj]. rewrite Nat2N.id.
 pose proof (train_cells (S (S p))) as T. pose proof (Lp_p4 (S (S p))) as E.
 pose proof (p4_up (S (S (S p))) (S P) ltac:(lia)) as M. rewrite (p4S' P) in M.
 pose proof (pay_Z P) as Y. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
Lemma plain_len P p : p+2<=P -> 3<=P ->
 (Z.of_nat (length (fzBL (S p) (Nfz (S p)+finishPay P)))<=6*p4 P)%Z.
Proof.
 intros H H3. unfold fzBL. rewrite !length_app,!lin3e107_cons.len_p1,flat_len.
 pose proof (rl_fz (S p)) as R. pose proof (Lp_p4 (S p)) as E.
 pose proof (p4_up (S (S p)) P ltac:(lia)) as M.
 pose proof (pay_Z P) as Y. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
Lemma frozen_len P p Y : Tp :: T1 :: Y=XV (S p) (2*Lp (S p)-1) -> p+2<=P -> 3<=P ->
 (Z.of_nat (length (fzWL (S p) Y (NV (S p)+finishPay P)))<=6*p4 P)%Z.
Proof.
 intros EY H H3. rewrite (fzWL_len (S p) Y ltac:(lia) EY).
 pose proof (Lp_p4 (S p)) as E. pose proof (p4_up (S (S p)) P ltac:(lia)) as M.
 pose proof (pay_Z P) as Z. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
End lin3f78_len.

Module lin3x04_spent.
Import List lin3e0_fastphi lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge lin3e35_kap lin3e35_hcr lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper
 lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e723_intro lin3e105_skel lin3e123_chk lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Theorem saved_price2 P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> 0<=b<=11*4^Z.of_nat P ->
 richToken P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof. intros R D A B (Z0 & V). assert (N:0<=p4 (Pnx P)) by (rewrite p4_eq;apply Z.pow_nonneg;lia). assert (Z1:5*p4 (Pnx P)<=4*z<=128*p4 (Pnx P)) by (clear - Z0 N;lia). exact (lin3e724_save.save_wide P a b z R D A B (conj Z1 V)). Qed.
Lemma toll_eleven P : RegA P -> tollL P<=11*4^Z.of_nat P.
Proof.
 intro R. pose proof (proj1 R) as L. pose proof (n_A _ L). pose proof (L_A _ L). unfold tollL. rewrite (UK_R P L). lia.
Qed.
End lin3x04_spent.
