(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e12_ret d31_to_e16_pi e106_to_e194_cut e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e27_to_e28_merge e27_to_e38_up
 e27_to_xv8_fall e290_to_e549_weight e30_to_e40_chk e313_to_e593_input e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e491_to_e706_join
 e499_to_e512_hit e516_credit_to_credit e84_to_zq_form e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e522_origin.
Import lin3e9_inv lin3e20_zone lin3e27_geo lin3e223_place lin3e38_k2 lin3e511_scale lin3e35_kap lin3e514_deficit lin3e511_price lin3e511_rem
 lin3e515_fund lin3e39_link lin3e238_poly lin3e238_formula lin3e238_range lin3e39_inst lin3e516_origin lin3e516_value lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque c2K lin3e227_relay.balanceAt lin3h16_e512_range.payout lin3h16_e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap
 kap2K lin3e504_age.aged lin3h15_e504_hist.due lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
Definition skew ka := -3*Z.of_nat (upstairs ka)-9.
Definition floorPart ka := 6400+p4 ka*32000.
Definition variation ka d := (87+30*p4 ka)*bump d.
End lin3e522_origin.

Module lin3e534_rise.
Import lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e9_inv.btoks lin3r13_psi.psi p4 lin3e190_merge.mass.
Lemma paid_large p z x : p+2<=z -> (p4 (S z)<=x)%Z ->
 (64*p4 p<=Z.of_nat (Z.to_nat x))%Z.
Proof.
 intros B M. pose proof (compare_p4 (p+3) (S z) ltac:(lia)) as H.
 replace (p+3) with (S (S (S p))) in H by lia. rewrite !fourS in H. rewrite fourS in M.
 pose proof (four_pos p). rewrite Z2Nat.id by lia. lia.
Qed.
End lin3e534_rise.

Module lin3e546_order.
Local Open Scope nat_scope.
Notation due_floor := (@lin3h17_e546_order.due_floor false).
Notation older_floor := (@lin3h17_e546_order.older_floor false).
Notation older_index := (@lin3h17_e546_order.older_index false).
Notation later_index := (@lin3h17_e546_order.later_index false).
End lin3e546_order.

Module lin3e551_read.
Import lin3e288_reserve lin3e525_tick lin3e11_inv lin3e34_tr lin3e257_budget lin3e257_forget lin3e504_hist lin3e504_update lin3e505_pay lin3e38_fin
 lin3e223_place lin3e504_band lin3e525_plan lin3e20_zone lin3e546_order lin3e544_head lin3e505_step lin3e505_clock lin3e540_touch.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition visible (z:list lev) : fields :=
 match z with
 | (gs,a,b)::_ => (length gs-1,last gs 0%N,a,b)
 | [] => (0,0%N,None,None)
 end.
Lemma visible_row P rs G a b t :
 visible (lvOf P (rs,G,a,b)::t)=(length rs,G,a,b).
Proof.
 cbn [visible lvOf]. rewrite app_length,last_last. unfold gapsOf.
 rewrite map_length. cbn [length]. rewrite Nat.add_sub. reflexivity.
Qed.
Lemma root_visible ka Q z :
 rootShape ka Q z -> ordinary Q (visible z).
Proof.
 intros (rs & G & a & b & t & -> & _ & _ & H). rewrite visible_row. exact H.
Qed.
Definition sent ka Q z w :=
 visible w=advance ka Q (visible z) /\
 (phaseR (visible z)=3 -> rich (upperP ka) (snd (fst (fst (visible w))))).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due.
Lemma root_exit ka Q rs G a b t :
 (6<=ka)%nat ->
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 lastPaid (upperP ka) (atDate ka Q) rs=exitPay ka Q (length rs) /\
 0<=exitPay ka Q (length rs).
Proof.
 intros K H. destruct (read_root _ _ _ _ _ _ _ H) as [E O].
 pose proof (old_enough _ _ O) as B. change (length rs<=Q)%nat in B.
 unfold lastPaid,atDate. rewrite <-amount_at. split.
 - pose proof (last_out ka Q _ K B) as X. rewrite <-E in X. exact X.
 - rewrite <-mark_out by exact K. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
   pose proof (proj1 (older_floor ka (S Q) (length rs) K)).
   pose proof (proj1 (due_band ka 0 K ltac:(lia))). unfold lo2K in *. lia.
Qed.
End lin3e551_read.

Module lin3e555_age.
Import lin3e257_exit lin3e530_ledger lin3e27_geo lin3e39_link lin3e39_inst lin3e550_gain lin3e554_source lin3e523_paid lin3e554_guard lin3e511_scale
 lin3e522_origin lin3e508_size lin3e516_value lin3e508_dist lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3
 kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice.
Local Transparent exitR.
Definition ageBase ka t := inputAt lam3 (kap3K ka) (initialUpper ka) t.
Definition ageValue ka t j := Nat.iter j (reG lam3 (kap3K ka)) (ageBase ka t).
Lemma age_mass ka t j :
 vL lam3 (kap3K ka) (ageValue ka t j)=
 muL lam3^Z.of_nat j*(lam3^Z.of_nat t*vL lam3 (kap3K ka) (initialUpper ka)).
Proof.
 induction j as [|j IH].
 - change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (scaled_mass _ _ _ _).
 - change (ageValue ka t (S j)) with (reG lam3 (kap3K ka) (ageValue ka t j)).
   rewrite vL_reG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma age_at ka u j :
 (j<=u)%nat -> upperValue ka u j=ageValue ka (u-j) j.
Proof.
 intro J. pose proof (proj1 high_scale) as L.
 unfold upperValue,passAt,exitR,inputAt. rewrite scaled_mass.
 replace (muL lam3^Z.of_nat j*(lam3^Z.of_nat u*vL lam3 (kap3K ka) (initialUpper ka)))
   with (vL lam3 (kap3K ka) (ageValue ka (u-j) j)*lam3^Z.of_nat j).
 - rewrite Z.div_mul by (apply Z.pow_nonzero;lia).
   apply exact_quotient;[lia|]. unfold vL. ring.
 - rewrite age_mass. replace (lam3^Z.of_nat u) with
     (lam3^Z.of_nat (u-j)*lam3^Z.of_nat j) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
   ring.
Qed.
Lemma weight_shift d :
 (1<=d)%nat -> weight (d+2) (d+2-1)=lam3*weight d (d-1).
Proof.
 intro D. unfold lin3h16_e511_scale.weight,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,factorY. rewrite !Nat.sub_0_r.
 replace (d+2-1)%nat with (2+(d-1))%nat by lia.
 replace (5+2*(d+2)-2)%nat with (4+(5+2*d-2))%nat by lia.
 replace (2*(10+4*(d+2))+5)%nat with (16+(2*(10+4*d)+5))%nat by lia.
 rewrite quad_plus, !Nat2Z.inj_add,!Z.pow_add_r by lia.
 replace lam3 with (muL lam2^2*1021^4*p4 16) by reflexivity.
 change (Z.of_nat 2) with 2. change (Z.of_nat 4) with 4. ring.
Qed.
Lemma variation_shift ka t :
 variation ka (2+2*S t)=lam3*variation ka (2+2*t).
Proof.
 unfold variation,bump. replace (2+2*S t)%nat with (2+2*t+2)%nat by lia.
 rewrite weight_shift by lia. ring.
Qed.
End lin3e555_age.

Module lin3e566_stream.
Import lin3e41_tow lin3e288_reserve lin3e213_train lin3e27_geo lin3e39_link lin3e39_inst lin3e549_fee lin3e549_weight lin3e549_error lin3e549_field
 lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill save lin3e271_full.train_cost.
Definition rowCore d r h := cycleCore d r (4+4*h) (1+2*h).
Definition rowGap d r h := paidGap d (rowCore d r h).
Definition rowSend d r h := toRow d (rowCore d r (S h)) (rowGap d r h).
Definition rowReady d r h := cycleReady d (rowCore d r h) (rowGap d r h).
Lemma step_core d r h : 2<=dlam d ->
 rowCore d r (S h)=nextCore d (rowCore d r h).
Proof.
 intro L. unfold rowCore.
 replace (4+4*S h)%nat with (S (S (S (S (4+4*h))))) by lia.
 replace (1+2*S h)%nat with (S (S (1+2*h))) by lia.
 exact (proj2 (proj2 (proj2 (fields_cycle d r (4+4*h) (1+2*h) 0%N L ltac:(lia))))).
Qed.
Lemma restored d x :
 rich (dP d) (paidGap d x) -> Z.of_N (paidGap d x)=fromRow d x-2.
Proof.
 unfold rich,paidGap. pose proof (four_pos (dP d)) as B.
 assert (U:0<4096*(p4 (dP d)*p4 (dP d))) by nia. lia.
Qed.
Theorem row_mass d r h :
 rowReady d r h -> upMass d (rowSend d r h)=projected d (rowCore d r h).
Proof.
 intro H. unfold rowSend. rewrite step_core by exact (proj1 (proj2 (proj1 H))).
 apply ordinary_mass;[exact H|]. apply restored. exact (proj2 (proj2 (proj2 (proj2 H)))).
Qed.
Theorem row_step d r h :
 rowReady d r h -> rowReady d r (S h) ->
 rowSend d r (S h)=sendNext d (rowSend d r h).
Proof.
 intros H B. pose proof (proj1 (proj2 (proj1 H))) as L.
 pose proof (lamNext_ge _ L) as M.
 apply (Z.mul_reg_l _ _ (lamNext (dlam d)-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ (kapLv (dlam d) (dkap d) (dP d)))).
 change (upMass d (rowSend d r (S h))=upMass d (sendNext d (rowSend d r h))).
 rewrite (row_mass _ _ _ B),step_core by exact L.
 unfold upMass,sendNext. rewrite vL_scG. fold (upMass d (rowSend d r h)).
 rewrite (row_mass _ _ _ H). unfold projected,nextCore. rewrite vL_T4G. ring.
Qed.
End lin3e566_stream.

Module lin3e566_weight.
Import lin3e523_paid lin3e524_update lin3e530_ledger lin3e41_tow lin3e27_geo lin3e39_inst lin3e302_pure lin3e549_weight lin3e549_error lin3e549_field
 lin3e566_stream.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill lin3e288_reserve.save lin3e271_full.train_cost.
Definition childWeight P l V := factor P l*(muL l*(l^3*V)).
Definition childStart P l k r :=
 (childWeight P l (vL l k r)-kapLv l k P)/(lamNext l-1).
Definition childTerm P l k r h :=
 inputAt (lamNext l) (kapLv l k P) (childStart P l k r) h.
Lemma start_mass d r : rowReady d r 0 ->
 upMass d (rowSend d r 0)=childWeight (dP d) (dlam d) (vL (dlam d) (dkap d) r).
Proof.
 intro H. rewrite (row_mass _ _ _ H).
 pose proof (proj1 (proj2 (proj1 H))) as L.
 unfold childWeight,projected,rowCore,cycleCore,passAt,inputAt.
 rewrite exit_mass,scaled_mass by lia.
 change (Z.of_nat (1+2*0)) with 1.
 change (Z.of_nat (4+4*0-(1+2*0))) with 3. ring.
Qed.
Lemma start_payment d r : rowReady d r 0 ->
 rowSend d r 0=childStart (dP d) (dlam d) (dkap d) r.
Proof.
 intro H. pose proof (lamNext_ge _ (proj1 (proj2 (proj1 H)))) as M.
 unfold childStart. rewrite <-(start_mass _ _ H).
 unfold upMass,vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
Theorem stream_law d r h :
 (forall i,(i<=h)%nat -> rowReady d r i) ->
 rowSend d r h=childTerm (dP d) (dlam d) (dkap d) r h.
Proof.
 induction h as [|h IH];intro H.
 - exact (start_payment d r (H 0%nat (le_n _))).
 - rewrite row_step by (apply H;lia). rewrite IH by (intros;apply H;lia).
   reflexivity.
Qed.
Theorem stream_mass d r h :
 (forall i,(i<=h)%nat -> rowReady d r i) ->
 upMass d (rowSend d r h)=lamNext (dlam d)^Z.of_nat h*
  childWeight (dP d) (dlam d) (vL (dlam d) (dkap d) r).
Proof.
 intro H. rewrite (stream_law d r h H).
 unfold childTerm,inputAt,upMass. rewrite scaled_mass.
 rewrite <-(start_payment d r (H 0%nat ltac:(lia))).
 rewrite <-(start_mass _ _ (H 0%nat ltac:(lia))). reflexivity.
Qed.
End lin3e566_weight.
