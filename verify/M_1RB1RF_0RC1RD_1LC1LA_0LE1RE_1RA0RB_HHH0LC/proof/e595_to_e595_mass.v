(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e18_cycle e121_to_e202_path e137_to_e293_walk e197_to_e356_size e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e28_to_e28_merge e306_to_e534_residue e311_to_e525_entry e37_to_e127_toti
 e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge e424_to_e580_sound e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route
 e495_to_e498_short e508_to_e510_size e516_to_e581_gate e522_to_e596_marker e540_to_e559_prefix e558_to_e583_call e595_to_e595_range e596_child_to_child
 e83_to_e105_model e89_to_e493_accept h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h50_bridge.
Import Znumtheory Zpow_facts lin3e27_geo lin3e39_link lin3e530_ledger.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma vL_step l k r : vL l k (scG l k r)=l*vL l k r.
Proof. unfold vL,scG. ring. Qed.
Lemma vL_input l k r u : vL l k (inputAt l k r u)=l^Z.of_nat u*vL l k r.
Proof.
 induction u as [|u IH];[change (inputAt l k r 0) with r;change (l^Z.of_nat 0) with 1;ring|].
 change (inputAt l k r (S u)) with (scG l k (inputAt l k r u)).
 rewrite vL_step,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma vL_inj l k a b : 2<=l -> vL l k a=vL l k b -> a=b.
Proof. unfold vL. intros L E. nia. Qed.
End lin3h50_bridge.

Module lin3x17_hit.
Import Znumtheory Zpow_facts lin3e35_kap lin3e27_geo lin3e508_dist lin3e510_size lin3e511_scale lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width
 lin3e522_width lin3e516_credit lin3e92_crossz lin3e83_law lin3e534_size lin3e531_cert lin3e229_hit lin3e482_checkwin lin3e531_accept lin3e28_cert
 lin3e596_width lin3e39_inst lin3e514_deficit lin3e93_sweep lin3e596_child lin3x17_mark.
Local Open Scope Z_scope.
Local Opaque hitY.
Definition crossO d j := strO d j+4*strO (d+2) j.
Lemma cross_scale d j : crossAge d j=16336*crossO d j.
Proof. unfold crossAge,crossO. rewrite !str_scale. ring. Qed.
Lemma crossO_shape d j : (15|crossO d j) /\ (p4 (18+8*d)|crossO d j) /\ 0<=crossO d j.
Proof.
 destruct (strO_shape d j) as [[a A] [b B]]. destruct (strO_shape (d+2) j) as [[c C] [f F]].
 pose proof (strO_bound d j). pose proof (strO_bound (d+2) j).
 unfold crossO. split;[|split;[|lia]].
 - exists (a+4*c). rewrite A,C. ring.
 - exists (b+4*f*p4 16). rewrite B,F. replace (18+8*(d+2))%nat with (18+8*d+16)%nat by lia. rewrite (quad_plus (18+8*d) 16). ring.
Qed.
Lemma widthsO ka d j :
 (4<=ka)%nat -> (2<=d /\ j<=d)%nat ->
 exists t r w, fitsCharge ka t r w /\ exists z,crossO d j=w+z*mZ (ka+r-1).
Proof.
 intros K J. destruct (crossO_shape d j) as (U & [v V] & P0).
 destruct (le_dec (ka+12) (18+8*d)) as [B|B].
 - exists 12%nat,12%nat,0. split;[right;repeat split|].
   replace (18+8*d)%nat with ((ka+12)+(18+8*d-(ka+12)))%nat in V by lia.
   rewrite quad_plus in V. exists (v*p4 (18+8*d-(ka+12))).
   unfold mZ. replace (S (ka+12-1)) with (ka+12)%nat by lia.
   rewrite <-p4_eq,V. ring.
 - exists (6+8*d)%nat,(arc d j),(crossO d j). split;[left|exists 0;ring].
   split;[unfold arc,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia|].
   split.
   { pose proof (room_t (6+8*d-2) ltac:(lia)) as R.
     replace (6+8*d)%nat with (S (S (6+8*d-2))) by lia. rewrite !quad_step.
     unfold arc,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *. lia. }
   split;[exact U|]. split.
   { exists (v*p4 12). rewrite V. replace (18+8*d)%nat with ((6+8*d)+12)%nat by lia. rewrite (quad_plus (6+8*d) 12). ring. }
   destruct (parts d j) as (Q1 & Q2 & Q3 & Q4). unfold baseLo,baseHi in *. rewrite cross_scale in Q2,Q4. lia.
Qed.
Local Notation W2 := lin3h32_rows.W2.
Local Notation cfL := lin3h32_line.cfL.
Theorem residue_hit ka a j b c x h w y :
 (4<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL lam3 (kap3K ka) b=cfL lam3 (a+j) j*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S a+j) j*W2 ka ->
 (exists z, crossO (2+2*a) j=w+z*mZ h) ->
 15*y=(32285+87*w)+p4 ka*(160000+30*w) ->
 hitY (upstairs ka) b c x mod mZ h=y mod mZ h.
Proof.
 intros K W Mb Mc [z B] Y. destruct (pairO ka a j h b K W Mb) as [u E]. destruct (pairO ka (S a) j h c K W Mc) as [v F].
 apply (hit_of (upstairs ka) h b c x y _ _ u v (-z*(87+30*p4 ka)) ltac:(unfold upstairs,upperP,Pnx,PK;lia) E F).
 rewrite Y. replace w with (crossO (2+2*a) j-z*mZ h) by lia. replace (2+2*S a)%nat with (2+2*a+2)%nat by lia. unfold crossO,smallO,highO. ring.
Qed.
Definition hitCert (ka u k h:nat) : Prop := forall b c x,
 vL lam3 (kap3K ka) b=cfL lam3 u k*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S u) k*W2 ka ->
 0<=hitY (upstairs ka) b c x -> winC (extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c x) mod 4^N.of_nat (S h))=true.
Theorem hit_cert ka u k : (5<=ka)%nat -> (3*k<=2*u+2)%nat -> exists h, hitCert ka u k h.
Proof.
 intros K Age. set (a:=(u-k)%nat).
 destruct (widthsO ka (2+2*a) k ltac:(lia) ltac:(unfold a;lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h. intros b c x Mb Mc X.
 replace u with (a+k)%nat in Mb by (unfold a;lia). replace (S u) with (S a+k)%nat in Mc by (unfold a;lia).
 destruct (charge_space ka t r w ltac:(lia) B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (charge_amount ka t r w ltac:(lia) B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 assert (J2:(2*S (h+2)<=P0K ka)%nat).
 { assert (R:(12<=r<=36*ka)%nat) by (destruct B as [((J0 & U0 & R) & _)|(_ & -> & _)];lia).
   pose proof (pK_big ka ltac:(lia)). unfold h,pK in *. lia. }
 pose proof (mod_price _ _ _ X (residue_hit ka a k b c x h w _ ltac:(lia) J2 Mb Mc Z0 E) ltac:(lia)) as R.
 destruct (charge_words ka t r w y ltac:(lia) B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3x17_hit.

Module lin3x17_row.
Import Znumtheory Zpow_facts lin3e28_cert lin3e38_k2 lin3h15_base lin3e41_tow lin3h30_ladder lin3e238_range lin3e40_l3 lin3e504_age lin3e514_deficit
 lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e41_fin lin3e302_pure lin3e42_fast lin3h32_line lin3e229_hit lin3e534_size
 lin3e580_sound lin3e581_paid lin3h32_rows lin3e39_inst lin3e503_direct lin3e516_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque kap2K lam3 kap3K.
Definition rowRect (e:ldat) (W:Z) (x:nat -> Z) (U K:nat) : Prop :=
 LvD e /\ RegA (dP e) /\ (4<=dP e)%nat /\ 4<=dlam e /\ 0<=W /\
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) /\
 (forall u k v, (3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) /\
 (forall u k b c d, (3*k<=2*u+2)%nat -> massG e W (cfL (dlam e) u k) b -> massG e W (cfL (dlam e) (S u) k) c ->
   0<=hitY (dP e) b c d -> lin3e581_paid.accepts (dP e) (hitY (dP e) b c d)).
Lemma ladder_okR e W U K (Htest:forall u k v, (3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v)
 u rs : forall k, ladderG e W u k rs -> (3*(k+length rs)<=2*u+5)%nat -> (u<=U)%nat -> (k+length rs<=S K)%nat -> Forall (okG e) rs.
Proof.
 induction rs as [|a rs IH];intros k L H1 H2 H3;[constructor|].
 cbn [length] in *. destruct L as [A L]. constructor;[|exact (IH _ L ltac:(lia) H2 ltac:(lia))].
 exact (Htest u k a ltac:(lia) H2 ltac:(lia) A).
Qed.
Definition occurs (c:Z) : Prop := exists u k, (3*k<=2*u+2)%nat /\ c=lin3h30_ladder.coefAt u k.
Lemma occurs_wt u : occurs (lin3h22_values.wt u).
Proof.
 exists u,0%nat. split;[lia|]. unfold lin3h30_ladder.coefAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring.
Qed.
Lemma occurs_coef u k : (3*k<=2*u+2)%nat -> occurs (lin3h30_ladder.coefAt u k).
Proof. intro H. exists u,k. exact (conj H eq_refl). Qed.
Lemma mixed_coef u : 4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u=lin3h30_ladder.coefAt (S u) 1.
Proof.
 unfold lin3h30_ladder.coefAt. replace (S u-1)%nat with u by lia.
 pose proof (lin3h30_ladder.wt_add u 1) as A. replace (u+1)%nat with (S u) in A by lia. rewrite A.
 change (Z.of_nat 1) with 1. rewrite !Z.pow_1_r. generalize (lin3h22_values.wt u). generalize lam3. clear. intros l w. unfold muL. ring.
Qed.
Lemma occurs_mixed u : occurs (4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u).
Proof. exists (S u),1%nat. split;[lia|exact (mixed_coef u)]. Qed.
Lemma coef_cf u k : (k<=u)%nat -> lin3h30_ladder.coefAt u k=cfL lam3 u k*lin3h22_values.wt 0.
Proof. exact (lin3h32_rows.cf_coef u k). Qed.
Lemma mass_two ka u k v : (k<=u)%nat ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(lin3h30_ladder.coefAt u k*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)) ->
 vL lam3 (kap3K ka) v=cfL lam3 u k*lin3h32_rows.W2 ka.
Proof.
 intros H M. rewrite M,(coef_cf u k H). unfold lin3h32_rows.W2.
 generalize (factor (upperP ka) lam2),(cfL lam3 u k),(lin3h22_values.wt 0),(vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
 clear. intros. ring.
Qed.
Theorem value_any {LINE_:Line} ka v c : (4<=ka)%nat ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (lin3h15_e504_hist.due ka 0)) ->
 occurs c -> lo3K ka<=v<=M3K ka ->
 lin3e15_ucls.LandG (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (Z.to_N v) /\ merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K M (u & k & H & ->) B. destruct LINE_ as [|].
 - exact (lin3x17_mark.markerO ka u k v K H (mass_two ka u k v ltac:(lia) M) B).
 - assert (E:v=lin3e555_age.ageValue ka (u-k) k).
   { apply (lin3h50_bridge.vL_inj lam3 (kap3K ka)); [pose proof lam3_ge;lia|]. rewrite M,lin3e555_age.age_mass.
     rewrite (lin3e596_base.exact_initial ka K). rewrite triple_factor by lia. rewrite <-factor3. unfold lin3e516_origin.anchor. rewrite lin3e504_age.aged_mass.
     pose proof (lin3e504_hist.due_mass ka 2 0 K) as D. rewrite Nat.add_0_r in D. rewrite D.
     rewrite coef_cf by lia. unfold cfL,lin3h22_values.wt.
     change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. change (Z.of_nat (2*0+1)) with 1. change (Z.of_nat (2*0+2)) with 2. rewrite !Z.pow_1_r.
     generalize (factor (upperP ka) lam2),(muL lam3^Z.of_nat k),(lam3^Z.of_nat (u-k)),(muL lam2),(lam2^2),(vL lam2 (kap2K ka) (lin3e504_hist.due ka 0)).
     clear. intros. ring. }
   rewrite E in *. exact (lin3e596_marker.marker_at_age ka (u-k) k K ltac:(lia) B).
Qed.
Theorem hit_two ka kc jc kk u k b c d : (5<=ka)%nat -> (3*k<=2*u+2)%nat ->
 massG (d3K ka kc jc kk) (lin3h32_rows.W2 ka) (cfL lam3 u k) b -> massG (d3K ka kc jc kk) (lin3h32_rows.W2 ka) (cfL lam3 (S u) k) c ->
 0<=hitY (upstairs ka) b c d -> lin3e581_paid.accepts (upstairs ka) (hitY (upstairs ka) b c d).
Proof.
 intros K H Mb Mc Y0.
 destruct (lin3x17_hit.hit_cert ka u k K H) as [h W]. specialize (W b c d Mb Mc Y0).
 exists h,h,0%nat. unfold lin3e580_sound.allGate,lin3e273_merge.gate.
 change (2*S (upstairs ka)+2)%nat with (lin3e534_size.extent ka). rewrite W. reflexivity.
Qed.
Local Notation seedM ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Theorem hit_coef ka u k h b c d : lin3x17_hit.hitCert ka u k h -> (k<=u)%nat ->
 vL lam3 (kap3K ka) b=factor (upperP ka) lam2*(lin3h30_ladder.coefAt u k*seedM ka) ->
 vL lam3 (kap3K ka) c=factor (upperP ka) lam2*(lin3h30_ladder.coefAt (S u) k*seedM ka) ->
 0<=hitY (upstairs ka) b c d ->
 winC (lin3e534_size.extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c d) mod 4^N.of_nat (S h))=true.
Proof.
 intros H L Mb Mc Y. exact (H b c d (mass_two ka u k b L Mb) (mass_two ka (S u) k c ltac:(lia) Mc) Y).
Qed.
Theorem hit_mixed ka u h b c d : lin3x17_hit.hitCert ka (S u) 1 h ->
 vL lam3 (kap3K ka) b=factor (upperP ka) lam2*((4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u)*seedM ka) ->
 vL lam3 (kap3K ka) c=factor (upperP ka) lam2*((4*lin3h22_values.wt (S (S u))-3*lin3h22_values.wt (S u))*seedM ka) ->
 0<=hitY (upstairs ka) b c d ->
 winC (lin3e534_size.extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c d) mod 4^N.of_nat (S h))=true.
Proof.
 intros H Mb Mc Y. rewrite mixed_coef in Mb,Mc. exact (hit_coef ka (S u) 1 h b c d H ltac:(lia) Mb Mc Y).
Qed.
End lin3x17_row.

Module lin3h18_call.
Import Znumtheory Zpow_facts lin3e223_place lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h16_e512_turn lin3e41_tow lin3e20_zone lin3e288_reserve
 lin3e558_action lin3h15_e505_pay lin3h16_e507_seq lin3h16_e513_gap lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3e255_tick lin3e503_direct
 lin3e525_tick lin3e257_gate lin3h15_e504_class lin3e259_index lin3e38_fin.
Local Open Scope nat_scope.
Local Opaque exitPay due.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Lemma call_row ka d G :
 5<=ka -> rootLimit ka (2*d+3) -> rich (upperP ka) G ->
 ordinary (2*d+3) (lastRow ka d G) ->
 exists h, fullRow (root ka h h 3) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d))) (fee ka d) (far ka d G).
Proof.
 intros K H F O. assert (K6:4<=ka) by lia.
 rewrite last_shape in O.
 pose proof (old_enough _ _ O) as M. change (S (S d)<=2*d+3) in M.
 pose proof (proj1 (limit_iff _ _ K6) H) as H'.
 pose proof (proj2 O) as X. change (S (S d)=markerAt 2 (2*d+3)) in X. rewrite <-X in H'.
 destruct (all_dates _ _ _ _ _ _ K6 H' O) as [L Fm].
 destruct (regular_gate ka d G ltac:(lia) (at_four ka d K6 H) F) as (Fee & h & Pay).
 exists h.
 assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (Y:lastPaid (upperP ka) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d)))=exitPay ka (2*d+3) (S (S d)))
   by exact (last_out _ _ _ K6 M).
 split;[|split;[exact Fee|]].
 - split;[|split].
   + exact (conj (root_ok ka h h 3 ltac:(lia)) (conj U L)).
   + change (merge_test (upperP ka) (D02K ka) (lastPaid (upperP ka) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d))))).
     rewrite Y. exact Fm.
   + change (dP (root ka h h 3)) with (upperP ka). rewrite Y. unfold writes. rewrite map_length,seq_length.
Local Transparent exitPay.
unfold exitPay,outR. reflexivity.
Local Opaque exitPay.
- change (dP (root ka h h 3)) with (upperP ka). rewrite Y,far_save. exact Pay.
Qed.
End Line.
Import lin3e560_gap lin3h17_e512_turn lin3e536_flow lin3e521_scale lin3h16_e512_range lin3h17_e513_gap lin3e42_fast lin3e288_class.
Local Opaque lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Notation lock_value := (@lin3h16_e513_gap.lock_value LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation actual_range := (@lin3h17_e557_band.actual_range LINE_).
Local Notation regular_lands := (@lin3h17_e595_range.regular_lands LINE_).
Lemma refund_rich4 ka d :
 4<=ka -> rootLimit ka (2*d+3) -> rich (upperP ka) (refund ka d).
Proof.
 intros K H. pose proof (at_four ka d ltac:(lia) H) as R.
 destruct (proj1 (regular_lands ka d ltac:(lia) R)) as [Y [W _]].
 destruct R as (_ & _ & _ & _ & [X _]).
 exact (rich_return (upperP ka) (payout ka d) (fee ka d) (regA_PL ka 1 ltac:(lia)) X W).
Qed.
Lemma refund_rich ka d :
 5<=ka -> rootLimit ka (2*d+3) -> rich (upperP ka) (refund ka d).
Proof. intro K. exact (refund_rich4 ka d ltac:(lia)). Qed.
Lemma short_rest ka d z v :
 5<=ka -> rootLimit ka (2*d+3) ->
 spacing (Pnx (upperP ka)) z -> S (Pnx (upperP ka))+2<=z -> strongPrice z v ->
 narrowSeed (Pnx (upperP ka)) (rest ka d v).
Proof.
 intros K H Sp Lz P. assert (K6:4<=ka) by lia.
 pose proof (at_four ka d K6 H) as R.
 destruct (proj1 (regular_lands ka d ltac:(lia) R)) as [Y [W _]].
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z in M.
 pose proof (actual_range ka (2*d) d (2*d+3) K6 ltac:(lia) H
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A B].
 pose proof (actual_range ka (2*d+1) (S d) (2*d+3) K6 ltac:(lia) H
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as [A' B'].
 unfold rest,saved. rewrite lock_value.
 exact (proj2 (narrow_return (upperP ka) z v _ _ _ _
    (regA_PL ka 1 ltac:(lia)) Sp Lz P A ltac:(lia) A' ltac:(lia) Y W)).
Qed.
End Line.
End lin3h18_call.

Module lin3h18_twelve.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e223_place lin3e230_fire lin3e512_turn lin3h15_e505_step lin3h17_e512_turn lin3e20_zone
 lin3e537_cross lin3e520_gaps lin3e41_fin lin3e224_cross lin3e225_path lin3e226_space lin3e226_train lin3e219_path lin3e201_apply lin3h18_touch.
Local Open Scope nat_scope.
Lemma sizes_gap n : exitSize n+4<=third (level n).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
Definition topAdmit ka := loneAdmission (d3K ka 0 0 0) (callAmount ka 4 (@refund true ka 2)).
Definition twelveZone ka (v:nat) : list lev :=
 @lin3h15_e505_step.line true ka 12 (startRow 6 (@refund true ka 4)) (fresh v).
End lin3h18_twelve.

Module lin3h20_adm.
Import Znumtheory Zpow_facts lin3e38_k2 lin3k_phi lin3e93_sweep lin3h15_base lin3e288_reserve lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field
 lin3e238_range lin3e40_l3 lin3e41_fin lin3e39_inst lin3e537_cross lin3e257_measured lin3e20_zone lin3e237_amount lin3e514_deficit lin3e223_place
 lin3e525_pass lin3e34_tr lin3e302_pure lin3e27_geo lin3e15_inst lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Open Scope Z_scope.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Opaque lam3 kap3K budget3.
Lemma call_mass ka u : (4<=ka)%nat -> rootLimit ka (4*S (S u)+2) ->
 vL lam3 (kap3K ka) (@lin3h22_values.amountAt LINE_ ka u)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (lin3h20_admt.core0 ka u).
Proof.
 intros K L.
 assert (E:@lin3h22_values.amountAt LINE_ ka u =toRow (lowD ka 3) (nextCore (lowD ka 3) (lin3h20_admt.core0 ka u)) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(lin3h20_admt.core0_next ka u),<-(lin3h20_admt.refund_core ka u K). exact (lin3h20_admt.amount_row ka (S u) (refund ka (2*u+2)) K). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(lin3h20_admt.refund_core ka u K). apply (@lin3h18_call.refund_rich4 LINE_ ka (2*u+2) K).
   exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+2) K ltac:(lia) L). }
 pose proof (lin3h20_admt.root_ready_cycle ka u _ K L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e549_field.restored_token _ _ R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Lemma amount_mass ka : (5<=ka)%nat -> rootLimit ka 11 ->
 vL lam3 (kap3K ka) (lin3h20_admt.firstAmount ka)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (lin3h20_admt.core0 ka 0).
Proof.
 intros K L. exact (call_mass ka 0 ltac:(lia) (prior_limit ka 10 11 ltac:(lia) ltac:(lia) L)).
Qed.
Lemma amount_exact ka : (5<=ka)%nat -> rootLimit ka 11 ->
 lin3h20_admt.firstAmount ka=budget3 ka (lin3h20_admt.core0 ka 0).
Proof.
 intros K L. pose proof (amount_mass ka K L) as M.
 pose proof (triple_factor ka (lin3h20_admt.core0 ka 0) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,<-M in T. pose proof lam3_ge as G. unfold vL in T.
 apply (Z.mul_reg_l _ _ (lam3-1));lia.
Qed.
Lemma amount_band ka : (5<=ka)%nat -> rootLimit ka 24 ->
 lo3K ka<=lin3h20_admt.firstAmount ka<=M3K ka.
Proof.
 intros K H. assert (K6:(4<=ka)%nat) by lia.
 rewrite (amount_exact ka K (prior_limit ka 11 24 K6 ltac:(lia) H)).
 exact (proj1 (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka ltac:(lia) H))).
Qed.
Theorem amount_adm ka : (5<=ka)%nat -> rootLimit ka 24 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 loneAdmission (d3K ka 0 0 0) (lin3h20_admt.firstAmount ka).
Proof.
 intros K H Hd. assert (K6:(4<=ka)%nat) by lia.
 pose proof (amount_band ka ltac:(lia) H) as Band.
 pose proof (amount_mass ka ltac:(lia) (prior_limit ka 11 24 K6 ltac:(lia) H)) as Mv. rewrite (lin3h22_values.core_mass ka 0 K6) in Mv.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (lin3x17_row.value_any ka (lin3h20_admt.firstAmount ka) _ K6 Mv (lin3x17_row.occurs_wt 0) Band) as [Land Merge].
 split;[|exact Merge].
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 change (tested (ucz3 lin3k_phi.pA) (upstairs ka) (lo3K ka) (M3K ka) (lin3h20_admt.firstAmount ka) []).
 split;[constructor|].
 change (newL (upstairs ka) (lin3h20_admt.firstAmount ka) []) with [lin3h20_admt.firstAmount ka].
 constructor;[exact (conj Band Land)|constructor].
Qed.
End Line.
Import Znumtheory Zpow_facts lin3h17_limit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due.
Theorem top_amount ka : (5<=ka)%nat -> loneAdmission (d3K ka 0 0 0) (@lin3h20_admt.firstAmount true ka).
Proof.
 intro K.
 pose proof (lin3h17_limit.origin_five ka 24 ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as D.
 exact (@lin3h20_adm.amount_adm true ka ltac:(lia) H D).
Qed.
Theorem top_adm ka : (5<=ka)%nat -> lin3h18_twelve.topAdmit ka.
Proof.
 intro K. unfold lin3h18_twelve.topAdmit. rewrite lin3h20_admt.amount_call. exact (top_amount ka K).
Qed.
End lin3h20_adm.

Module lin3e595_mass.
(* The ordinary line has the same call amount with the full starting mass. *)
Import lin3e530_ledger lin3e27_geo lin3e39_inst lin3e546_gate lin3e549_bounds lin3e549_second lin3e549_normal lin3e549_six lin3e550_scale lin3e551_call
 lin3e553_scan lin3e554_source lin3e523_paid lin3e555_age lin3e556_head lin3e557_band lin3e557_fields lin3e578_head lin3e595_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation callAmount := (@lin3h22_values.amountAt false).
Local Opaque lam3 kap3K.
Lemma regular_paid k u : (4<=k)%nat -> rootLimit k (4*S (S u)+2) ->
 vL lam3 (kap3K k) (callAmount k u)=regularPrice k u.
Proof.
 intros K L. rewrite (@lin3h20_adm.call_mass false k u K L),(@lin3h22_values.core_mass false k u K).
 unfold lin3h22_values.wt,regularPrice,basePrice,lin3e547_product.startMass.
 pose proof (mass_powers lam2 u) as H. replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat in H by lia.
 change (lamNext lam2) with lam3 in H. rewrite H. ring.
Qed.
Theorem initial_mass k :
 (4<=k)%nat -> vL lam3 (kap3K k) (initialUpper k)=regularPrice k 0.
Proof.
 intro K. pose proof (regular_paid k 0 K (safe_early k 10 K ltac:(lia))) as A.
 unfold initialUpper. rewrite (recover_price k 0 _ A). exact A.
Qed.
Theorem regular_mass k u :
 (4<=k)%nat -> vL lam3 (kap3K k) (ageBase k u)=regularPrice k u.
Proof.
 intro K. unfold ageBase,inputAt. rewrite scaled_mass,initial_mass by exact K.
 exact (eq_sym (price_shift k 0 u)).
Qed.
Local Open Scope nat_scope.
Lemma normal_refund k u : 4<=k -> Z.to_N (normalGap k u)=@lin3h17_e512_turn.refund false k (2*u+2).
Proof.
 intro K. rewrite (@lin3h20_admt.refund_core false k u K).
 unfold normalGap,lin3e549_field.paidGap. rewrite Z2N.inj_sub by lia. reflexivity.
Qed.
Lemma regular_age k u : 4<=k -> rootLimit k (4*S (S u)+2) -> callAmount k u=ageBase k u.
Proof.
 intros K L. rewrite <-(recover_price _ _ _ (regular_mass k u K)). symmetry. exact (recover_price _ _ _ (regular_paid k u K L)).
Qed.
Lemma regular_amount k u z :
 4<=k -> rootCall k u z -> rootLimit k (callDate u) -> onCall k u z=ageBase k u.
Proof.
 intros K T R.
 rewrite <- (regular_age k u K (@lin3h17_e546_cut.prior_limit false k (4*S (S u)+2) (callDate u) K ltac:(unfold callDate;lia) R)).
 unfold onCall,lin3e551_path.sight. rewrite (proj1 (call_fields _ _ _ T)),request_fields by exact K.
 cbv zeta. rewrite (normal_refund k u K). unfold lin3h22_values.amountAt. rewrite (@lin3h17_e515_fund.far_save false).
 replace (callDate u) with (2*(2*S u+2)+3) by (unfold callDate;lia).
 replace (rootAge u) with (2*S u+2) by (unfold rootAge;lia). reflexivity.
Qed.
Lemma regular_call_gate ka u z :
 (4<=ka)%nat -> rootCall ka u z -> rootLimit ka (callDate u) ->
 rootGate ka u.
Proof.
 intros K T L. pose proof (proj2 (call_fields _ _ _ T)) as Y.
 assert (D:callDate u=(2*rootAge u+3)%nat) by (unfold callDate,rootAge;lia).
 rewrite D in L. destruct (regular_gate _ _ _ K (at_four _ _ K L) Y) as (B & h & F).
 unfold rootGate. rewrite request_fields by exact K. rewrite D.
 split;[reflexivity|]. split;[exact B|]. exists h,h,3%nat. exact F.
Qed.
End lin3e595_mass.
