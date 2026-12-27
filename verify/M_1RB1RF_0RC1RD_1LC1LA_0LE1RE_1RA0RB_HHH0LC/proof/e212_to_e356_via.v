(* 30 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d0_to_e12_ret d40_to_r20_jumpc e106_to_e194_cut e115_to_e362_gate e126_to_e402_gate
 e12_to_e17_bval e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e202_to_e357_gate e208_to_e371_end e210_to_e221_start
 e213_to_e220_choice e213_to_e221_partial e221_to_e613_wide e222_to_e364_carry e224_to_e483_uniform e225_return_to_start e225_to_e353_cells
 e226_to_e354_exit e227_to_e235_five e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e22_to_e55_even e231_to_x06_open
 e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_bound_to_bound e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e250_to_e406_cover
 e250_to_xs8_lpass e261_to_e355_merge e26_to_e485_digits e27_to_xv8_fall e30_to_e40_chk e36_to_e78_old e39_to_e365_tight e51_to_e111_item
 e52_to_e53_q3 e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_arr_to_arr e89_to_e701_range e93_to_e612_life m1_to_m2_reent.
From L3 Require lin3e226_path.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e212_five.
Import lin3e36_res lin3e36_resK lin3e35_kap String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K.
Lemma fit8 : fitsK 5 5.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
End lin3e212_five.

Module lin3e218_five.
Import lin3e35_kap lin3e209_supply lin3e203_ret lin3e211_gate lin3e212_five lin3e203_parent lin3e201_apply lin3e201_law lin3e202_five lin3e216_five
 lin3e218_space lin3e218_return lin3e218_pair lin3e93_sweep String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K lin3e213_pair.sizeM tsize PK lin3e213_pair.firstT.
Lemma ready_five v g h :
 (p4 (S (tsize (P0K 5)))<=Z.of_nat v<=3*p4 (S (tsize (P0K 5))))%Z ->
 (p4 (tsize (P0K 5))<=Z.of_nat g<=p4 (height 5))%Z ->
 slack (depth 1) h -> ready_pair 1 5 1 v g h.
Proof.
 intros B G A.
 exact (conj fit8 (conj (le_n 5) (conj gate5 (conj B (conj G A))))).
Qed.
Lemma ample_five rear V : lin3zq_rear.rear_ok rear -> (V<=p4 (S (sizeV (t0 1))))%Z ->
 slack (depth 1) (remains (sizeV (t0 1)) V (N.to_nat rear-needed (t0 1))).
Proof.
 intros R H.
 exact (slack_bound (t0 1) _ _ _ (proj1 (sizes 1)) (Nat.le_add_r _ _) (level_room rear R) H).
Qed.
End lin3e218_five.

Module lin3e236_five.
Import lin3e35_kap lin3e210_six lin3e83_law lin3e137_cnt lin3e221_start lin3e221_next lin3e224_class lin3e224_margin lin3e228_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma room96 : 96<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window64 : window 5 49 10 5.
Proof.
 split;[unfold largeExp;lia|]. split;[lia|].
 unfold lin3e224_margin.margin,smallIndex,pK.
 rewrite P0K_5. apply Z.leb_le. vm_compute. reflexivity.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K lin3e213_pair.sizeM PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA lin3e78_old.chk
 lin3e227_upper.UpInv lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv lin3e228_free.advance lin3e228_free.Aligned
 lin3e224_guard.upperOK balanced lin3e92_inv.remT.
End lin3e236_five.

Module lin3e237_five.
Import lin3e35_kap lin3e228_loop lin3e221_start lin3e221_next lin3e83_law lin3e137_cnt lin3e210_six lin3e224_class lin3e224_margin.
Local Open Scope nat_scope.
Lemma room120 : 120<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window96 : window 5 81 18 5.
Proof.
 split;[unfold largeExp;lia|]. split;[lia|].
 unfold margin,smallIndex,pK. rewrite P0K_5. apply Z.leb_le. vm_compute. reflexivity.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K PK count5 Loop lin3e228_free.Aligned lin3e227_relay.balanceAt.
End lin3e237_five.

Module lin3e238_blank.
Import lin3e20_zone lin3e35_kap lin3e228_loop lin3e236_turns lin3e236_deposit lin3e237_amount lin3e221_next lin3e83_law lin3e224_class lin3e224_margin
 lin3e238_guard lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Lemma window64_far : window 5 49 10 16.
Proof.
 split;[unfold largeExp;lia|]. split;[lia|].
 unfold margin,smallIndex,pK. rewrite P0K_5. apply Z.leb_le. vm_compute. reflexivity.
Qed.
Lemma enough3 n h : (p4 (depositSize n)<=3*Z.of_nat h)%Z -> 4100<=h.
Proof.
 intro H. pose proof (proj1 (deposit_scale n)) as D.
 pose proof (compare_p4 7 (depositSize n) ltac:(unfold front3,Pnx in D;lia)) as R.
 change (16384<=p4 (depositSize n))%Z in R. lia.
Qed.
Lemma guard64 rs y : length rs=2 -> ready4 5 49 10 rs y ->
 allows3 5 (budget3 5 (last rs 0%Z)).
Proof.
 intros Len H.
 exact (guard3 5 49 10 rs y 16 ltac:(clear;lia)
   ltac:(intro Q;rewrite Q in Len;discriminate) (proj1 (proj1 H)) window64_far
   ltac:(rewrite Len;clear;lia) ltac:(rewrite Len;clear;lia)).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third lin3e234_scale.even3 depositSize
 lin3e236_back.issued triple lin3e236_back.stored3 lin3e236_push.after3 lin3e236_fresh.freshL ready4 lin3e237_affine.synced balance3 budget3
 lin3e237_affine.next3 allows3.
End lin3e238_blank.

Module lin3e239_amount.
Import lin3t_round lin3b1_jump lin3e230_fire lin3e213_train lin3e216_room lin3e239_cells lin3e107_cfold lin3e190_merge lin3e233_word lin3e233_middle
 lin3e233_pass lin3e233_train lin3e234_scale lin3e234_paid lin3e234_down lin3e221_loop lin3e93_sweep.
Local Open Scope Z_scope.
Theorem returned_upper n I b B X t j amount a :
 let p:=span3 n in let q:=third (level n) in let f:=even3 n in
 middle q I -> Z.of_nat B<=8192*p4 q -> (t<=3)%nat ->
 Rep (firstOdd q I) X (N.of_nat t) ->
 amount=((B-(j+t))+clS (firstOdd q I) X+t+olen1 (lastObj p (paid3 n))+(b-paid3 n))%nat ->
 Z.of_N a=5+Z.of_nat amount+evenValue n I b+lin3e190_merge.bias [] f tE ->
 Z.of_N a<=4*p4 f.
Proof.
 intros p q f M U Z0 R E Y.
 pose proof (proj2 (train_scale n)) as H. fold p q in H.
 pose proof (object_bound q p I X t (paid3 n) H R) as O.
 rewrite paid3_eq in O. fold p in O.
 pose proof (proj1 (proj2 (train3_range _ _ _ H M))) as T.
 assert (G:lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8).
 { unfold lin3e190_merge.bias,normal. cbn [lin3r20_round.baseF tlen tc length]. lia. }
 rewrite G in Y. unfold evenValue in Y. fold p q in Y.
 assert (F:p4 f=64*p4 (z3 q p)).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p)). rewrite !fourS. lia. }
 destruct H as (A & D).
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 (S (S (S (S q)))) (z3 q p) ltac:(unfold z3;lia)) as C.
 rewrite !fourS in C. pose proof (four_pos q). lia.
Qed.
End lin3e239_amount.

Module lin3e239_price.
Import lin3e223_place lin3e230_fire lin3e38_sz lin3e39_sz lin3e229_hit lin3e239_charge lin3e214_end lin3e93_sweep.
Local Open Scope Z_scope.
Lemma high_price ka x g rho m s inc :
 (3<=ka)%nat -> 4*x<=4^Z.of_nat (upperP ka) ->
 0<=hitValue (upperP ka) x (Z.of_N g) -> fired ka x g rho m s inc ->
 Z.of_N g+Z.of_N m<=4096*p4 (upperP ka+upperP ka).
Proof.
 intros K U H (_ & O & _). unfold hitValue in H.
 pose proof (regP2 _ K) as R. fold (upperP ka) in R.
 set (P:=upperP ka) in *. pose proof (proj2 (charge_limits _ R)) as A.
 pose proof (A_big _ R) as B. pose proof (L_A _ R) as L.
 pose proof (n_A _ R) as D. pose proof (OGPE_R _ R) as E.
 rewrite p4plus,p4_eq. set (a:=4^Z.of_nat P) in *.
 assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:128*a*x<=32*(a*a)).
 { replace (128*a*x) with (32*a*(4*x)) by ring.
   rewrite (Z.mul_assoc 32 a a). apply Z.mul_le_mono_nonneg_l;lia. }
 replace ((128*a+1)*x) with (128*a*x+x) in O by ring. lia.
Qed.
End lin3e239_price.

Module lin3e239_mass.
Import lin3t_round lin3b1_jump lin3e16_child lin3e20_zone lin3e38_lvk lin3e223_place lin3e230_fire lin3e216_room lin3e229_hit lin3e239_price
 lin3e239_cells lin3e190_merge lin3e93_sweep.
Local Open Scope Z_scope.
Lemma fired_mass ka x g rho m s inc G :
 let q:=third ka in
 (3<=ka)%nat -> 4*x<=4^Z.of_nat (upperP ka) ->
 0<=hitValue (upperP ka) x (Z.of_N g) -> fired ka x g rho m s inc ->
 Z.of_N G<=p4 q ->
 Z.of_nat (mass (FO q t1) s (N.to_nat (inc+m)) (N.to_nat G))<=8192*p4 q.
Proof.
 intros q K X H F D.
 pose proof (high_price ka x g rho m s inc K X H F) as A.
 destruct F as (_ & _ & _ & B). fold q in B.
 set (P:=upperP ka) in *. set (c:=(2*P+3)%nat) in *.
 pose proof (even_cells (S c) rho) as L.
 assert (T:(P+P<=q /\ c+2<=q /\ 5<=q)%nat) by (unfold q,third,Pnx,c,P;lia).
 pose proof (compare_p4 (P+P) q ltac:(lia)).
 pose proof (compare_p4 (c+2) q ltac:(lia)) as U. rewrite p4_eq in U at 1. fold (FF c) in U.
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. lia.
Qed.
End lin3e239_mass.

Module lin3e241_entry.
Import lin3e203_ret lin3e203_parent lin3e201_apply lin3e201_law lin3e202_five lin3e218_space lin3e226_space lin3e234_scale lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma supply_slack rear z V : even3 1<=z -> ample z (N.to_nat rear) -> (V<=p4 (S (sizeV (t0 1))))%Z ->
 slack z (remains (sizeV (t0 1)) V (N.to_nat rear-needed (t0 1))).
Proof.
 intros L F B. eapply slack_bound;[exact (proj1 (sizes 1))| |exact F|exact B].
 eapply Nat.le_trans;[|exact L].
 eapply Nat.le_trans;[|exact (proj1 (later_scale 1))].
 exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (proj1 (proj2 (proj2 (exit_scale 1))))).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e209_supply.tsize lin3e35_kap.PK lin3e213_pair.firstT lin3e137_cnt.cntA lin3e78_old.chk.
End lin3e241_entry.

Module lin3e241_exit.
Import Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e17_any lin3e213_contact lin3e216_room lin3e221_loop lin3e224_cross lin3e225_path
 lin3e226_train lin3e226_descent lin3e226_space lin3e234_scale lin3e93_sweep ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM
 lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth
 lin3e137_cnt.cntA lin3e78_old.chk lin3e223_return.upperRemainder lin3e223_return.upperReturn lin3e223_eight.newGap lin3e223_lower.nextRear
 lin3e224_merge.highState lin3e92_inv.remT qHigh lin3e224_guard.upperOK highPaid lin3e225_contact.highLeft highReturn lin3e225_born.childAt
 lin3e225_short.upperDebt lin3e225_short.upperMass lin3e222_child.ascent pending lin3e221_blocks.blocks lin3e222_values.childNumbers
 lin3e219_path.suffix8 lin3e223_place.bigToken.
Lemma supply_exit z n D W gap b : even3 n<=z ->
 let q:=qHigh (level n) in let p:=childP n in let E:=trainResult q p (value q D) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 length W=S q -> (Ew W=4*value q D+4)%Z ->
 (32*p4 z<=Z.of_nat gap)%Z ->
 Z.of_nat b=(Z.of_nat gap-exitCost (exitSize n) E)%Z ->
 (32*p4 (exitSize n)<=Z.of_nat gap /\ 16*p4 z<=Z.of_nat b)%Z.
Proof.
 intros Zlo q p E R L V H B.
 pose proof (cheap_exit n D W R L V) as C.
 change (exitCost (exitSize n) E<=16*p4 (exitSize n))%Z in C.
 pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale n)) Zlo)). lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque exitSize trainResult.
End lin3e241_exit.

Module lin3e241_fund.
Import lin3e213_contact lin3e38_lvk lin3e213_train lin3e218_limit lin3e216_room lin3e218_pair lin3e218_zero lin3e218_return lin3m2_ahalf lin3e221_loop
 lin3e225_return lin3e224_cross lin3e79_room lin3e225_born lin3e225_resume lin3e225_path lin3e225_five lin3e218_space lin3e226_space lin3e234_scale
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma supply_funds z n nn a v g h D B A t c b :
 even3 n<=z -> ready_pair n nn a v g h -> slack z h ->
 collisionData (qHigh (level n)) D B (childP n) A t c ->
 Z.of_nat b=(Z.of_nat (backGap n a v g h)-chargeChild (childP n) c)%Z ->
 (32*p4 z<=Z.of_nat b)%Z.
Proof.
 intros Z0 R S0' (_ & _ & _ & _ & _ & _ & C & _) E.
 pose proof (output_pos _ _ _ _ _ _ R) as V.
 destruct (exit_scale n) as (P & _ & J).
 pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 J) (Nat.le_trans _ _ _ (proj1 (later_scale n)) Z0))) as F.
 pose proof (base_range (width0 (depth n))) as T.
 pose proof (proj1 (cOv_spec (width0 (depth n)))).
 pose proof (KdU_bnd (childP n) ltac:(lia)) as K.
 pose proof (lin3e17_law.LpN_Z (childP n)) as D0.
 unfold childP in D0. rewrite <-p4_eq,!fourS in D0.
 fold (childP n) in D0.
 pose proof (lin3e38_lvk.p4_lin (depth n) ltac:(unfold childP in P;lia)) as L.
 rewrite <-p4_eq in L.
 unfold slack in S0'. unfold backGap,residue0,free0,chargeChild,lin3e218_limit.credit in E.
 unfold width0 in *. lia.
Qed.
End lin3e241_fund.

Module lin3e241_price.
Import lin3e38_lvk lin3e230_fire lin3e213_train lin3e216_room lin3e221_loop lin3e233_pass lin3e233_train lin3e234_scale lin3e234_down lin3e233_middle
 lin3e213_contact lin3m2_ahalf lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma carry_reserve n z I b : (even3 n<=z)%nat ->
 middle (third (level n)) I -> 16*p4 z<=Z.of_nat b ->
 8*p4 z<=Z.of_nat (evenRemain n I b).
Proof.
 intros H M B.
 pose proof (proj2 (train_scale n)) as F.
 pose proof (proj1 (proj2 (train3_range _ _ _ F M))) as A.
 pose proof (compare_p4 _ _ H) as T.
 pose proof (base_range (even3 n)) as C.
 pose proof (proj1 (cOv_spec (even3 n))) as O.
 set (q:=z3 (third (level n)) (span3 n)) in *.
 assert (Y:p4 (even3 n)=64*p4 q).
 { change (p4 (S (S (S q)))=64*p4 q). rewrite !fourS. lia. }
 pose proof (p4_lin (even3 n) ltac:(unfold even3,z3;lia)) as J. rewrite <-p4_eq in J.
 unfold evenRemain,evenValue. fold q. lia.
Qed.
End lin3e241_price.

Module lin3e242_loop.
Import lin3e228_loop lin3e237_five lin3e221_start String lin3e228_two lin3e137_cnt lin3e210_six.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma room128 : 128<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window120 : window 5 105 24 2.
Proof.
 pose proof (window_next _ _ _ _ window96 ltac:(lia)) as A.
 pose proof (window_next _ _ _ _ A ltac:(lia)) as C.
 exact (window_next _ _ _ _ C ltac:(lia)).
Qed.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt count5.
End lin3e242_loop.

Module lin3e242_supply.
Import lin3e213_train lin3e241_size lin3e218_space lin3e202_five lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma deep_room rear : lin3zq_rear.rear_ok rear -> ample (S (odd4 1)) (N.to_nat rear).
Proof.
 intro R.
 eapply binary_room;[|exact (lin3zq_rear.at_least rear 2000000 R (N.le_refl _))].
 rewrite Nat2N.inj_succ,(proj2 (proj2 size961)). vm_compute. discriminate.
Qed.
Lemma enough4 n g :
 (8*p4 (S (odd4 n))<=Z.of_nat g)%Z -> (32*p4 (odd4 n)<=Z.of_nat g)%Z.
Proof. rewrite fourS. lia. Qed.
End lin3e242_supply.

Module lin3e243_five.
Import String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma six_nonempty (xs:list Z) : List.length xs=6 -> xs<>[].
Proof. intros H ->. discriminate. Qed.
End lin3e243_five.

Module lin3e248_rest.
Import lin3e236_deposit lin3e238_guard lin3e238_cross lin3e239_band lin3e240_guard lin3e240_size lin3e242_limit lin3e242_fall lin3e221_loop
 lin3e213_train lin3e213_contact lin3e136_gap lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma rest_spend n r h g g' :
 let ka:=level n in let q:=even4 ka in let p:=depositSize n in
 allows3 ka r -> 2*Z.of_nat h<=p4 q ->
 Z.of_nat g'=rest4 q p (debt4 ka r h) g -> (g'<=g)%nat.
Proof.
 intros ka q p F B E.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 pose proof (fourth_scale n) as S0a. fold ka q p in S0a.
 destruct (band4 _ _ _ K F B) as (T & U).
 assert (W:within4 q (value q (debt4 ka r h))) by
    (apply wake_band;[unfold scales4 in S0a;lia|exact T|exact U]).
 pose proof (proj1 (ending_bounds _ _ _ S0a W)).
 pose proof (four_pos (S (finalSize q p))). unfold rest4,gdead in E. lia.
Qed.
End lin3e248_rest.

Module lin3e352_via.
Import String lin3e202_five lin3e241_size lin3e242_down lin3e227_relay lin3e230_fire lin3e236_turns lin3e236_deposit lin3e236_push lin3e216_room
 lin3e229_test lin3e237_amount lin3e237_affine lin3e238_guard lin3e239_band lin3e238_cross lin3e221_start lin3e202_blank lin3e227_five lin3e248_rest
 lin3e240_size lin3e98_frz0 lin3e242_step lin3e242_loop lin3e243_rear lin3e243_range lin3e243_five lin3e246_credit lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e351_via lin3e352_sum.
Local Opaque lin3e234_scale.even3 lin3e235_resume.keep3 depositSize lin3e236_back.issued triple lin3e236_back.stored3 lin3e228_two.twoTurns
 lin3e229_facts.fits lin3e229_facts.highLast lin3e238_merge.at4 lin3e239_point.stopped4 fell4 lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop
 lin3e228_free.Aligned balanceAt passesU third lin3e236_push.after3 lin3e236_fresh.freshL ready4 allows3 budget3 synced balance3 even4 count5 odd4
 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones lin3e245_fire.fourthSize
 lin3e246_stop.FourthState lin3e246_phase.stoppedOdd.
Definition At120 L src rs a g b h dst :=
 let rs':=lin3e236_push.after3 5 49 10 rs (N.to_nat a) in let y:=N.to_nat b in
 let r:=budget3 5 (last rs 0%Z) in
 List.length rs=2 /\ List.length rs'=4 /\
 ((32*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat lin3zq_rear.cap5) /\
 (p4 (third 5)<=2*Z.of_N (b-2))%Z /\ (p4 (depositSize 1)<=3*Z.of_nat h)%Z /\
 (2*Z.of_nat h<=p4 (even4 5))%Z /\
 ready4 5 49 10 rs (N.to_nat a) /\
 synced 5 (last rs' 0%Z) (Z.of_nat (y-2)) /\ allows3 5 r /\
 ready4 5 81 18 rs' y /\
 passesU 5 3 (balanceAt 5 105 24) (triple 5 81 18 rs' y) /\
 fell4 1 count5 48 81 18 L rs' y h r g lin3e202_blank.beyond dst /\ src -[L3]->+ dst.
Local Transparent odd4.
Lemma paid_room n g : (32*p4 (odd4 n)<=Z.of_nat g)%Z -> Nfz (depositSize n)<=g.
Proof.
 intro H. pose proof (rear_cost _ (proj1 (fourth_scale n))).
 pose proof (compare_p4 (depositSize n) (odd4 n) ltac:(unfold odd4;lia)). lia.
Qed.
Local Opaque odd4.
Theorem via128 L src rs a g b h c :
 At120 L src rs a g b h c ->
 exists r y g' Rt dst, At128 L src r y g' Rt dst /\
 ((Z.of_nat y+Z.of_nat g') mod 4=(Z.of_nat h+Z.of_nat g-Z.of_nat (Nfz (depositSize 1))) mod 4)%Z.
Proof.
 intros (Len & X & (G & Cap) & B & V &
   U & H & Sync & F & Ready & Pass & M & P).
 set (r:=budget3 5 (last rs 0%Z)) in *.
 set (rs1:=lin3e236_push.after3 5 49 10 rs (N.to_nat a)) in *.
 pose proof (returned_upper 1 r h F U) as UB.
 destruct (resume4 1 count5 48 81 18 L rs1 (N.to_nat b) h r g lin3e202_blank.beyond c 2 3
   ltac:(clear;change (7<=120);lia) eq_refl room128 window120
   ltac:(clear - X;intro Q;rewrite Q in X;discriminate) Ready Pass finite_end Sync M)
   as (D & a' & y & g' & R & dst & A & (C & Y) & (Sm & G') & E & J & Z0 & Run & Loop0).
 set (rs0:=lin3e236_push.after3 5 81 18 rs1 (N.to_nat b)).
 assert (T:List.length rs0=6) by exact (eq_trans D (f_equal S (f_equal S X))).
 destruct (expose3 1 y g' lin3e202_blank.beyond finite_end) as (Rt & Rear & Q).
 exists r,y,g',Rt,dst. split.
 2:{ pose proof (sum_price 5 _ r h g (debt4 5 r h) ltac:(clear;lia) row_five F (paid_room 1 g G)) as S.
     rewrite C,Sm. exact S. }
 split;[exact (guards64 _ _ Len H)|].
 split;[split;[exact Y|rewrite C;exact UB]|].
 split;[exact (conj G' (Nat.le_trans _ _ _ (rest_spend 1 r h g g' F U Sm) Cap))|]. split;[exact Rear|]. split;[|exact (progress_trans _ _ _ _ P Run)].
 exists rs0,a'. split;[exact T|]. split;[exact (six_nonempty _ T)|].
 split;[exact A|]. split;[exact J|]. split;[exact Z0|].
 exact (fresh_suffix 1 count5 64 113 26 L rs0 (N.to_nat a') dst R _ (eq_trans (eq_sym E) Q) Loop0).
Qed.
End lin3e352_via.

Module lin3e352_early.
Import String lin3e202_five lin3e241_size lin3e242_down lin3e20_zone lin3e223_place lin3e228_loop lin3e236_fresh lin3e236_deposit lin3e236_push
 lin3e239_point lin3e239_bound lin3e237_five lin3e237_next lin3e238_merge lin3e238_blank lin3e221_start lin3e221_loop lin3e202_blank lin3e229_window
 lin3e234_scale lin3e235_resume lin3e236_five lin3b2_rle lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e352_issue lin3e352_via.
Local Opaque even3 keep3 depositSize lin3e236_back.issued lin3e236_turns.triple lin3e236_back.stored3 lin3e228_two.twoTurns lin3e229_facts.fits
 lin3e229_facts.highLast at4 stopped4 fell4 lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU
 lin3e230_fire.third lin3e236_push.after3 freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3 lin3e237_affine.synced
 lin3e237_amount.balance3 lin3e238_cross.even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3
 lin3e244_loop.twoZones lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e246_phase.stoppedOdd.
Definition At64 L src rs a g Rt dst := List.length rs=2 /\
 (Z.of_N a<=4*p4 (even3 1))%Z /\ (p4 (even3 1)<=4*Z.of_N (a-2))%Z /\
 ((32*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat lin3zq_rear.cap5) /\ keep3 1 g lin3e202_blank.beyond=den Rt 0inf /\
 Loop 1 count5 32 49 10 L Rt (freshL rs (N.to_nat a)) dst /\ src -[L3]->+ dst.
Lemma issue_room n :
 upperP (level n)+upperP (level n)+7<=depositSize n.
Proof.
 pose proof (proj1 (deposit_scale n)) as H. unfold front3,Pnx in H. lia.
Qed.
Theorem via120 L src rs a g Rt c :
 At64 L src rs a g Rt c ->
 exists b h dst, At120 L src rs a g b h dst /\
 (Z.of_nat h mod 4=(Z.of_N a-2) mod 4)%Z.
Proof.
 intros (Len & Top & B & G & E & H & P).
 destruct (deposit_scale 1) as (D & A & _).
 destruct (push_third 1 count5 32 49 10 L Rt rs (N.to_nat a) c 2 3 (depositSize 1)
   A D (deposit_price _ _ B) four_lifts room96 window64 (le_n _) ltac:(rewrite Len;clear;lia) H)
   as (X & b & h & d & U & V & R & O & Q & J).
 pose proof (upper_issue 5 49 10 rs _ b h _ ltac:(clear;lia) R
   (issue_room 1) (deposit_price _ _ B) O) as Mod.
 pose proof (space64 rs a b h Top R O) as Y.
 assert (Len2:List.length (lin3e236_push.after3 5 49 10 rs (N.to_nat a))=4)
   by exact (eq_trans X (f_equal S (f_equal S Len))).
 destruct (next_meet 1 count5 32 49 10 L Rt rs (N.to_nat a) b h d 2 3
   ltac:(clear - Len;intro W;rewrite W in Len;discriminate) R O U four_lifts room120 window96 (le_n _)
   X ltac:(change (S (S (List.length (lin3e236_push.after3 5 49 10 rs (N.to_nat a))))<=34);rewrite Len2;clear;lia) J)
   as (_ & Sync & Eq & _ & Ready & Pass & e & T & Linked).
 pose proof (guard64 rs _ Len R) as F.
 destruct (linked_merge 5 count5 48 81 18 L Rt _ _ h _ e ltac:(clear;lia)
   (enough3 _ _ V) F Eq Linked) as (dst & Z0 & C).
 pose proof (enough3 _ _ V) as Big.
 destruct (stop4 5 count5 48 81 18 L Rt _ _ h _ dst _ ltac:(clear;lia)
   F ltac:(clear - Big;lia) Y E C) as (mid & W & St).
 destruct (fall4 1 count5 48 81 18 L _ _ h _ g lin3e202_blank.beyond mid (proj1 G) St)
   as (out & Finish & End).
 exists b,h,out. split;[|clear - Mod;lia].
 split;[exact Len|]. split;[exact Len2|]. split;[exact G|].
 split;[exact U|]. split;[exact V|]. split;[exact Y|]. split;[exact R|]. split;[exact Sync|].
 split;[exact F|]. split;[exact Ready|]. split;[exact Pass|]. split;[exact End|].
 exact (progress_trans _ _ _ _
  (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ P
   (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ T Z0))) W) Finish).
Qed.
End lin3e352_early.

Module lin3e353_resume.
Import lin3e248_decrease lin3e227_relay lin3e228_free lin3e228_loop lin3e229_test lin3e239_mass lin3e230_cost lin3e232_short lin3e233_pass
 lin3e234_scale lin3e234_paid lin3e235_resume lin3e235_link lin3e235_price lin3e221_loop lin3e25_body lin3e234_fall lin3e239_amount lin3e36_res
 lin3e223_cycle lin3b2_rle lin3e241_price lin3e230_fire lin3e229_facts lin3e223_place lin3e236_deposit lin3e98_frz0 lin3e353_class lin3e353_over
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem classified_resume z n N k i t l st y b r c j w :
 let ka:=level n in let d:=balanceAt ka i t in
 even3 n<=z -> (16*p4 z<=Z.of_nat b)%Z ->
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 lin3e228_loop.window ka i t j -> Aligned ka i t st -> fits ka d st -> Fin r ->
 passesU ka w d st -> tooShort ka st ->
 Classified ka d st y ->
 preciseOver n N k i t l st y b r c ->
 exists a g Rt, (Z.of_N a<=4*p4 (even3 n))%Z /\
 (p4 (even3 n)<=4*Z.of_N (a-2))%Z /\ ((8*p4 z<=Z.of_nat g)%Z /\ g<=b) /\
 ((Z.of_N a+Z.of_nat g-Z.of_nat (Nfz (depositSize n))) mod 4=(Z.of_nat y+Z.of_nat b-1) mod 4)%Z /\
 keep3 n g r=den Rt 0inf /\ resumed n N k i t l Rt st a c.
Proof.
 intros ka d Zlo Zhi I E J W A F R Pass Short Class
   (rs & g & gf & u & x & Bs & rho & m & s & inc & Z0 & C & L & T & O & V & H & M &
    a & X & amount & RepX & D & Y & S0a & Price & Cong & ->).
 pose proof (Class rs g gf rho m s inc Z0 O V) as MC.
 assert (Q:(Z.of_nat b<=Z.of_nat amount+p4 (span3 n))%Z).
 { pose proof (paid3_eq n) as Amount. clear - D Amount. lia. }
 pose proof (returned_large _ _ _ _ _ _ (proj2 (train_scale n)) M Q Y) as B.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj2 (proj2 (proj1 (high_last ka d st K A F)))) as Cap.
 rewrite Z0 in Pass,Short. destruct Pass as (Pass & _).
 rewrite <- Z0 in Pass.
 change (2*thirdGap (upperP ka) gf<p4 (third ka))%Z in Short.
 assert (G:(Z.of_N (Z.to_N (thirdGap (upperP ka) gf))<=p4 (third ka))%Z)
   by (clear - V Short;fold ka in V;lia).
 pose proof (fired_mass ka _ _ _ _ _ _ _ K Cap Pass (proj1 O) G) as Mass.
 pose proof (returned_upper n _ b _ X _ _ amount a M Mass (proj1 (proj2 (proj2 H))) RepX D Y) as Upper.
 pose proof (carry_reserve n z _ b Zlo M Zhi) as High.
 match type of Price with context [Z.of_nat ?v0] => set (v:=v0) in * end.
 assert (Z1:Fin (keep3 n v r)).
 { unfold keep3. apply Fin_app. apply Fin_pow. exact R. }
 destruct Z1 as (Rt & U).
 exists a,v,Rt. split;[exact Upper|]. split;[exact B|]. split;[exact (conj High (third_spend n _ b M))|]. split.
 { clear - Cong MC. fold ka in Cong. lia. } split;[exact U|].
 unfold overflow3. unfold keep3 in U. rewrite U. subst st.
 exact (return_loop n N k i t l _ u x Bs a Rt j I E J W A F C L T S0a (enough_B0 n a B)).
Qed.
End lin3e353_resume.

Module lin3e353_via.
Import String lin3e202_five lin3e241_size lin3e242_supply lin3e228_loop lin3e228_two lin3e236_deposit lin3e236_back lin3e216_room lin3e239_restart
 lin3e221_start lin3e202_blank lin3e227_first lin3e227_five lin3e231_known lin3e234_scale lin3e235_five lin3e98_frz0 lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e353_resume lin3e352_early lin3e353_five.
Local Opaque even3 lin3e235_resume.keep3 depositSize issued lin3e236_turns.triple stored3 twoTurns lin3e229_facts.fits lin3e229_facts.highLast placedL
 lin3e238_merge.at4 lin3e239_point.stopped4 lin3e242_down.fell4 lin3e35_kap.P0K lin3e35_kap.PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt
 lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3
 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 odd4 lin3e243_place.pre3 lin3e243_place.post3
 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e246_phase.stoppedOdd
 lin3e353_over.preciseOver lin3e236_measure.MeasuredAt lin3e353_class.Classified Nfz.
Definition At40 L src y b Rt c :=
 reserve 1 y b Rt /\ ((16*p4 (S (odd4 1))<=Z.of_nat b)%Z /\ b<=N.to_nat lin3zq_rear.cap5) /\
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c /\
 src -[L3]->+ c.
Theorem via64 L src y b R c40 :
 At40 L src y b R c40 ->
 exists rs a g Rt dst, At64 L src rs a g Rt dst /\
 ((Z.of_N a+Z.of_nat g-Z.of_nat (Nfz (depositSize 1))) mod 4=
  (Z.of_nat y+Z.of_nat b-1) mod 4)%Z.
Proof.
 intros (Res & (Bound & Cap) & A & P).
 set (z:=S (odd4 1)) in *.
 pose proof (Nat.le_trans _ _ _ (odd_later 1) (Nat.le_succ_diag_r _)) as Zlo.
 destruct (guards56 _ _ _ _ _ Res A) as (Pass & Short).
 assert (Old:(16*p4 (even3 1)<=Z.of_nat b)%Z).
 { pose proof (compare_p4 _ _ Zlo). unfold z in Bound. clear - H Bound. lia. }
 destruct (track_five L y b R c40 Res A Old) as (v & U & F & Cl & O & Run).
 destruct (classified_resume z 1 count5 28 41 8 L _ y b lin3e202_blank.beyond v 2 3 Zlo Bound
   ltac:(clear;change (7<=56);lia) eq_refl room64 window56 U F finite_end Pass Short Cl O)
   as (a & g & Rt & Top & Ba & (G & Smaller) & Cong & E & Len & _ & mid & dst & w & Inv & X & T & Z0).
 destruct (after_two 5 25 4 (placedL 5 17 2 y) I) as (_ & _ & _ & H & _).
 rewrite as_fresh in Len,Z0.
 eexists. exists a,g,Rt,dst. split;[|exact Cong]. split;[exact (eq_trans Len H)|].
 split;[exact Top|]. split;[exact Ba|]. split;[exact (conj (enough4 1 g G) (Nat.le_trans _ _ _ Smaller Cap))|].
 split;[exact E|]. split;[exact Z0|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ X T))).
Qed.
End lin3e353_via.

Module lin3e354_opening.
Import String lin3e202_five lin3e202_blank lin3e221_blocks lin3e221_loop lin3e221_start lin3e226_space lin3e241_size lin3e222_five lin3e223_return
 lin3e225_contact lin3e224_rear lin3e226_exit lin3e223_place lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e209_supply.tsize lin3e213_pair.firstT lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap
 lin3e220_choice.signedM lin3e222_child.afterChild upperRemainder upperReturn lin3e223_eight.newGap lin3e223_lower.nextRear lin3e224_merge.highState
 lin3e92_inv.remT lin3e224_cross.qHigh lin3e224_guard.upperOK lin3e224_cross.highPaid lin3e225_path.highReturn lin3e225_born.childAt
 lin3e225_short.upperDebt lin3e225_short.upperMass lin3e222_child.ascent pending blocks lin3e222_values.childNumbers lin3e219_path.suffix8 bigToken
 lin3e226_train.trainResult lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above
 lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ
 lin3e227_relay.Relay PairInv highLeft stackExit exitSize lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned lin3e227_relay.balanceAt
 lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits lin3e230_tight.funded.
Definition first_sum v g h s :=
 ((Z.of_nat (upperRemainder 5 s (lin3e222_five.behind v g))+Z.of_nat h) mod 4)%Z.
Definition At24 L src u x y b :=
 let left:=highLeft (pending 5 count5 12 L) (blocks 5 23 4) (bigToken u x) in
 carryData 5 17 2 u x /\ (p4 (exitSize 1)<=Z.of_nat y<=16*p4 (exitSize 1))%Z /\
 ((16*p4 (S (odd4 1))<=Z.of_nat b)%Z /\ b<=N.to_nat lin3zq_rear.cap5) /\
 src -[L3]->+ stackExit 1 left y b lin3e202_blank.beyond.
End lin3e354_opening.

Module lin3e354_via.
Import String lin3e202_blank lin3e216_room lin3e221_start lin3e226_space lin3e234_scale lin3e223_five lin3e227_first lin3e227_five lin3e228_five
 lin3e231_rear lin3e353_via lin3e241_size lin3e354_opening lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e209_supply.tsize lin3e213_pair.firstT lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap
 lin3e220_choice.signedM lin3e222_child.afterChild lin3e223_return.upperRemainder lin3e223_return.upperReturn lin3e223_eight.newGap
 lin3e223_lower.nextRear lin3e224_merge.highState lin3e92_inv.remT lin3e224_cross.qHigh lin3e224_guard.upperOK lin3e224_cross.highPaid
 lin3e225_path.highReturn lin3e225_born.childAt lin3e225_short.upperDebt lin3e225_short.upperMass lin3e222_child.ascent lin3e221_loop.pending
 lin3e221_blocks.blocks lin3e222_values.childNumbers lin3e219_path.suffix8 lin3e223_place.bigToken lin3e225_five.backGap lin3e226_train.trainResult
 lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA
 lin3e78_old.chk lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv
 lin3e225_contact.highLeft lin3e226_exit.stackExit exitSize lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned lin3e227_relay.balanceAt
 lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits lin3e230_tight.funded.
Theorem via40 L src u x y b :
 At24 L src u x y b -> exists Rt dst, At40 L src y b Rt dst.
Proof.
 intros (C & (V & Lim) & Gap & P).
 pose proof (Nat.le_trans _ _ _ (odd_later 1) (Nat.le_succ_diag_r _)) as Zlo.
 set (z:=S (odd4 1)) in *.
 pose proof room48 as J.
 destruct (start_exact 1 count5 12 17 2 45 L b y lin3e202_blank.beyond u x
   ltac:(change (7<=24);lia) eq_refl
   ltac:(change (32<=count5);lia) fit48 ltac:(change (29<=45);lia)
   (gates_five 17 2 ltac:(lia) ltac:(lia) ltac:(lia))
   (gates_five 25 4 ltac:(lia) ltac:(lia) ltac:(lia)) C V finite_end)
   as (Rt & c26 & c32 & w26 & Eq & I & X & Y & H).
 destruct (first_relay 1 count5 16 17 2 45 L y Rt c32
   ltac:(change (40<=count5);lia) fit48 ltac:(change (37<=45);lia)
   (gates_five 33 6 ltac:(lia) ltac:(lia) ltac:(lia))
   (early_margin 17 2 ltac:(lia) ltac:(lia)) exp17 V H)
   as (B & c34 & c40 & w34 & D & A & T & R).
 pose proof (progress_trans _ _ _ _ P X) as M.
 exists Rt,c40. unfold At40.
 assert (Old:(16*p4 (exitSize 1)<=Z.of_nat b)%Z).
 { pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale 1)) Zlo)). lia. }
 split;[exact (conj (conj V Lim) (conj Old Eq))|]. split;[exact Gap|].
 split;[exact (conj (align40 y B) R)|].
 exact (progress_trans _ _ _ _ M (progress_trans _ _ _ _ Y (progress_trans _ _ _ _ A T))).
Qed.
End lin3e354_via.

Module lin3e354_high.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e17_any lin3e213_contact lin3e38_lvk lin3e20_zone lin3e203_parent lin3e218_return lin3e221_loop
 lin3e223_place lin3e224_guard lin3e224_cross lin3e224_merge lin3e225_short lin3e225_contact lin3e225_packet lin3e225_born lin3d0_closure
 lin3e225_resume lin3e225_path lin3e354_return lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem high_width n d y rho m l Xs X g r :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in let L:=highLeft l Xs X in
 upperOK ka d -> highPaid ka d rho m ->
 (p4 (depth n)<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 (depth n))%Z ->
 (196*p4 (depth n)<=Z.of_nat g)%Z ->
 ready q D B /\ (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 exists A t c W h,
 collisionData q D B p A t c /\ length W=S q /\
 (Ew W=4*value q D+4)%Z /\ Z.of_nat h=(Z.of_nat g-chargeChild p c)%Z /\
 3+t+rl (enc (2::dg W))=B+6 /\
 highState ka l Xs X y (obstruction p g r) rho m -[tm]->+ childAt p A t (g-c) L r /\
 childAt p A t (g-c) L r -[tm]->+ highReturn p L (3+t) W h r.
Proof.
 intros ka q p D B L U O (Y & T) G.
 pose proof (gap_for_stop n y Y) as A0. fold ka q in A0.
 destruct (high_contact n d y rho m l Xs X (obstruction p g r) U O ltac:(lia) T) as (R & E & _).
 split;[exact E|]. split;[exact R|]. fold ka q D in R.
 assert (Q:5<=q) by (unfold q,qHigh,upperP,Pnx;lia).
 assert (P:2<=p) by (unfold p,childP,depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin _ Q) as Z0. rewrite <-p4_eq in Z0.
 pose proof (base_range q) as Z1.
 assert (V:(12*Z.of_nat q<=value q D)%Z) by (unfold value;clear - R Z0 Z1;lia).
 destruct (high_values ka d y rho m O ltac:(lia)) as (J & K & M).
 destruct (birth_free q D B p rho (N.to_nat m) (y-4)
    ltac:(lia) ltac:(lia) ltac:(lia) V J K M) as (A & t & c & C & Path).
 destruct (funded n g G) as (G0 & F).
 destruct (returned_width q D B p A t c g P ltac:(lia) C F) as (W & h & W0 & W1 & W2 & Width & Ret).
 exists A,t,c,W,h.
 exact (conj C (conj W0 (conj W1 (conj W2 (conj Width (conj (Path L g r G0) (Ret L r))))))).
Qed.
End lin3e354_high.

Module lin3e355_mass.
Import lin3e35_kap lin3e38_l1c lin3e213_pair lin3e220_merge lin3e212_merge lin3e212_short lin3e212_place lin3e212_edge lin3e115_entry lin3e89_pop
 lin3e89_climb lin3e92_inv lin3e221_partial lin3e190_merge.
Local Open Scope Z_scope.
Definition correction ka a :=
 remT ka (i6K ka a) 2-roomK ka a-bA15 ka a/15.
Lemma start_total ka a v rho k : (3<=ka)%nat -> shortfall ka a v rho k ->
 Z.of_nat (massStart ka a v)=Z.of_nat v+correction ka a+
 14*Z.of_nat (PK ka)+37.
Proof.
 intros K S0.
 pose proof (proj1 (proj2 (proj2 (proj2 S0)))) as A.
 assert (V:Z.of_N (avail ka a v)=Z.of_nat v-6-roomK ka a-C0K ka a).
 { unfold avail,tailgap in *. clear - A. lia. }
 assert (P:(0<massStart ka a v)%nat).
 { rewrite <- (mass_exact _ _ _ _ _ S0). unfold total, mass. lia. }
 pose proof (OGPE_K ka K) as E.
 unfold correction,massStart,gainM,lin3e212_edge.margin,lin3e212_merge.debit,family in P |- *.
 rewrite Z2Nat.id by lia. unfold C0K in V. clear - E V. lia.
Qed.
End lin3e355_mass.

Module lin3e355_offset.
Import lin3e9_inv lin3e115_entry lin3e89_pop lin3e89_arr lin3e89_climb lin3e92_inv lin3e355_mass lin3e35_wok.
Local Open Scope Z_scope.
Lemma charge_div ka a : EntryOKb ka a=true -> bA15 ka a mod 15=0.
Proof.
 unfold EntryOKb. intro H. repeat rewrite andb_true_iff in H.
 apply Z.eqb_eq. tauto.
Qed.
Lemma offset_mod ka a : EntryOKb ka a=true ->
 remT ka (i6K ka a) 2 mod 4=1 -> gZ ka a mod 2=0 ->
 correction ka a mod 4=1.
Proof.
 intros H R G. pose proof (charge_div ka a H) as D. clear H.
 unfold correction,roomK,bA15,fZ in *. lia.
Qed.
Lemma rem_one ka i : (3<=ka)%nat -> valOKh ka i 2 -> remT ka i 2 mod 4=1.
Proof.
 intros K H. pose proof (remT_resH ka K _ _ (le_n 2) H) as R.
 assert (C:clK ka mod 4=1) by (apply clK_m4;auto).
 pose proof (Z.div_mod (remT ka i 2) (mZ (hK ka)) ltac:(pose proof (mZ_pos (hK ka));lia)) as D.
 rewrite R in D. unfold mZ in D. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in D by lia.
 clear - C D. lia.
Qed.
Lemma offset_five : EntryOKb 5 1=true -> correction 5 1 mod 4=1.
Proof.
 intro H. apply offset_mod;[exact H| |vm_compute;reflexivity].
 apply rem_one;[lia|]. unfold valOKh;vm_compute;congruence.
Qed.
End lin3e355_offset.

Module lin3e355_count.
Import lin3t_round lin3b1_jump lin3e35_kap lin3e218_pair lin3e221_partial lin3e190_merge lin3e213_train lin3e218_limit lin3e218_zero lin3e218_return
 lin3e215_cut lin3r20_round lin3e355_mass lin3e221_loop lin3e219_path.
Local Open Scope Z_scope.
Lemma two_trains p q z V B g :
 let m:=count0 z V (massO p B g+trainMass q) in (0<m)%nat ->
 Z.of_nat m mod 4=(Z.of_nat B+Z.of_nat g) mod 4.
Proof.
 intros m M. pose proof (mass_formula p). pose proof (mass_formula q).
 assert (A:lin3e190_merge.bias nil (width0 z) tE= -4*Z.of_nat (width0 z)-8).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold m,count0,massO,lin3e218_limit.credit in M |- *. lia.
Qed.
Lemma count_four n nn a v g h :
 ready_pair n nn a v g h ->
 Z.of_nat (returnCount n a v g) mod 4=
 (Z.of_nat v+Z.of_nat g+correction (level n) a+1) mod 4.
Proof.
 intro H.
 destruct (pair_return n nn a v 0inf g h 0inf H) as (rho & k & S0 & (_ & P) & _).
 unfold outputB in P. rewrite (mass_exact _ _ _ _ _ S0) in P.
 pose proof (start_total (S (S n)+2) a v rho k ltac:(unfold level;lia) S0) as B.
 unfold returnCount. cbv zeta.
 rewrite two_trains by (pose proof (depth_formula n);lia).
 unfold PK in B. unfold level. clear - B. lia.
Qed.
End lin3e355_count.

Module lin3e355_upper.
Import lin3e9_unit lin3e20_zone lin3e27_law lin3e35_kap lin3e223_cycle lin3e224_balance lin3e224_rear lin3e237_value lin3e238_poly lin3e38_l1c
 lin3e38_cyc lin3e223_place lin3e223_return lin3e222_child lin3e222_guard.
Local Open Scope Z_scope.
Lemma carry_four ka i t s m :
 (3<=ka)%nat -> gates ka i t -> carryData ka i t s m ->
 Z.of_N (bOf (above ka) s) mod 4=0.
Proof.
 intros K H A. destruct (carry_data _ _ _ _ _ K H A) as (_ & _ & T).
 unfold outputPsi in T. rewrite (psiO0_K ka K),(uEcQ_K ka K) in T.
 unfold CD in T. fold (pc3 (PK ka)) in T. rewrite !third_ff in T.
 rewrite Z.pow_2_r in T. clear - T. lia.
Qed.
Lemma upper_four ka s g :
 (3<=ka)%nat -> Z.of_N (bOf (above ka) s) mod 4=0 ->
 (0<upperRemainder ka s g)%nat -> ccUK ka<=Z.of_nat g ->
 Z.of_nat (upperRemainder ka s g) mod 4=Z.of_nat g mod 4.
Proof.
 intros K T P Q. unfold upperRemainder,gapUpper in P |- *.
 assert (U:0<=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s) by lia.
 rewrite Z2Nat.id by exact U. unfold afterChild. rewrite Z2Nat.id by lia.
 rewrite (ccU_K ka K). unfold upperCost.
 replace (S (upperP ka)) with (above ka) by (unfold upperP,Pnx,above,childWidth;lia).
 unfold upperP,Pnx,PK in *. clear - T. lia.
Qed.
End lin3e355_upper.

Module lin3e355_pair.
Import lin3e223_cycle lin3e224_rear lin3e218_pair lin3e221_moves lin3e222_five lin3e223_place lin3e223_return lin3e220_choice lin3e38_sz
 lin3e115_entry lin3e221_partial lin3e213_train lin3e218_return lin3e355_mass lin3e221_loop lin3e355_upper lin3e355_merge lin3e355_count.
Local Open Scope Z_scope.
Theorem first_four n nn a v g h i t s m :
 let ka:=level n in
 let r:=residueM ka (i10K ka a) 3 (realGap n a v g) in
 ready_pair n nn a v g h -> gates ka i t -> carryData ka i t s m ->
 Z.of_nat (upperRemainder ka s r) mod 4=
 (Z.of_nat v+Z.of_nat g+correction ka a) mod 4.
Proof.
 intros ka r H J C. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (actual_carry _ _ _ _ _ _ H) as (B & _ & _ & R). fold ka r in R.
 pose proof (four_pos (depth n)) as F.
 destruct (pay_bound ka (depth n) r K (deep_enough n) R) as (D & Q).
 pose proof (proj1 C) as S1. rewrite upperSize in S1.
 destruct (enough_upper _ _ _ _ (regP2 ka K) S1 (deep_upper n) Q) as (U & _).
 rewrite upper_four by (try exact K;try exact D;try exact (carry_four _ _ _ _ _ K J C);
   unfold upperRemainder,upperP;clear - U F;lia).
 assert (RP:(0<r)%nat) by (clear - R F;lia).
 unfold r. rewrite (merge_four ka (i10K ka a) 3 (realGap n a v g) K RP).
 assert (BP:(0<realGap n a v g)%nat) by (clear - B F;lia).
 unfold realGap. fold ka. rewrite (placed_four ka (i8K ka a) 0 (returnCount n a v g) K BP).
 pose proof (count_four n nn a v g h H) as T. fold ka in T. clear - T. lia.
Qed.
End lin3e355_pair.

Module lin3e355_join.
Import String lin3e354_opening lin3e218_pair lin3e224_rear lin3e355_pair lin3e355_offset lin3e223_five.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA lin3e96_ind.Lres lin3e96_ind.nnL lin3e94_trunc.TrS lin3e236_deposit.depositSize lin3e98_frz0.Nfz.
Lemma first_arith (x h v g c:Z) :
 (x mod 4=(v+g+c) mod 4 -> c mod 4=1 ->
  (x+h) mod 4=(v+g+h+1) mod 4)%Z.
Proof. intros. lia. Qed.
Theorem sum_six v g h s m :
 ready_pair 1 5 1 v g h -> carryData 5 9 0 s m ->
 first_sum v g h s=((Z.of_nat v+Z.of_nat g+Z.of_nat h+1) mod 4)%Z.
Proof.
 intros H C.
 exact (first_arith _ _ _ _ _ (first_four 1 5 1 v g h 9 0 s m H
   (gates_five 9 0 ltac:(lia) ltac:(lia) ltac:(lia)) C)
   (offset_five (proj1 (proj2 (proj2 H))))).
Qed.
End lin3e355_join.

Module lin3e356_via.
Import String lin3e248_decrease lin3e209_drop lin3e210_six lin3e203_ret lin3e210_pair lin3e212_place lin3e214_rear lin3e216_gap lin3e203_parent
 lin3e201_apply lin3e201_law lin3e202_five lin3e202_blank lin3e216_five lin3e216_room lin3e218_pair lin3e218_five lin3e221_blocks lin3e221_place
 lin3e221_partial lin3e221_loop lin3e221_start lin3e218_space lin3e226_space lin3e234_scale lin3e241_size lin3e241_entry lin3e222_five lin3e223_return
 lin3e225_gap lin3e225_contact lin3e224_five lin3e225_five lin3e226_path lin3e231_exit lin3e241_fund lin3e241_exit lin3e223_place lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e354_high lin3e354_exit lin3e354_sum lin3e353_five lin3e242_supply lin3e354_opening lin3e355_join lin3e356_opening.
Local Opaque lin3e209_supply.tsize lin3e213_pair.firstT gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap
 lin3e220_choice.signedM lin3e222_child.afterChild upperRemainder upperReturn lin3e223_eight.newGap lin3e223_lower.nextRear lin3e224_merge.highState
 lin3e92_inv.remT lin3e224_cross.qHigh lin3e224_guard.upperOK lin3e224_cross.highPaid lin3e225_path.highReturn lin3e225_born.childAt
 lin3e225_short.upperDebt lin3e225_short.upperMass lin3e222_child.ascent pending blocks lin3e222_values.childNumbers lin3e219_path.suffix8 bigToken
 backGap lin3e226_train.trainResult lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above
 lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ
 lin3e227_relay.Relay PairInv highLeft lin3e226_exit.stackExit exitSize lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned
 lin3e227_relay.balanceAt lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits lin3e230_tight.funded.
Lemma stitch (v g h:nat) (a b:Z) :
 ((a+Z.of_nat h) mod 4=b mod 4 -> (Z.of_nat v+Z.of_nat g) mod 4=a mod 4 ->
  (Z.of_nat v+Z.of_nat g+Z.of_nat h) mod 4=b mod 4)%Z.
Proof. intros. lia. Qed.
Theorem opening_residue rear L src D0 : lin3zq_rear.rear_ok rear ->
 open_sum 1 (N.to_nat rear) lin3e202_blank.beyond src L D0 ->
 exists u x y b,
 ((Z.of_nat y+Z.of_nat b) mod 4=(D0+1) mod 4)%Z /\ At24 L src u x y b.
Proof.
 intros R0 Inlet.
 pose proof (Nat.le_trans _ _ _ (odd_later 1) (Nat.le_succ_diag_r _)) as Zlo.
 pose proof (deep_room rear R0) as Zhi. set (z:=S (odd4 1)) in *.
 assert (Entry:exists v g h c,
   h<=N.to_nat lin3zq_rear.cap5 /\ slack z h /\ ready_pair 1 5 1 v g h /\
   ((Z.of_nat v+Z.of_nat g+Z.of_nat h) mod 4=D0 mod 4)%Z /\ src -[L3]->+ c /\
   PairInv 1 count5 3 0 (Placed (tailgap 5 1 v)) L (rearTrains 1 g h lin3e202_blank.beyond) c).
 {
 destruct Inlet as (x & y & V & (Y & Y1) & X & (VN & WV) & beta & R1 & u & c & v & U & _ & C & B & R2 & R).
 pose proof (rear_bound 5 1 x y u c ltac:(clear;lia) ltac:(exact (le_n 4)) Y U) as Z.
 pose proof (gap_ceiling 5 1 x y u c ltac:(clear;lia) ltac:(exact (le_n 4)) C X U) as Y2.
 pose proof (proj2 (proj2 (scale_room 1))) as D2.
 change (3*p4 (S (sizeV (t0 1)))<=p4 (height 5))%Z in D2.
 assert (G:(Z.of_nat (afterV 5 1 x y u c)<=p4 (height 5))%Z) by (clear - Y1 Y2 D2;lia).
 pose proof (ready_five _ _ _ B (conj Z G) (ample_five rear V R0 WV)) as F.
 destruct (next_pair 5 3 1 v ltac:(clear;lia) enough5 ltac:(clear;lia) (proj1 B)) as [_ A].
 set (h:=remains (sizeV (t0 1)) V (N.to_nat rear-needed (t0 1))) in *.
 set (g:=afterV 5 1 x y u c) in *.
 destruct (normalize_six 1 5 1 v g h lin3e202_blank.beyond (left6 L) F) as (dst & P & S1).
   exists v,g,h,dst. split;[unfold h;eapply Nat.le_trans;[apply first_spend;exact VN|eapply Nat.le_trans;[apply Nat.le_sub_l|exact (lin3zq_rear.fits_cap rear R0)]]|].
   split;[exact (supply_slack rear z V Zlo Zhi WV)|]. split;[exact F|].
   split;[exact (stitch v g h beta D0 R1 R2)|]. split.
   - eapply progress_trans;[|exact P]. eapply progress_trans;[exact R|].
     rewrite six_input. exact (A (left6 L) _).
   - split;[exact (Nat.le_succ_diag_r 5)|].
     split;[exact (Nat.le_trans 6 16 _ ltac:(clear;lia) enough_pairs)|]. exact S1. }
 destruct Entry as (v & g & h & c & Cap & F & H & Res & P & I).
 destruct (reach_merge L v g h lin3e202_blank.beyond c H I)
   as (s & m & u & x & rho & a & C & T & Y & U & O & Path).
 pose proof (far_limit 1 5 1 v g h s H (proj1 C)) as M.
 pose proof (far_funds 1 5 1 v g h H) as Z0.
 destruct (high_width 1 d24 (upperRemainder 5 s (behind v g)) rho a (pending 5 count5 12 L)
   (blocks 5 23 4) (bigToken u x) (backGap 1 1 v g h) lin3e202_blank.beyond U O (conj Y M) Z0)
   as (R & D & A & t & cost & W & gap & J & Len & V & G & Width & Run & Ret).
 pose proof (supply_funds z _ _ _ _ _ _ _ _ _ _ _ _ Zlo H F J G) as High.
 assert (Funds:(32*p4 (exitSize 1)<=Z.of_nat gap)%Z).
 { pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale 1)) Zlo)) as Scale. clear - Scale High;lia. }
 pose proof (stop_limit 1 d24 _ _ _ _ U M J) as Z1.
 destruct (exit_width 1 _ W gap D Len V Funds
    (highLeft (pending 5 count5 12 L) (blocks 5 23 4) (bigToken u x)) (3+t) lin3e202_blank.beyond Z1)
   as (y & b & End & Token & Price & _ & Sum).
 pose proof (proj2 (supply_exit z 1 _ W gap b Zlo D Len V High Price)) as Bound.
 exists u,x,y,b. split.
 { transitivity (first_sum v g h s).
   2: { rewrite (sum_six _ _ _ _ _ H C). clear - Res. lia. }
   exact (opening_sum 1 1 d24 (upperRemainder 5 s (lin3e222_five.behind v g)) v g h _ A t cost W gap y b low_five U Z0 J G Width Sum). }
 unfold At24. cbv zeta.
 exact (conj T (conj Token (conj (conj Bound (spent _ _ _ _ _ _ _ Cap (second_spend _ _ _ _ _ _ H) (child_spend _ _) (exit_spend 1 _ D) G Price))
   (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Path
     (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Ret End))))))).
Qed.
End lin3e356_via.
