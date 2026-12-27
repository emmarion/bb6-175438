(* 41 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e106_to_e194_cut e115_to_e362_gate e126_to_e402_gate e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e210_to_e221_start e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry
 e224_to_e483_uniform e227_to_e235_five e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e261_to_e355_merge e264_to_e297_weight
 e26_to_e485_digits e272_to_e501_sheet e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e292_account_to_send e30_to_e40_chk e313_to_e593_input
 e36_to_e78_old e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e522_to_e566_weight
 e52_to_e53_q3 e541_to_e542_height e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range m1_to_m2_reent.
From L3 Require lin3e540_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e221_five.
Import lin3r_rules lin3e36_resK lin3e115_entry lin3e212_place lin3e218_pair lin3e219_path lin3e220_choice lin3e221_place lin3e221_full
 lin3e221_partial lin3e221_loop lin3e221_moves.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem three_pairs n N k nn nn' a v g h l r c :
 let ka:=level n in let i:=i10K ka a in let w:=realGap n a v g in
 basePair ka k=a -> 2*S (S (S k))<=N ->
 ready_pair n nn a v g h -> fitsK ka nn' -> a+8<=nn' ->
 PairInv n N k 0 (Placed (tailgap ka a v)) l (rearTrains n g h r) c ->
 exists c', c -[tm]->+ c' /\ PairInv n N (S (S (S k))) 1
   (Returned (countM ka i 3)) l (frozenM ka i 1 w (suffix8 n a v g h r)) c'.
Proof.
 intros ka i w A J H F Y P.
 destruct (first_moves n k nn nn' a v g h (proj1 P) A H F Y) as (U & V & W).
 pose proof (OneMove _ _ _ _ _ _ _ _ r U) as X.
 pose proof (ThenMove _ _ _ _ _ _ _ _ _ _ _ _ (suffix8 n a v g h r) X V) as Z0.
 pose proof (ThenMove _ _ _ _ _ _ _ _ _ _ _ _ (suffix8 n a v g h r) Z0 W) as Z1.
 exact (iterate_pairs _ _ _ _ _ _ _ _ _ _ _ _ Z1 J P).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e213_pair.sizeM lin3e218_return.depth lin3e137_cnt.cntA lin3e78_old.chk.
End lin3e221_five.

Module lin3e223_five.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e210_six lin3e83_law lin3e92_inv lin3e35_wok lin3e137_cnt lin3e221_blocks lin3e221_full lin3e221_start
 lin3e221_next lin3e222_five lin3e223_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fit24 : fitsK 5 21.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma room24 : 24<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma gates_five i t : i<=80 -> t<=20 -> 8*t+26<=4*i -> gates 5 i t.
Proof.
 intros I T D.
 assert (M:forall a b, a<=86 -> b<=22 -> 8*b+26<=4*a -> mergeOK 5 a b).
 { intros a b E L H. apply regular_index;[lia| |].
   - unfold valOKh. change (2*Z.of_nat (hK 5)+2)%Z with 20%Z. lia.
   - unfold smallIndex,pK. pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia. }
 split;[apply M;lia|]. split;[apply M;lia|].
 split;[exact (proj1 (M (i+4) (S t) ltac:(lia) ltac:(lia) ltac:(lia)))|apply M;lia].
Qed.
Lemma tokens16 : token_floor 5 15 2.
Proof.
 exact (less_floor 5 15 2 (floor_out 5 13 9 2 ltac:(lia) fit16 (le_n 13) (proj1 merge15))).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM
 lin3e222_child.afterChild P0K lin3e213_pair.sizeM PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA lin3e78_old.chk
 lin3e222_pair.produced w14 behind.
End lin3e223_five.

Module lin3e224_five.
Import lin3e36_res lin3e203_parent lin3e216_room lin3e218_return lin3e83_law lin3e92_inv lin3e221_next Znumtheory Zpow_facts lin3e224_class
 lin3e224_margin lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma high_room n y : (p4 (depth n)<=3*Z.of_nat y)%Z -> 4100<=y.
Proof.
 intro Y. pose proof (compare_p4 7 (depth n) ltac:(unfold depth,sizeV;lia)) as H.
 change (16384<=p4 (depth n))%Z in H. lia.
Qed.
Lemma margin9 : margin 5 9 0.
Proof.
 unfold margin,smallIndex,pK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma exp9 : largeExp 5 9 0.
Proof. unfold largeExp. lia. Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM
 lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA
 lin3e78_old.chk lin3e222_five.behind lin3e224_balance.upperBalance remT.
Definition d24 := balanced 5 (remT 5 9 2).
End lin3e224_five.

Module lin3e227_first.
Import lin3r_rules lin3e20_zone lin3e36_resK lin3e221_place lin3e221_loop lin3e223_place lin3e223_cycle lin3e224_guard lin3e224_class lin3e226_space
 lin3e227_room lin3e227_relay lin3e227_upper lin3e227_start lin3e224_margin lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition placedL ka i t y := afterL ka (balanceAt ka i t) (N.of_nat (y-2)).
Theorem first_relay n N k i t nn l y Rt c :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in let st:=placedL ka i t y in
 2*fourMore k<=N -> fitsK ka nn -> basePair ka k+10<=nn ->
 gates ka h f -> margin ka i t -> largeExp ka i t ->
 (p4 (exitSize n)<=Z.of_nat y)%Z ->
 Relay n N k i t l (denZ (upperP ka) (zStart ka y) Rt) c ->
 UpInv ka st /\ exists mid dst w,
 PairInv n N (S k) (S f) (Placed w) l (denZ (upperP ka) (zone ka st) Rt) mid /\
 c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Relay n N (fourMore k) j d l (denZ (upperP ka) (zone ka st) Rt) dst.
Proof.
 intros ka j d h f st J F Y G M E V I.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj1 (proj2 (proj2 (proj2 I)))) as A.
 destruct (initial_upper ka _ _ K (upper_guard _ _ _ K A M E) (stack_room n y V)) as (U & Path).
 split;[exact U|].
 exact (relay_step n N k i t nn l (zStart ka y) (zone ka st) Rt c J F Y G
   (fun s m _=>Path (bigToken s m)) I).
Qed.
End lin3e227_first.

Module lin3e228_five.
Import lin3e210_six lin3e137_cnt lin3e221_start lin3e224_class lin3e227_upper lin3e227_first lin3e228_free lin3e228_loop lin3e227_five lin3e223_five.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma room56 : 56<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window40 : window 5 25 4 3.
Proof.
 split;[unfold largeExp;lia|]. split;[lia|apply early_margin;lia].
Qed.
Lemma align40 y : UpInv 5 (placedL 5 17 2 y) ->
 Aligned 5 25 4 (placedL 5 17 2 y).
Proof.
 intro H. exact (align_next 5 17 2 _ ltac:(lia)
   (gates_five 17 2 ltac:(lia) ltac:(lia) ltac:(lia))
   (window_checks 5 25 4 3 ltac:(lia) window40 0 ltac:(lia)) H eq_refl).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth cntA
 lin3e78_old.chk UpInv lin3e227_start.zStart zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv lin3e225_contact.highLeft
 lin3e226_space.exitSize advance Aligned lin3e227_relay.balanceAt.
End lin3e228_five.

Module lin3e229_five.
Import lin3e228_loop lin3e227_five lin3e228_five.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma window40_long : window 5 25 4 4.
Proof. split;[exact (proj1 window40)|]. split;[lia|apply early_margin;lia]. Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e221_start.count5 lin3e218_return.depth lin3e222_child.above
 lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ
 lin3e227_relay.Relay lin3e221_loop.PairInv lin3e225_contact.highLeft lin3e226_space.exitSize lin3e228_free.advance lin3e228_free.Aligned
 lin3e227_relay.balanceAt.
End lin3e229_five.

Module lin3e231_known.
Import lin3b2_rle lin3e202_blank lin3e226_space lin3e227_start lin3e93_sweep String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA
 lin3e78_old.chk lin3e227_upper.UpInv zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e221_loop.PairInv lin3e225_contact.highLeft exitSize.
Definition reserve n y b Rt :=
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z /\
 (16*p4 (exitSize n)<=Z.of_nat b)%Z /\
 tailAt n b beyond=den Rt 0inf.
End lin3e231_known.

Module lin3e232_contact.
Import lin3e224_guard lin3e227_relay lin3e227_five lin3e223_five String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e221_start.count5 lin3e218_return.depth lin3e222_child.above
 lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk lin3e20_zone.denZ Relay lin3e221_loop.PairInv upperOK lin3e224_class.balanced
 lin3e92_inv.remT.
Lemma ready17 : upperOK 5 (balanceAt 5 17 2).
Proof.
 exact (upper_guard 5 17 2 ltac:(lia)
   (gates_five 17 2 ltac:(lia) ltac:(lia) ltac:(lia))
   (early_margin 17 2 ltac:(lia) ltac:(lia)) exp17).
Qed.
Local Opaque balanceAt.
End lin3e232_contact.

Module lin3e232_short.
Import lin3e221_loop lin3e223_place lin3e224_guard lin3e38_fin lin3e226_space lin3e34_tr lin3e227_upper lin3e228_free lin3e229_facts lin3e230_cost
 lin3e230_tight lin3e230_fire lin3e232_upper lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition tooShort ka (st:lst) :=
 match st with (_,_,_,Some gf) => 2*thirdGap (upperP ka) gf<p4 (third ka)
 | _ => False end.
Local Opaque upperP lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi lin3e38_up.newLv lin3e224_cross.bigSix thirdGap.
Theorem two_short n y a r s :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 Z.of_nat y<=16*p4 (exitSize n) -> upperOK ka a -> UpPre ka r st -> fits ka r st ->
 tooShort ka (putL ka s (putL ka r st)).
Proof.
 intros ka st Y (_ & _ & (_ & X) & _) H F.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (proj1 (high_last ka r st K H F)) as (_ & V & _).
 pose proof (lvk2_K ka K) as A.
 destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 assert (B:4*a<=4^Z.of_nat (upperP ka)) by (clear - X D;lia).
 pose proof (frozen_upper _ y _ _ K B V) as M. cbv zeta in M.
 pose proof (separate n) as E. cbv zeta in E. fold ka in E.
 change (2*thirdGap (upperP ka) (frozen (upperP ka) y a (highLast ka r st))<p4 (third ka)).
 clear - M E Y. lia.
Qed.
End lin3e232_short.

Module lin3e232_guards.
Import lin3e221_loop lin3e224_guard lin3e38_fin lin3e226_space lin3e227_relay lin3e227_upper lin3e38_up lin3e228_free lin3e228_loop lin3e228_two
 lin3e229_facts lin3e229_trails lin3e230_tight lin3e232_short lin3e232_high lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem train_guards n y a i t j :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 let i1:=nextEight i in let t1:=twoExtra t in
 let i2:=nextEight i1 in let t2:=twoExtra t1 in
 let st1:=advance ka i t st in let st2:=twoTurns ka i t st in
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z ->
 upperOK ka a -> window ka i t (S (S j)) -> 2<=j ->
 Aligned ka i t st -> Aligned ka i1 t1 st1 -> Aligned ka i2 t2 st2 ->
 funded ka y st2 /\ tooShort ka st2 /\ smallWindow ka (balanceAt ka i2 t2) st2.
Proof.
 intros ka st i1 t1 i2 t2 st1 st2 (L & U) O A J P Q R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (after_two ka i t st I) as (_ & _ & X & Y & _).
 fold st1 in X. fold st2 in Y. change (length (rsOf st1)=1) in X.
 change (length (rsOf st2)=2) in Y.
 pose proof (window_next _ _ _ _ A ltac:(lia)) as B.
 pose proof (window_next _ _ _ _ B J) as C.
 destruct (window_info _ _ _ _ st K A ltac:(change (1<=17*S (S j));lia)) as (_ & F).
 destruct (window_info _ _ _ _ st1 K B ltac:(lia)) as (_ & F').
 destruct (window_info _ _ _ _ st2 K C ltac:(lia)) as (_ & F'').
 assert (Pos:(0<=a)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvk2_K ka K))))) (proj1 (proj2 O))).
 split;[exact (two_funded n y a _ (balanceAt ka i1 t1) L Pos P F)|].
 split;[exact (two_short n y a _ (balanceAt ka i1 t1) U O P F)|].
 exact (tight_price ka (balanceAt ka i t) (balanceAt ka i1 t1) (balanceAt ka i2 t2) st K I
    (proj1 (high_last _ _ _ K P F)) (proj1 (high_last _ _ _ K Q F')) (proj1 (high_last _ _ _ K R F''))).
Qed.
End lin3e232_guards.

Module lin3e233_five.
Import lin3e213_train lin3e216_room lin3e226_space lin3e231_known lin3e233_pass lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma reserve_tail n y b Rt :
 reserve n y b Rt -> (p4 (span3 n)<=Z.of_nat b)%Z.
Proof.
 intros (_ & H & _).
 pose proof (compare_p4 (span3 n) (exitSize n) ltac:(unfold span3;lia)).
 pose proof (four_pos (exitSize n)). lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA
 lin3e78_old.chk lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay lin3e221_loop.PairInv
 lin3e225_contact.highLeft exitSize lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned lin3e224_guard.upperOK lin3e224_class.balanced
 lin3e92_inv.remT lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits lin3e230_tight.funded lin3e232_high.smallWindow span3.
End lin3e233_five.

Module lin3e297_interval.
Import lin3e213_train lin3e214_end lin3e229_hit lin3e230_cost lin3e38_lvk lin3e39_sz lin3e42_fast lin3e41_tow lin3e20_zone lin3e237_value lin3e257_div
 lin3e274_fee lin3e274_return lin3e233_middle lin3e288_reserve lin3e273_local lin3e297_saved lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque price3.
Lemma bill_interval P x g :
 RegA P -> 0<=hitValue P x (Z.of_N g) ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 0<=bill P x g/15<=8*p4 (S (Pnx P)).
Proof.
 intros R L U.
 pose proof (bill_lower _ _ _ R U).
 pose proof (four_pos (Pnx P)). split;[lia|].
 destruct R as [C [_ D]].
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C D).
 assert (F:final3 P=4) by exact (uEcQ_R P C D).
 pose proof (proj2 (exact_fees P x g)) as B.
 unfold hitValue in L.
 assert (Hi:price3 P x g<=88*p4 (S (Pnx P))) by exact (high_ceiling _ _ L).
 pose proof (lin3e38_lvk.p4_lin (S (Pnx P)) ltac:(unfold Pnx;lia)) as X.
 rewrite <-p4_eq in X. unfold bill in B |- *. unfold Pnx in *. lia.
Qed.
Lemma issue_limits d G a b x g :
 let P:=dP d in let q:=S (Pnx P) in
 RegA P -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 lin3e273_local.landing d x g ->
 Z.of_N G-9*p4 q<=thirdGap P (save P G a b)-bill P x g/15<=Z.of_N G+4*a.
Proof.
 intros P q R A B U [H [L _]].
 pose proof (saved_bounds P G a b R A B U) as Sav.
 pose proof (bill_interval P x g R H L).
 pose proof (next_scale P). unfold q. rewrite p4plus in Sav. lia.
Qed.
End lin3e297_interval.

Module lin3e297_offer.
Import lin3e38_up lin3e230_cost lin3e42_fast lin3e41_tow lin3e20_zone lin3e257_div lin3e288_reserve lin3e257_budget lin3e257_forget lin3e257_peak
 lin3e257_jump lin3e257_counts lin3e288_class lin3e258_forecast lin3e273_local lin3e287_limit lin3e271_full lin3e297_interval lin3e93_sweep.
Local Open Scope Z_scope.
Definition new_offer d r v :=
 let t:=atR d 3 (r,v) in forecast d (fst t) (snd t).
Local Opaque lin3e257_gate.outR lin3e9_unit.KR thirdGap bill lin3e257_gate.scaleR.
Lemma offer_formula d r j G :
 let s:lin3e257_budget.fields:=(j,G,None,None) in
 let x:=fun i=>sizeTest d (atR d i (r,s)) in let P:=dP d in
 let g:=train_cost P (x 1%nat) (x 2%nat) in
 let gf:=save P G (x 0%nat) (x 1%nat) in
 collision d (atR d 3 (r,s)) ->
 lin3e273_local.landing d (x 3%nat) g /\
 new_offer d r s=thirdGap P gf-bill P (x 3%nat) g/15.
Proof.
 intros s x P g gf C.
 change (funds d (x 3%nat) g gf) in C.
 split;[exact (proj1 C)|reflexivity].
Qed.
Local Opaque sizeTest nonneg collision.
Theorem paid_offer d r row j G :
 let s:lin3e257_budget.fields:=(j,G,None,None) in
 let P:=dP d in let q:=S (Pnx P) in
 LvD d -> RegA P -> InvLd d row -> Firstd d r (rsOf row) -> brief row=s ->
 prices d 1 r s ->
 Z.of_N G-9*p4 q<=new_offer d r s<=Z.of_N G+p4 P.
Proof.
 intros s P q D R H F E [M C].
 specialize (C 0%nat (le_n _)).
 change (sizeTest d (jumpR d r s 3)<=dM d) in M.
 change (collision d (jumpR d r s 3)) in C.
 pose proof (proj1 (proj2 D)) as L. rewrite jump_exact in M,C by exact L.
 pose proof (input_nonneg _ _ _ D H F) as U. rewrite E in U.
 pose proof (peak d (r,s) 0 1 L U ltac:(lia)) as A.
 pose proof (peak d (r,s) 1 3 L U ltac:(lia)) as B.
 set (x:=fun i=>sizeTest d (atR d i (r,s))) in *.
 change (x 0%nat<=x 1%nat) in A. change (x 1%nat<=x 3%nat) in B.
 change (x 3%nat<=dM d) in M.
 assert (V:valid_exit d (x 0%nat)).
 { change (valid_exit d (sizeTest d (r,s))). rewrite <-E.
   apply (valid_size d row r D H F). rewrite E.
   change (x 0%nat<=dM d). lia. }
 pose proof (proj1 (proj2 V)) as Pos.
 pose proof (max_width d D) as Width. fold P in Width.
 destruct (offer_formula d r j G C) as [Land Eq].
 fold s P x in Land,Eq.
 assert (U1:4*x 1%nat<=4^Z.of_nat P) by lia.
 pose proof (issue_limits d G (x 0%nat) (x 1%nat) _ _ R Pos ltac:(lia) U1 Land) as T.
 fold P q in T. assert (T1:Z.of_N G-9*p4 q<=new_offer d r s<=Z.of_N G+4*x 0%nat).
 { rewrite Eq. exact T. }
 rewrite (p4_eq P). lia.
Qed.
End lin3e297_offer.

Module lin3e413_seed.
Import lin3e213_train lin3e214_end lin3e216_room lin3e230_cost lin3e42_fast lin3e41_tow lin3e20_zone lin3e257_div lin3e261_birth lin3e297_threshold
 lin3e257_gate lin3e257_forget lin3e288_class lin3e258_forecast lin3e273_local lin3e297_interval lin3e299_loose lin3e391_range lin3e93_sweep.
Local Open Scope Z_scope.
Lemma seed_upper e u :
 let P:=dP e in
 RegA P -> LvD e -> 2048*p4 (P+P)<=u -> seedRoom e u.
Proof.
 intros P R D U.
 pose proof (cost_merge P (dM e) R (max_width e D)) as A.
 pose proof (proj1 (costs_positive P (proj1 R))).
 rewrite <-p4plus in A.
 pose proof (toll_room P (proj1 R)) as T.
 pose proof (compare_p4 (S P) (P+P) ltac:(pose proof (proj1 (proj1 R));lia)).
 pose proof (four_pos (P+P)). unfold seedRoom. fold P. lia.
Qed.
End lin3e413_seed.

Module lin3h16_e513_seed.
Import lin3e223_place lin3h15_base lin3h16_e507_seq lin3h16_e512_turn lin3h16_e513_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill lin3e38_k2.kap2K lin3e38_k2.c2K lin3h15_e504_hist.due fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Definition firstRow ka j := lastRow ka 0 (N.of_nat (j-2)).
Lemma first_shape ka j :
 firstRow ka j=(2,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka 0),Some (lock ka 0 j)).
Proof. exact (last_shape ka 0 (N.of_nat (j-2))). Qed.
End Line.
End lin3h16_e513_seed.

Module lin3e513_tight.
Import lin3e229_hit lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Lemma tight_hit P b c x : RegSz P -> 0<=b -> 0<=c -> 4*x<=4^Z.of_nat P ->
 4*hitY P b c x<=p4 (2*S P+2).
Proof.
 intros R B C D. rewrite p4_eq. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R) as A.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) D). nia.
Qed.
End lin3e513_tight.

Module lin3h16_e513_tight.
Import lin3e223_place lin3e38_fin lin3e229_hit lin3e224_cross lin3e38_sz lin3e93_sweep lin3e513_tight lin3h15_base lin3h15_e504_band lin3h16_base
 lin3h16_e507_bill lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_range lin3h16_e513_gap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt
 lin3h15_e504_hist.due payout fee.
Section Line.
Context {LINE_ : Line}.
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation fee_hit := (@lin3h16_e507_seq.fee_hit LINE_).
Local Notation payout_range := (@lin3h16_e512_range.payout_range LINE_).
Local Notation draw_band := (@lin3h16_e513_gap.draw_band LINE_).
Lemma tight_payout ka d : spanW ka d ->
 let x:=payout ka d in let Y:=hitValue (upperP ka) x (Z.of_N (fee ka d)) in
 0<=Y /\ 4*Y<=p4 (qHigh ka).
Proof.
 intro K. pose proof (proj1 (payout_range ka d K)) as H. unfold spanW,spanT in K.
 cbv zeta. rewrite fee_hit by lia. split;[exact H|].
 unfold realHit,qHigh. apply tight_hit;[apply regP2;lia| | |].
 - pose proof (proj1 (aged_band ka d (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - exact (proj2 (draw_band ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.
End Line.
End lin3h16_e513_tight.

Module lin3h16_e526_test.
Import lin3e503_direct lin3e38_fin lin3e257_gate lin3e221_loop lin3e525_tick lin3e525_pass lin3e20_zone lin3e223_place lin3e230_fire lin3e526_stop
 lin3e255_tick lin3e273_merge lin3e93_sweep lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e505_pay lin3h15_e505_step lin3h16_base
 lin3h16_e512_guard lin3h16_e512_range lin3h16_e513_gap lin3h16_e513_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR
 lin3e229_hit.hitValue lin3e237_value.price3 lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e222_child.afterChild lin3e230_cost.thirdGap
 lin3e203_ret.power lin3e257_exit.exitR due lin3h16_e507_seq.fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation safe_row := (@lin3h15_e505_pay.safe_row LINE_).
Local Notation carry_lands := (@lin3h16_e512_guard.carry_lands LINE_).
Local Notation payout_range := (@lin3h16_e512_range.payout_range LINE_).
Local Notation first_shape := (@lin3h16_e513_seed.first_shape LINE_).
Local Notation tight_payout := (@lin3h16_e513_tight.tight_payout LINE_).
Definition descriptor ka := root ka (witness ka 0) (witness ka 0) 3.
Definition requestRow ka j := frame ka 3 (firstRow ka j).
Lemma request_stops n j :
 let ka:=level n in let row:=requestRow ka j in let d:=descriptor ka in
 spanW ka 0 -> (canLand ka 3 2 /\ merge_test (upperP ka) (D02K ka) (payout ka 0)) ->
 (Z.of_nat j<=2*saved ka 0 j /\ 2*saved ka 0 j<p4 (third ka))%Z -> fundsAt ka 3 (firstRow ka j) ->
 stops d [] row [] (due ka 3).
Proof.
 intros ka row d D [Land Merge] [A B] F. assert (K:9<=ka) by (unfold spanW in D;lia). unfold row,requestRow. rewrite first_shape in F |- *.
 set (rs:=writes ka 3 2) in *.
 assert (U:5<=upperP ka) by (unfold upperP,Pnx;lia).
 pose proof (safe_row ka 3 2 ltac:(lia) ltac:(lia) ltac:(lia) Land) as Law.
 pose proof (proj2 (carry_lands ka 0 _ D) (payout_range ka 0 D)) as (L & V & W).
 assert (E:lastPaid (upperP ka) (due ka 3) rs=payout ka 0) by
   exact (last_out ka 3 2 ltac:(lia) ltac:(lia)).
 assert (X:outR d (due ka 3) (length rs)=payout ka 0).
 { unfold rs,writes. rewrite map_length,seq_length. unfold payout,exitPay,outR. reflexivity. }
 cbn [stops frame]. fold rs.
 split.
 - split.
   + split.
     * exact (conj (root_ok ka (witness ka 0) (witness ka 0) 3 ltac:(lia))
         (conj (Nat.le_trans 4 5 _ ltac:(lia) U) (lower_tested (upperP ka) _ _ _ _ ltac:(lia) Law))).
     * change (merge_test (upperP ka) (D02K ka) (lastPaid (upperP ka) (due ka 3) rs) /\
          lastPaid (upperP ka) (due ka 3) rs=outR d (due ka 3) (length rs)).
       rewrite E,X. auto.
   + split;[exact F|]. rewrite X. split.
     * split;[exact L|]. split;[exact V|]. unfold lin3e273_merge.gate. apply Bool.orb_true_iff. left. exact W.
     * change (0<=saved ka 0 j)%Z. lia.
 - split;[exact U|]. exact (conj (proj2 (tight_payout ka 0 D)) B).
Qed.
End Line.
End lin3h16_e526_test.

Module lin3e526_test.
Local Open Scope nat_scope.
Notation descriptor := (@lin3h16_e526_test.descriptor false).
Notation requestRow := (@lin3h16_e526_test.requestRow false).
End lin3e526_test.

Module lin3e536_flow.
Import lin3e20_zone lin3e227_upper lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4 tollL.
Definition narrowSeed C r := 4100<=r-tollL C /\ 8*(r-tollL C)<p4 (PEof C).
End lin3e536_flow.

Module lin3e536_limit.
Import lin3e38_lvk lin3e213_train lin3e216_room lin3e233_mark lin3e233_train lin3e366_train lin3e366_drop lin3e203_ret lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4 valueD.
Theorem token_ceiling q p I B :
 let z:=sizeD q p in
 scales3 q p -> Z.of_nat B<=8*p4 q ->
 billD z (valueD p I)<=power z ->
 returnD q p I B<=80*p4 z.
Proof.
 intros z L H D.
 assert (A:(5<=S (S p) /\ S (S p)<=z /\ q<=z)%nat)
   by (unfold z,sizeD,z3;destruct L;lia).
 pose proof (mass_formula (S (S p))) as F.
 pose proof (p4_lin (S (S p)) ltac:(lia)) as M. rewrite <-p4_eq in M.
 pose proof (compare_p4 (S (S p)) z ltac:(lia)).
 pose proof (compare_p4 q z ltac:(lia)).
 pose proof (four_pos z).
 unfold returnD. fold z. unfold billD,power in D.
 rewrite <-p4_eq in D. replace (z+3)%nat with (S (S (S z))) in D by lia.
 rewrite (fourS (S (S z))),(fourS (S z)),fourS in D. rewrite fourS,!Nat2Z.inj_add. lia.
Qed.
End lin3e536_limit.

Module lin3e544_write.
Import lin3e34_tr lin3e223_place lin3e504_hist lin3e504_class lin3e504_update lin3e505_step lin3e505_clock lin3e525_plan lin3e259_index lin3e540_touch
 lin3e544_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR.
Lemma write_out ka Q G a b rs t :
 solid (upperP ka) rs ->
 rs=writes ka Q (length rs) ->
 ordinary Q (length rs,G,a,b) ->
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t).
Proof.
 intros K X O. exists rs,G,a,b,t. split;[reflexivity|].
 split;[exact K|]. split;[|exact O]. pose proof (proj2 O) as E.
 change (length rs=markerAt 2 Q) in E. rewrite <-E. exact X.
Qed.
Lemma extract_update ka Q rs G a b t :
 6<=ka -> rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 let x:=newL (upperP ka) (atDate ka Q) rs in
 x=writes ka (S Q) (S (length rs)) /\
 removelast x=writes ka (S Q) (length rs) /\
 ordinary (S Q) (lin3e505_step.advance ka Q (length rs,G,a,b)).
Proof.
 intros K H x. destruct (read_root _ _ _ _ _ _ _ H) as [E O].
 pose proof (old_enough _ _ O) as A. change (length rs<=Q) in A.
 assert (X:x=newL (upperP ka) (due ka Q) (writes ka Q (length rs))).
 { unfold x,atDate. rewrite amount_at. exact (f_equal (newL _ _) E). }
 rewrite X. split;[apply rewrite_row;assumption|]. split;[apply drop_row;assumption|].
 exact (next_ordinary _ _ _ O).
Qed.
Lemma write_place ka Q rs G b t v g u :
 let P:=upperP ka in let x:=newL P (atDate ka Q) rs in
 6<=ka -> rootShape ka Q (lvOf P (rs,G,None,b)::t) ->
 solid P x -> rootShape ka (S Q) (lvOf P (x,v,Some g,b)::u).
Proof.
 intros P x K H F. destruct (extract_update _ _ _ _ _ _ _ K H) as (E & _ & O).
 fold P x in E. assert (L:length x=S (length rs)).
 { rewrite E. unfold lin3h15_e504_class.writes. rewrite map_length,length_seq. reflexivity. }
 apply write_out;[exact F|rewrite L;exact E|rewrite L].
 exact O.
Qed.
Lemma write_drop ka Q rs G g b t v h u :
 let P:=upperP ka in let x:=newL P (atDate ka Q) rs in
 6<=ka -> rootShape ka Q (lvOf P (rs,G,Some g,b)::t) ->
 solid P x -> rootShape ka (S Q) (lvOf P (removelast x,v,None,
    match b with None=>Some h | Some _=>None end)::u).
Proof.
 intros P x K H F. destruct (extract_update _ _ _ _ _ _ _ K H) as (_ & E & O).
 fold P x in E. assert (L:length (removelast x)=length rs).
 { rewrite E. unfold lin3h15_e504_class.writes. rewrite map_length,length_seq. reflexivity. }
 apply write_out;[|rewrite L;exact E|rewrite L;destruct b;exact O].
 unfold solid in *. destruct x as [|a l];[constructor|].
 assert (B:a::l<>[]) by discriminate.
 rewrite (app_removelast_last 0%Z B) in F.
 apply Forall_app in F. exact (proj1 F).
Qed.
End lin3e544_write.

Module lin3e544_move.
Import lin3e34_tr lin3e41_tow lin3e223_place lin3e281_clear lin3e525_tick lin3e526_child lin3e41_cyc lin3e540_touch lin3e544_head lin3e544_write.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR.
Theorem root_rise ka Q P z w :
 6<=ka -> P=upperP ka -> Rise P (atDate ka Q) z w ->
 rootShape ka Q z -> rootShape ka (S Q) w.
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|f r rs g gf t u H F T L A];subst r.
 - intros (rs & G & a & b & t & X & _). discriminate.
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. exact (write_place ka Q rs G b t _ _ t K I B).
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. unfold mgS. eapply (write_drop ka Q rs _ g None t);[exact K|exact I|exact B].
 - pose proof (proj2 (budget_solid _ _ _ H)) as B. rewrite E in B |- *.
   intro I. exact (write_drop ka Q rs _ g (Some gf) t _ 0%N u K I B).
Qed.
Lemma charge_write ka Q f rs G g gf t u y :
 6<=ka -> dP f=upperP ka ->
 charged f (atDate ka Q) rs G g gf ->
 rootShape ka Q (lvOf (dP f) (rs,G,Some g,Some gf)::t) ->
 rootShape ka (S Q) (lvOf (dP f) (empty_row f (atDate ka Q) (rs,G,Some g,Some gf) y)::u).
Proof.
 intros K E ((H & _) & _) I. pose proof (proj2 (budget_solid _ _ _ H)) as B.
 unfold empty_row. rewrite E in B,I |- *.
 exact (write_drop ka Q rs G g (Some gf) t _ 0%N u K I B).
Qed.
End lin3e544_move.

Module lin3e544_restore.
Import lin3e41_tow lin3e223_place lin3e281_clear lin3e529_join lin3e525_tick lin3e526_child lin3e227_upper lin3e299_loose lin3e539_unwind
 lin3e540_cross lin3e540_touch lin3e540_visit lin3e544_head lin3e544_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR.
Lemma root_lone ka Q v :
 ~rootShape ka Q [loose (upperP ka) v].
Proof.
 intro A.
 set (P:=upperP ka). set (g:=Z.to_N (v-tollL P)).
 destruct (read_root ka Q [] (sixGap P) (Some g) None [] A) as [_ [L M]].
 change (1=Q mod 4) in L. change (0=(Q+1)/2) in M.
 pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod Q 4 ltac:(lia)). lia.
Qed.
Lemma root_contact ka Q P ds ss C x v y :
 6<=ka -> P=upperP ka -> descend P ds ss (atDate ka Q) C x v ->
 rootShape ka Q (zoneT ds ss [loose C v]) ->
 rootShape ka (S Q) (refill ds ss (atDate ka Q) y).
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [w x v G B T|w ds ss r rs G g gf C x v s H A];subst.
 - cbn [zoneT]. rewrite E. intro J. exact (False_rect _ (root_lone _ _ _ J)).
 - intro I. exact (charge_write ka Q w rs G g gf _ _ _ K E H I).
Qed.
Theorem visit_root ka Q a p z b e w :
 6<=ka -> visit ka Q a p z b e w ->
 rootShape ka Q z -> rootShape ka (S Q) w.
Proof.
 intros K V. destruct V as [db p z w A|f ds row ss p r a b j e D Stop Scale|
   ds ss C x v p r Scan Space].
 - exact (root_rise _ _ _ _ _ K eq_refl A).
 - destruct row as [[[rs G] [g|]] [gf|]];try solve [destruct ds;contradiction].
   assert (H:charged f r rs G g gf) by (destruct ds;exact (proj1 Stop)). intro I. unfold newRows,a,b. cbn [cleared zoneT].
   eapply (charge_write ka Q f rs G g gf);[exact K|exact D|exact H|exact I].
 - exact (root_contact ka Q _ ds ss C x v _ K eq_refl Scan).
Qed.
End lin3e544_restore.

Module lin3e545_layout.
Import lin3e20_zone lin3e34_tr lin3e8_arith lin3e11_inv lin3e541_phase.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e280_gap.coin lin3e271_full.train_cost
 lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e9_unit.KR.
Definition positions (v:lev) := length (fst (fst v)).
Definition fitsRow A v :=
 4<=A /\ digitR v=A mod 4 /\ positions v+1=(A+1)/2.
Fixpoint built d A (z:list lev) : Prop :=
 match d,z with
 | 0,_=> True
 | S h,v::t=> fitsRow A v /\ built h (A/4) t
 | _,_=>False
 end.
Lemma fit_place A v w :
 fitsRow A v -> digitR v=0 \/ digitR v=2 ->
 digitR w=S (digitR v) -> positions w=S (positions v) ->
 fitsRow (S A) w /\ S A/4=A/4.
Proof.
 unfold fitsRow. intros (L & D & X) H E M.
 pose proof (Nat.div_mod A 4 ltac:(lia)).
 pose proof (Nat.div_mod (S A) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A) 4 ltac:(lia)).
 pose proof (Nat.div_mod (A+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A+1) 2 ltac:(lia)). lia.
Qed.
Lemma fit_drop A v w :
 fitsRow A v -> digitR v=1 \/ digitR v=3 ->
 digitR w=S (digitR v) mod 4 -> positions w=positions v ->
 fitsRow (S A) w /\
 (digitR v=1 -> S A/4=A/4) /\ (digitR v=3 -> S A/4=S (A/4)).
Proof.
 unfold fitsRow. intros (L & D & X) H E M.
 pose proof (Nat.div_mod A 4 ltac:(lia)).
 pose proof (Nat.div_mod (S A) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A) 4 ltac:(lia)).
 pose proof (Nat.div_mod (A+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (A+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S A+1) 2 ltac:(lia)).
 destruct H as [F|F];rewrite F in E;[change (digitR w=2) in E|change (digitR w=0) in E];lia.
Qed.
Lemma marker_length P rs G a b :
 positions (lvOf P (rs,G,a,b))=S (length rs).
Proof.
 change (length (gapsOf P rs++[G])=S (length rs)).
 unfold gapsOf. rewrite app_length,map_length. cbn [length]. lia.
Qed.
Lemma more P r rs : length (newL P r rs)=S (length rs).
Proof. unfold newL. rewrite trR_length,map_length. reflexivity. Qed.
Lemma same P r rs : length (removelast (newL P r rs))=length rs.
Proof. rewrite removelast_length,more. reflexivity. Qed.
End lin3e545_layout.

Module lin3e545_build.
Import lin3e34_tr lin3e38_up lin3e41_tow lin3e281_clear lin3e525_tick lin3e41_cyc lin3e545_layout.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e280_gap.coin lin3e271_full.train_cost
 lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e9_unit.KR.
Theorem regular_rows P r z w : Rise P r z w ->
 forall d A, built d A z -> built d (S A) w.
Proof.
 intro V. induction V as [P r K L H|f r rs G b z U F|f r rs g z U F M|
   f r rs g gf z w U F M J A IH];intros [|d] Q T;try exact I;try contradiction.
 - destruct T as [B C].
   destruct (fit_place Q _ (lvOf (dP f) (plS (dP f) r rs G b)) B)
     as [X E].
   + destruct b;[right|left];reflexivity.
   + destruct b;reflexivity.
   + unfold plS. rewrite !marker_length,more. reflexivity.
   + split;[exact X|rewrite E;exact C].
 - destruct T as [B C].
   destruct (fit_drop Q _ (lvOf (dP f) (mgS (dP f) r rs g)) B)
     as (X & E & _).
   + left. reflexivity.
   + reflexivity.
   + unfold mgS. rewrite !marker_length,same. reflexivity.
   + split;[exact X|rewrite (E eq_refl);exact C].
 - destruct T as [B C].
   destruct (fit_drop Q _ (lvOf (dP f) (afterCarry (dP f) r rs g)) B)
     as (X & _ & E).
   + right. reflexivity.
   + reflexivity.
   + unfold afterCarry. rewrite !marker_length,same. reflexivity.
   + split;[exact X|rewrite (E eq_refl);exact (IH _ _ C)].
Qed.
Lemma clear_fit Q f r rs G g gf x :
 let s:lst:=(rs,G,Some g,Some gf) in
 fitsRow Q (lvOf (dP f) s) ->
 fitsRow (S Q) (lvOf (dP f) (empty_row f r s x)) /\ S Q/4=S (Q/4).
Proof.
 intros s F. destruct (fit_drop Q _ (lvOf (dP f) (empty_row f r s x)) F)
    as (X & _ & E).
 - right. reflexivity.
 - reflexivity.
 - unfold s,empty_row. cbn [rsOf fst]. rewrite !marker_length,same. reflexivity.
 - exact (conj X (E eq_refl)).
Qed.
End lin3e545_build.

Module lin3e545_return.
Import lin3e41_tow lin3e280_gap lin3e281_clear lin3e526_stop lin3e299_loose lin3e539_unwind lin3e540_cross lin3e545_layout lin3e545_build.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap coin lin3e271_full.train_cost
 lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e9_unit.KR.
Lemma stopped_rows f ds s ss r :
 stops f ds s ss r ->
 forall Q x,
 built (S (length ds)) Q (zoneT (f::ds) (s::ss) []) ->
 built (S (length ds)) (S Q) (zoneT (f::ds) (cleared (f::ds) (s::ss) r x) []).
Proof.
 revert f s ss r. induction ds as [|a ds IH];intros f [[[rs G] [g|]] [gf|]] ss r H;
    try contradiction;intros Q x [F B].
 - split;[|exact I]. exact (proj1 (clear_fit _ f r _ _ _ _ _ F)).
 - destruct ss as [|t ss];[destruct H as [_ U];contradiction|].
   destruct H as (_ & E & U).
   pose proof (clear_fit Q f r rs G g gf
     (coin f r (rs,G,Some g,Some gf)) F) as [X Y].
   split;[exact X|]. rewrite Y.
   exact (IH a t ss _ U (Q/4) x B).
Qed.
Lemma contact_rows P ds ss r C x v :
 descend P ds ss r C x v ->
 forall Q y, S Q=4*4^length ds ->
 built (length ds) Q (zoneT ds ss [loose C v]) ->
 built (S (length ds)) (S Q) (refill ds ss r y).
Proof.
 intro V. induction V as [f x v K B H|f ds ss r rs G g gf C x v s U J IH];intros Q y E T.
 - change (S Q=4) in E. rewrite E.
   split;[split;[lia|split;reflexivity]|exact I].
 - destruct T as [F A]. destruct (clear_fit Q f r rs G g gf (coin f r s) F) as [X Y].
   split;[exact X|]. rewrite Y. apply IH;[|exact A].
   cbn [length] in E. rewrite Nat.pow_succ_r in E by lia.
   pose proof (Nat.div_mod (S Q) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S Q) 4 ltac:(lia)). lia.
Qed.
End lin3e545_return.

Module lin3e548_max.
Import lin3e34_tr lin3e41_tow lin3e223_place lin3e38_fin lin3e255_tick lin3e504_class lin3e504_update lin3e505_clock lin3e525_tick lin3e525_plan
 lin3e259_index lin3e540_touch lin3e504_hist lin3e544_head lin3e546_gate.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Lemma max_compare f g : LvD f -> LvD g -> dP f=dP g ->
 (dD0 g+4*dM f<=4^Z.of_nat (dP g))%Z.
Proof.
 intros (_ & _ & _ & _ & _ & _ & E & _ & _ & _ & T & _)
   (_ & _ & _ & _ & _ & _ & F & _) H.
 rewrite F,<-H,<-E. exact T.
Qed.
Lemma root_max ka f : 6<=ka -> LvD f -> dP f=upperP ka ->
 (dM f<=M2K ka)%Z.
Proof.
 intros K F E. pose proof (max_compare f (root ka 0 0 0) F
   (root_ok ka 0 0 0 ltac:(lia)) E) as A.
 change (D02K ka+4*dM f<=4^Z.of_nat (upperP ka))%Z in A.
 unfold M2K,D02K,upperP in *. lia.
Qed.
Lemma any_budget ka Q f rs G a b t :
 6<=ka -> dP f=upperP ka -> budgeted f (atDate ka Q) rs ->
 rootShape ka Q (lvOf (dP f) (rs,G,a,b)::t) ->
 rootLimit ka Q.
Proof.
 intros K P (F & _ & _ & B) X. rewrite P in B,X.
 destruct (read_root _ _ _ _ _ _ _ X) as [E O].
 pose proof (old_enough _ _ O) as M. change (length rs<=Q) in M.
 pose proof (proj2 O) as T. change (length rs=markerAt 2 Q) in T.
 apply (proj2 (limit_iff _ _ K)). rewrite <-T.
 unfold atDate in B. rewrite <-amount_at,E,rewrite_row in B by assumption.
 unfold lin3h15_e504_class.writes in B. rewrite Forall_map,Forall_forall in B.
 assert (J:In (length rs) (seq 0 (S (length rs)))) by (apply in_seq;lia).
 pose proof (proj2 (proj1 (B _ J))) as U. rewrite written_value in U by lia.
 exact (Z.le_trans _ _ _ U (root_max _ _ K F P)).
Qed.
End lin3e548_max.

Module lin3e551_stamp.
Import lin3e41_tow lin3e229_hit lin3e288_reserve lin3e42_fast lin3e525_tick lin3e34_tr lin3e38_up lin3e257_budget lin3e261_pay lin3e505_pay
 lin3e223_place lin3e545_layout lin3e544_head lin3e540_touch lin3e526_child lin3e281_clear lin3e280_gap lin3e41_cyc lin3e551_read.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR.
Lemma sent_full ka Q rs G g gf t u :
 let P:=upperP ka in let x:=lastPaid P (atDate ka Q) rs in
 6<=ka -> rootShape ka Q (lvOf P (rs,G,Some g,Some gf)::t) ->
 (2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2))%Z ->
 sent ka Q (lvOf P (rs,G,Some g,Some gf)::t)
   (lvOf P (afterCarry P (atDate ka Q) rs g)::u).
Proof.
 intros P x K H W.
 destruct (root_exit _ _ _ _ _ _ _ K H) as [E B].
 change (x=exitPay ka Q (length rs)) in E.
 unfold sent,afterCarry. rewrite !visible_row,same. fold x. split.
 - rewrite E. reflexivity.
 - intro. exact (rich_return P x g (regA_PL ka 1 ltac:(lia)) (eq_ind_r (fun y=>(0<=y)%Z) B E) W).
Qed.
Lemma sent_rise ka Q P z w :
 6<=ka -> P=upperP ka -> Rise P (atDate ka Q) z w ->
 rootShape ka Q z -> sent ka Q z w.
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|f r rs g gf t u H F T L A];subst r.
 - intros (rs & G & a & b & t & X & _). discriminate.
 - rewrite E. intro I. pose proof (proj1 (root_exit _ _ _ _ _ _ _ K I)) as Y.
   unfold sent,plS. rewrite !visible_row,more. split;[|destruct b;discriminate].
   unfold lastPaid in Y. rewrite Y. reflexivity.
 - rewrite E. intro I. pose proof (proj1 (root_exit _ _ _ _ _ _ _ K I)) as Y.
   unfold sent,mgS. rewrite !visible_row,same. split;[|discriminate].
   unfold lastPaid in Y. rewrite Y. reflexivity.
 - destruct L as ((_ & W & _) & _). rewrite E in W |- *.
   intro I. exact (sent_full _ _ _ _ _ _ _ _ K I W).
Qed.
Lemma sent_charged ka Q d rs G g gf t u :
 let row:lst:=(rs,G,Some g,Some gf) in let r:=atDate ka Q in
 6<=ka -> dP d=upperP ka -> charged d r rs G g gf ->
 rootShape ka Q (lvOf (dP d) row::t) ->
 sent ka Q (lvOf (dP d) row::t) (lvOf (dP d) (empty_row d r row (coin d r row))::u).
Proof.
 intros row r K E ((_ & _ & X) & _ & (_ & W & _) & _) I.
 unfold coin,row. cbn [brief payment]. rewrite <-X.
 unfold empty_row. cbn [rsOf]. rewrite <-X,E in W. rewrite E in I |- *.
 exact (sent_full _ _ _ _ _ _ _ _ K I W).
Qed.
End lin3e551_stamp.

Module lin3e552_scan.
Import lin3e41_tow lin3e525_tick lin3e34_tr lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3e257_gate.outR.
Inductive observed (P:nat) (r:Z) : list lev -> list lev -> Prop :=
| growing G a :
   observed P r [] [([G],Some a,None)]
| adding f rs G b t F g c u :
   dP f=P -> budgeted f r rs ->
   observed P r (lvOf P (rs,G,None,b)::t)
     (lvOf P (newL P r rs,F,Some g,c)::u)
| keeping f rs G g b t F c u :
   dP f=P -> budgeted f r rs ->
   observed P r (lvOf P (rs,G,Some g,b)::t)
     (lvOf P (removelast (newL P r rs),F,None,c)::u).
Lemma see_rise P r z w : Rise P r z w -> observed P r z w.
Proof.
 intro A. destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|
    f r rs g gf t u H F T L A].
 - constructor.
 - eapply adding;[reflexivity|exact H].
 - eapply keeping;[reflexivity|exact H].
 - eapply keeping;[reflexivity|exact H].
Qed.
End lin3e552_scan.

Module lin3e552_start.
Import lin3e530_ledger lin3e34_tr lin3e544_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e257_gate.outR.
Definition spare (a:option N) := match a with None=>1 | Some _=>0 end.
Definition recorded P l k r u z :=
 exists rs G a b t,
 z=lvOf P (rs,G,a,b)::t /\ solid P rs /\
 rs=ledger l k r u (length rs) /\ length rs<=u /\ u<=2*length rs+spare a.
End lin3e552_start.

Module lin3e552_max.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate lin3e34_tr lin3e39_inst lin3e545_layout.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_div.token outR.
Lemma last_bounded f rs r :
 budgeted f r rs -> last (newL (dP f) r rs) 0<=dM f.
Proof.
 intros (_ & _ & _ & B). rewrite Forall_forall in B.
 assert (F:newL (dP f) r rs<>[]).
 { intro H. pose proof (more (dP f) r rs). rewrite H in H0. discriminate. }
 apply (fun X=>proj2 (proj1 (B (last (newL (dP f) r rs) 0) X))).
 pose proof (app_removelast_last 0 F) as Y.
 rewrite Y at 2. apply in_or_app. right. left. reflexivity.
Qed.
Local Transparent outR.
Lemma out_eq ka d r u m :
 dlam d=lam3 -> dkap d=kap3K ka ->
 outR d (inputAt lam3 (kap3K ka) r u) m=passAt lam3 (kap3K ka) r u m.
Proof. intros L K. unfold outR. rewrite L,K. reflexivity. Qed.
Local Opaque outR lam3 kap3K.
End lin3e552_max.

Module lin3e558_quiet.
Import lin3e41_tow lin3e525_tick lin3e257_budget lin3e41_cyc lin3e551_read lin3e503_direct lin3e34_tr lin3e525_raw lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition pocket P M (v:fields) :=
 let '(_,G,a,b):=v in lin3e34_tr.GI P M ([],G,a,b).
Definition stocked P M z := pocket P M (visible z).
Lemma read_stock P M rs G a b t :
 stocked P M (lvOf P (rs,G,a,b)::t) <-> lin3e34_tr.GI P M (rs,G,a,b).
Proof. unfold stocked. rewrite visible_row. destruct a,b;reflexivity. Qed.
Lemma give_stock P M s t :
 lin3e34_tr.GI P M s -> stocked P M (lvOf P s::t).
Proof. destruct s as [[[rs G] a] b]. apply read_stock. Qed.
Definition settled d r rs (a:option N) :=
 budgeted d r rs /\
 match a with
 | None=>True
 | Some _=>merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs)
 end.
Lemma quiet_rise d r rs G a b t :
 let P:=dP d in let z:=lvOf P (rs,G,a,b)::t in
 phaseR (visible z)<>3 -> stocked P (dM d) z -> settled d r rs a ->
 exists w, Rise P r z w /\ stocked P (dM d) w /\ tl w=t.
Proof.
 intros P z. unfold z,P. rewrite visible_row,read_stock.
 intros N H [B F]. pose proof B as [D [U L]].
 destruct a as [g|].
 - destruct b as [gf|];[contradiction|].
   destruct H as [E H]. change (G=sixGap (dP d)) in E. subst G.
   exists (lvOf (dP d) (mgS (dP d) r rs g)::t).
   split;[exact (RiseMerge d r rs g t B (conj eq_refl H) F)|].
   split;[apply give_stock|reflexivity].
   exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs g t (conj eq_refl H) L F)).
 - exists (lvOf (dP d) (plS (dP d) r rs G b)::t).
   split;[exact (RisePlace d r rs G b t B H)|].
   split;[apply give_stock|reflexivity].
   exact (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs G b t H L)).
Qed.
End lin3e558_quiet.

Module lin3e558_idle.
Import lin3e38_fin lin3e223_place lin3e558_quiet.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition rootStock ka z := stocked (upperP ka) (M2K ka) z.
End lin3e558_idle.

Module lin3e560_mass.
Import lin3e41_tow lin3e230_cost lin3e42_fast lin3e525_tick lin3e288_class lin3e257_gate lin3e526_child lin3e526_stop lin3e20_zone lin3e233_mark
 lin3e366_train lin3e529_rows lin3e536_limit lin3e297_weight lin3e292_price lin3e529_amount lin3e203_ret lin3e276_stop lin3e552_max lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_div.token outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma stop_weight d r rs G g gf :
 let P:=dP d in let x:=outR d r (length rs) in
 RegA P -> charged d r rs G g gf -> short_input P x g gf ->
 Z.of_nat (stopMass P x g gf)<=8*p4 (S (Pnx P)).
Proof.
 intros P x R ((B & _ & E) & _ & (A & _) & T) [_ H].
 pose proof (last_bounded _ _ _ B) as U. change (lastPaid (dP d) r rs<=dM d) in U. rewrite E in U.
 pose proof (max_width _ (proj1 B)) as D.
 assert (Y:4*x<=4^Z.of_nat P) by (unfold P,x;clear - U D;lia).
 set (L:=Z.to_N (thirdGap P gf)).
 assert (W:2*Z.of_N L<p4 (S (Pnx P))) by (unfold L,P;rewrite Z2N.id by exact T;exact H).
 pose proof (weight_limit P x g L R Y A W) as F.
 unfold lin3e292_price.weight in F. unfold stopMass,difference. fold L.
 rewrite Z.sub_sub_distr. exact F.
Qed.
Lemma last_cap d r row e :
 let P:=dP d in let q:=S (Pnx P) in let z:=sizeD q (e-2) in
 let pr:=quote [d] [row] r e in
 RegA P -> stops d [] row [] r -> scales3 q (e-2) -> snd pr<=power z ->
 fst pr<=80*p4 z.
Proof.
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
 intros P q z pr R [C [_ H]] Scale Bill.
 exact (token_ceiling q (e-2) (stopValue P (outR d r (length rs)) g gf)
  _ Scale (stop_weight _ _ _ _ _ _ R C H) Bill).
Qed.
End lin3e560_mass.

Module lin3e561_cash.
Import lin3e41_tow lin3e525_tick lin3e545_layout lin3e34_tr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill
 lin3e227_upper.tollL.
Local Transparent lin3e257_exit.exitR.
Lemma credited d r rs : budgeted d r rs -> 0<=lastPaid (dP d) r rs.
Proof.
 intros ((_ & _ & _ & L & _) & _ & _ & B). rewrite Forall_forall in B.
 assert (F:newL (dP d) r rs<>[]).
 { intro H. pose proof (more (dP d) r rs). rewrite H in H0. discriminate. }
 assert (I:In (last (newL (dP d) r rs) 0) (newL (dP d) r rs)).
 { pose proof (app_removelast_last 0 F) as Y.
   rewrite Y at 2. apply in_or_app. right. left. reflexivity. }
 exact (Z.le_trans _ _ _ L (proj1 (proj1 (B _ I)))).
Qed.
End lin3e561_cash.

Module lin3e562_exit.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate lin3e39_inst lin3e550_gain lin3e41_fin lin3e554_source lin3e555_age lin3e34_tr
 lin3e552_max lin3e514_deficit lin3e554_guard.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad outR lin3e553_scan.upperAmount lin3e549_normal.regularPrice lam3
 kap3K ageValue lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Transparent lin3e257_exit.exitR.
Lemma upper_paid k u i j l :
 lastPaid (upstairs k) (ageBase k u) (upperList k u)=upperValue k u (u/2) /\
 outR (d3K k i j l) (ageBase k u) (length (upperList k u))=upperValue k u (u/2).
Proof.
 unfold ageBase,upperList,upperValue.
 split.
 - apply (last_ledger lam3 (kap3K k) (initialUpper k) (proj1 high_scale)).
   pose proof (Nat.Div0.mul_div_le u 2);lia.
 - rewrite (out_eq k (d3K k i j l) (initialUpper k) u _ (eq_sym lam3_T)
      (eq_sym (kap3K_T k))).
   unfold ledger. rewrite map_length,seq_length. reflexivity.
Qed.
Definition paidLedger d r z :=
 z<>[] /\ forall rs G a b t,
 z=lvOf (dP d) (rs,G,a,b)::t ->
 lastPaid (dP d) r rs=outR d r (length rs).
End lin3e562_exit.

Module lin3e569_scan.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e503_direct lin3e15_ucls lin3e34_tr lin3e537_cross lin3e552_max lin3e525_pass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_gate.outR lin3e227_upper.tollL lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save lin3e39_inst.lamT lin3e39_inst.kapT.
Local Transparent lin3e257_exit.exitR.
Definition fundedScan d r rs :=
 budgeted d r rs /\ merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs).
Lemma individual_land d v :
 loneAdmission d v -> (dlo d<=v<=dM d)%Z /\ lin3e15_ucls.LandG (dcl d) (dP d) (Z.to_N v).
Proof.
 intros [[_ [_ [_ B]]] _]. change (newL (dP d) v []) with [v] in B.
 exact (Forall_inv B).
Qed.
Local Transparent lastPaid.
Theorem scan_ledger d l c r h m :
 (2<=l)%Z -> m<=h ->
 (forall j,j<m -> (dlo d<=passAt l c r (h-1) j<=dM d)%Z) ->
 (forall j,j<=m -> loneAdmission d (passAt l c r h j)) ->
 fundedScan d (inputAt l c r h) (ledger l c r h m).
Proof.
 intros L M B F. destruct (F m (le_n _)) as [[D [H _]] A].
 split.
 - split;[exact D|]. split;[exact H|].
   unfold tested. rewrite rewrite_ledger by assumption.
   unfold ledger,tagged. rewrite !Forall_map,!Forall_forall.
   replace (S h-1) with h by lia. split;intros j J;apply in_seq in J.
   + apply B;lia.
   + apply individual_land. apply F;lia.
 - unfold lastPaid. rewrite last_ledger by assumption. exact A.
Qed.
Theorem scan_final d l c r h m :
 (2<=l)%Z -> m<=h ->
 budgeted d (inputAt l c r h) (ledger l c r h m) ->
 (passAt l c r h m<=dM d)%Z.
Proof.
 intros L M B. pose proof (last_bounded _ _ _ B) as A.
 rewrite last_ledger in A by assumption. exact A.
Qed.
End lin3e569_scan.

Module lin3e569_track.
Import lin3e530_ledger lin3e545_layout lin3e34_tr lin3e552_scan lin3e552_start lin3e551_read.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e227_upper.tollL lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save lin3e39_inst.lamT lin3e39_inst.kapT.
Local Transparent lin3e257_exit.exitR.
Definition exactCount h z :=
 let '(m,G,a,b):=visible z in 2*m+spare a=h.
Lemma keep_count P r h z w :
 z<>[] -> exactCount h z -> observed P r z w -> exactCount (S h) w.
Proof.
 intros N H V. destruct V as [G a|f rs G b t F g c v D B|f rs G g b t F c v D B].
 - contradiction.
 - unfold exactCount in *. rewrite visible_row in H. rewrite visible_row,more. cbn [spare] in *. lia.
 - unfold exactCount in *. rewrite visible_row in H. rewrite visible_row,same. cbn [spare] in *. lia.
Qed.
Definition onLedger P l c r h z :=
 recorded P l c r h z /\ exactCount h z.
Theorem ledger_shape P l c r h z :
 onLedger P l c r h z ->
 exists G a b t,z=lvOf P (ledger l c r h (h/2),G,a,b)::t /\ 2*(h/2)+spare a=h.
Proof.
 intros [(rs & G & a & b & t & -> & D & Y & J) B].
 unfold exactCount in B. rewrite visible_row in B.
 assert (M:length rs=h/2).
 { pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
   destruct a;cbn [spare] in B;lia. }
 exists G,a,b,t. rewrite M in Y,B. rewrite Y. split;[reflexivity|exact B].
Qed.
End lin3e569_track.

Module lin3e602_drive.
Import Individual62 lin3b2_rle lin3c3_marker lin3e203_ret lin3e359_return lin3e476_step lin3e532_budget lin3e525_bridge.
Local Open Scope nat_scope.
Local Opaque power lin3e93_sweep.p4.
Section Far. Context {ic:lin3e476_step.Far}.
Definition measured n Fb bare j f Q (db:bool) p z c :=
 creditAt (reserve_at bare j) p f /\
 exists R,mk6 *> (if db then trainE p f (right_at bare j)
                 else end_train p f (right_at bare j))=den R 0inf /\ freeAt n Fb R Q z c.
End Far.
End lin3e602_drive.

Module lin3e613_wide.
Import Individual62 lin3e213_train lin3e214_end lin3e216_room lin3e20_zone lin3e42_fast lin3e227_upper lin3e229_hit lin3e274_return lin3e288_reserve
 lin3e297_saved lin3e297_interval lin3e299_loose lin3e525_tick lin3e536_flow lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Definition spill P v := forall a b x g,
 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 let r:=further P x g (save P (N.of_nat v) a b) in
 p4 (PEof (Pnx P))<=r-tollL (Pnx P) /\ ~narrowSeed (Pnx P) r.
Theorem wide_save P v :
 RegA P -> p4 (S (PEof (Pnx P)))<=Z.of_nat v -> spill P v.
Proof.
 intros R L a b x g A B U H V r.
 pose proof (saved_bounds P (N.of_nat v) a b R A B U) as M. rewrite p4plus in M.
 pose proof (lin3e274_return.next_scale P) as E.
 pose proof (bill_interval _ _ _ R H V) as F.
 pose proof (lin3e299_loose.toll_room _ (proj2 (proj2 R))) as J.
 pose proof (compare_p4 (3+S (Pnx P)) (PEof (Pnx P)) ltac:(unfold PEof;lia)) as D.
 rewrite p4plus in D. change (p4 3) with 64 in D.
 pose proof (four_pos (S (Pnx P))). rewrite fourS in L.
 unfold narrowSeed,r,further. lia.
Qed.
End lin3e613_wide.
