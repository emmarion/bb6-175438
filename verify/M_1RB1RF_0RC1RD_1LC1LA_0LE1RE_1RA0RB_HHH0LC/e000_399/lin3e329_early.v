From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e201_apply lin3e201_law lin3e202_blank lin3e202_five lin3e203_parent lin3e203_ret lin3e209_drop lin3e210_pair lin3e210_six lin3e212_place lin3e214_rear lin3e216_five lin3e216_gap lin3e216_room lin3e218_five lin3e218_pair lin3e218_space lin3e221_blocks lin3e221_loop lin3e221_partial lin3e221_place lin3e221_start lin3e222_five lin3e223_five lin3e223_place lin3e223_return lin3e224_five lin3e224_rear lin3e225_contact lin3e225_five lin3e225_gap lin3e225_path lin3e226_exit lin3e226_path lin3e226_space lin3e227_first lin3e227_five lin3e228_five lin3e228_loop lin3e231_exit lin3e231_known lin3e231_rear lin3e234_scale lin3e241_entry lin3e241_exit lin3e241_fund lin3e248_decrease lin3e328_opening lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e248_decrease lin3e209_drop lin3e210_six lin3e203_ret lin3e210_pair lin3e212_place lin3e214_rear lin3e216_gap lin3e203_parent lin3e201_apply lin3e201_law lin3e202_five lin3e202_blank lin3e216_five lin3e216_room lin3e218_pair lin3e218_five lin3e221_blocks lin3e221_place lin3e221_partial lin3e221_loop lin3e221_start lin3e218_space lin3e226_space lin3e234_scale lin3e241_entry lin3e222_five lin3e223_return lin3e225_gap lin3e225_contact lin3e224_rear lin3e224_five lin3e225_path lin3e225_five lin3e223_five lin3e226_exit lin3e226_path lin3e231_exit lin3e241_fund lin3e241_exit lin3e227_first lin3e227_five lin3e228_five lin3e231_rear lin3e231_known lin3e328_opening.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e228_loop lin3e93_sweep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e209_supply.tsize lin3e35_kap.PK lin3e213_pair.firstT count5 lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque upperRemainder upperReturn lin3e223_eight.newGap lin3e223_lower.nextRear lin3e224_merge.highState lin3e92_inv.remT lin3e224_cross.qHigh.
Local Opaque lin3e224_guard.upperOK lin3e224_cross.highPaid highLeft highReturn lin3e225_born.childAt lin3e225_short.upperDebt lin3e225_short.upperMass.
Local Opaque lin3e222_child.ascent pending blocks lin3e222_values.childNumbers lin3e219_path.suffix8 bigToken.
Local Opaque exitSize stackExit backGap lin3e226_train.trainResult.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv lin3e227_start.zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e227_relay.Relay PairInv highLeft stackExit exitSize.
Local Opaque lin3e228_free.advance lin3e228_two.twoTurns lin3e228_free.Aligned lin3e227_relay.balanceAt.
Local Opaque lin3e229_facts.highLast lin3e229_test.passesU lin3e229_facts.fits.
Local Opaque lin3e230_loop.ThirdAt lin3e230_tight.funded.
Section Bottom.
Variables (src:Q*tape) (L:side).
Hypothesis Inlet : open_at 1 (N.to_nat rear) lin3e202_blank.beyond src L.
Theorem with_interval_start z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists v g h c,
 h<=N.to_nat rear /\ slack z h /\ ready_pair 1 5 1 v g h /\ src -[L3]->+ c /\
 PairInv 1 count5 3 0 (Placed (tailgap 5 1 v)) L (rearTrains 1 g h lin3e202_blank.beyond) c.
Proof.
 intros Zlo Zhi.
 destruct Inlet as (x & y & V & (Y & Y1) & X & (VN & WV) & u & c & v & U & _ & C & B & R).
 pose proof (rear_bound 5 1 x y u c ltac:(lia) ltac:(change (4<=4);lia) Y U) as Z.
 pose proof (gap_ceiling 5 1 x y u c ltac:(lia) ltac:(change (4<=4);lia) C X U) as Y2.
 pose proof (proj2 (proj2 (scale_room 1))) as D2.
 change (3*p4 (S (sizeV (t0 1)))<=p4 (height 5))%Z in D2.
 assert (G:(Z.of_nat (afterV 5 1 x y u c)<=p4 (height 5))%Z) by (clear - Y1 Y2 D2;lia).
 pose proof (ready_five _ _ _ B (conj Z G) (ample_five V WV)) as F.
 destruct (next_pair 5 3 1 v ltac:(lia) enough5 ltac:(lia) (proj1 B)) as [_ A].
 set (h:=remains (sizeV (t0 1)) V (N.to_nat rear-needed (t0 1))) in *.
 set (g:=afterV 5 1 x y u c) in *.
 destruct (normalize_six 1 5 1 v g h lin3e202_blank.beyond (left6 L) F) as (dst & P & S1).
 exists v,g,h,dst. split;[unfold h;eapply Nat.le_trans;[apply first_spend;exact VN|apply Nat.le_sub_l]|]. split;[exact (supply_slack z V Zlo Zhi WV)|]. split;[exact F|]. split.
 - eapply progress_trans;[|exact P]. eapply progress_trans;[exact R|].
   rewrite six_input. exact (A (left6 L) _).
 - split;[exact (Nat.le_succ_diag_r 5)|].
   split;[exact (Nat.le_trans 6 16 _ ltac:(lia) enough_pairs)|].
   exact S1.
Qed.
Theorem with_interval24 z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists u x y b,
 let left:=highLeft (pending 5 count5 12 L) (blocks 5 23 4) (bigToken u x) in
 carryData 5 17 2 u x /\ (p4 (exitSize 1)<=Z.of_nat y<=16*p4 (exitSize 1))%Z /\
 ((16*p4 z<=Z.of_nat b)%Z /\ b<=N.to_nat rear) /\
 src -[L3]->+ stackExit 1 left y b lin3e202_blank.beyond.
Proof.
 intros Zlo Zhi. destruct (with_interval_start z Zlo Zhi) as (v & g & h & c & Cap & F & H & P & I).
 destruct (reach_merge L v g h lin3e202_blank.beyond c H I)
   as (s & m & u & x & rho & a & C & T & Y & U & O & Path).
 pose proof (far_limit 1 5 1 v g h s H (proj1 C)) as M.
 pose proof (far_funds 1 5 1 v g h H) as Z0.
 destruct (high_return 1 d24 (upperRemainder 5 s (behind v g)) rho a (pending 5 count5 12 L)
   (blocks 5 23 4) (bigToken u x) (backGap 1 1 v g h) lin3e202_blank.beyond U O (conj Y M) Z0)
   as (R & D & A & t & cost & W & gap & J & Len & V & G & Run & Ret).
 pose proof (supply_funds z _ _ _ _ _ _ _ _ _ _ _ _ Zlo H F J G) as High.
 assert (Funds:(32*p4 (exitSize 1)<=Z.of_nat gap)%Z).
 { pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale 1)) Zlo)). lia. }
 pose proof (stop_limit 1 d24 _ _ _ _ U M J) as Z1.
 destruct (bounded_exit 1 _ W gap D Len V Funds
    (highLeft (pending 5 count5 12 L) (blocks 5 23 4) (bigToken u x)) (3+t) lin3e202_blank.beyond Z1)
   as (y & b & End & Token & Price & _).
 pose proof (proj2 (supply_exit z 1 _ W gap b Zlo D Len V High Price)) as Bound.
 exists u,x,y,b. cbv zeta.
 exact (conj T (conj Token (conj (conj Bound (spent _ _ _ _ _ _ _ Cap (second_spend _ _ _ _ _ _ H) (child_spend _ _) (exit_spend 1 _ D) G Price))
   (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Path
     (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Ret End))))))).
Qed.
Lemma with_interval40 z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists y b Rt c40, reserve 1 y b Rt /\ ((16*p4 z<=Z.of_nat b)%Z /\ b<=N.to_nat rear) /\
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 /\
 src -[L3]->+ c40.
Proof.
 intros Zlo Zhi. destruct (with_interval24 z Zlo Zhi) as (u & x & y & b & C & (V & Lim) & Gap & P).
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
 exists y,b,Rt,c40.
 assert (Old:(16*p4 (exitSize 1)<=Z.of_nat b)%Z).
 { pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale 1)) Zlo)). lia. }
 split;[exact (conj (conj V Lim) (conj Old Eq))|]. split;[exact Gap|].
 split;[exact (conj (align40 y B) R)|].
 exact (progress_trans _ _ _ _ M (progress_trans _ _ _ _ Y (progress_trans _ _ _ _ A T))).
Qed.
End Bottom.
