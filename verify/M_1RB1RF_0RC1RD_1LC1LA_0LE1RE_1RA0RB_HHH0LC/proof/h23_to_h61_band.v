(* 11 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_z09_fold c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret e106_to_e194_cut
 e110_to_h08_path e12_to_e17_bval e131_to_e197_turn e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e213_to_e220_choice
 e224_to_e483_uniform e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e22_to_e55_even e232_to_e493_land e234_to_h08_back e235_to_e538_residue
 e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e249_end_to_fall e250_to_e282_funded e292_to_e624_price e30_to_e40_chk e39_to_w08_pow
 e426_to_f44_endv e499_to_e512_hit e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e558_to_h89_step e570_to_e617_path e585_to_e684_depth e610_to_h07_all
 e639_to_h12_origin e774_to_xf2_cut e77_to_perf_ta e82_to_e90_run e84_to_e714_step e84_to_zq_form e93_to_e612_life h09_to_h50_depth m1_to_m2_reent.
From L3 Require lin3h23_blank.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h25_dead.
Import lin3e190_merge lin3e82_tok lin3d25_train lin3e9_inv lin3r_rules lin3e197_span lin3c3_marker lin3r_round lin3e233_middle lin3e25_body
 lin3e233_train lin3e233_mark lin3h09_down lin3h09_side lin3e93_sweep lin3h10_exit lin3e247_paid lin3e247_value lin3e249_guard lin3e213_contact
 lin3h21_fail lin3h09_frozen lin3e17_val lin3e51_wake lin3e51_wakef lin3d27_death lin3e213_train lin3e38_lvk.
Lemma remnant r : rs [T1;T0] r=[S0] *> mk6 *> r.
Proof. reflexivity. Qed.
Lemma death_dts y g r : 2<=y ->
 mk6 *> lin3e197_span.behind y g r=trainR (dts y) (Ddeath *> [S0]^^g *> r).
Proof.
 intro H. destruct y as [|p];[lia|]. unfold lin3e197_span.behind.
 replace (S p-1) with p by lia.
 rewrite (lin3e17_val.dts_train p _ ltac:(lia)),lin3e51_wakef.dts_dtsN. reflexivity.
Qed.
Lemma fin_death y g : Fin (mk6 *> lin3e197_span.behind y g 0inf).
Proof. destruct (store_death y g 0inf fin_blank) as (T & E). exists T. exact E. Qed.
Theorem irr_dead n Fb s b y g Q z c :
 irrFar n Fb true s b (rs [T1;T0] (lin3e197_span.behind y g 0inf)) Q z c ->
 irrFar n Fb true s (S b) (mk6 *> lin3e197_span.behind y g 0inf) Q z c.
Proof.
 intros (_ & R & Far & Free). split;[apply fin_death|]. exists R. split;[|exact Free].
 unfold farSide in *. rewrite <-Far. unfold lin3e197_span.behind at 1 3.
 rewrite remnant. replace (S b) with (b+1) by lia. rewrite zsplit. reflexivity.
Qed.
Local Transparent after_any.
Theorem cross_dead q p b v c l Bs s m G :
 let f:=3+z3 q p in let I:=atOdd q s G in
 scales3 q p -> scales5 f v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c (ls l (btoks Bs)) s m G ->
 exists B last, c -[tm]->* last /\
 tailState f (S v) (debt5 q p I b) B (ls l (btoks Bs)) (Ddeath *> 0inf) last.
Proof.
 intros f I A K T (M & _ & W & Z & u & X & RX & R & -> & Balance).
 destruct (contact5 q p _ b W Z u (ls l (btoks Bs)) (trainR (dts (S v)) (Ddeath *> 0inf)) A M T R) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 fold f in K. change (size5 q p) with f in *.
 destruct K as ((V10 & Flo & Fhi) & Big). destruct Band as (Lo & _).
 pose proof (p4_lin f ltac:(lia)) as Lf. rewrite <-p4_eq in Lf.
 pose proof (p4_lin v ltac:(lia)) as Lv. rewrite <-p4_eq in Lv.
 pose proof (four_pos v) as Pv. pose proof (gapZ v) as Gz. rewrite !fourS in Gz.
 assert (Inv:PairInv f (S v) (debt5 q p (atOdd q s G) b) (full KE [] W u (N.to_nat Z+(b-paid4 p))) (ls l (btoks Bs)) (Ddeath *> 0inf)
   (point f (debt5 q p (atOdd q s G) b) (full KE [] W u (N.to_nat Z+(b-paid4 p))) (ls l (btoks Bs)) (trainR (dts (S v)) (Ddeath *> 0inf)))).
 { split;[|split;[exact Ready|reflexivity]]. split;[lia|]. rewrite fourS. lia. }
 destruct (across_train _ _ _ _ _ _ _ Inv ltac:(lia)) as (mid & last & R1 & _ & R2 & Tail).
 eexists. exists last. split;[|exact Tail].
 exact (evstep_trans _ _ _ _ Step (evstep_trans _ _ _ _ R1 R2)).
Qed.
Local Opaque after_any.
End lin3h25_dead.

Module lin3h23_wordb.
Import List lin3r_rules lin3k_phi lin3b1_jump lin3e38_lvk lin3e82_word lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e240_count lin3e136_gap
 lin3e213_train lin3e213_contact lin3e216_room lin3e240_train lin3e214_end lin3e240_finish lin3e77_real lin3m2_ahalf lin3e240_pass lin3e240_size
 lin3e136_d1 lin3e197_span lin3e242_limit lin3e82_tok lin3e93_sweep lin3e249_guard lin3e249_range lin3e249_train lin3e242_fall lin3e44_reach.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma behind5 q p I g : scales5 q p -> within5 q I ->
 StepOKC (awake q p I) (fbehind p g) (length (fbL p g)) (out4 q p g I).
Proof.
 intros H M.
 destruct (wake5_guards _ _ _ H M) as (_ & _ & _ & _ & _ & _ & Gate & _).
 pose proof (train5 q p _ (proj1 H) (proj2 H) Gate) as T.
 pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 destruct (train5_bounds _ _ _ H M) as (B & A & _).
 assert (V:vend (phase4 (p+q) (trainValue4 q p I)) false (N.of_nat g)=Some (out4 q p g I)).
 { unfold vend,phase4. cbv zeta. rewrite B.
   assert (L:0<=lval [0%nat] (p+q) (trainValue4 q p I)).
   { unfold lval. change (hv [0%nat]) with 0. pose proof (four_pos (p+q)). lia. }
   rewrite (proj2 (Z.leb_le _ _) L). unfold out4. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia. reflexivity. }
 pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
Local Open Scope nat_scope.
Theorem frozen_sweep5 q p I g :
 scales5 q p -> within5 q I -> Nfz p<=g ->
 StepOKC (waking q I) (fun r=>WOv (S p) *> [S0]^^g *> r)
    (length (fzBL p g)) (out4 q p (g-Nfz p) I).
Proof.
 intros H M D W G R l n r.
 destruct (wake5_guards _ _ _ H M) as (P & Q & A & B & C & E & _).
 destruct (counted_wake q p I (g-Nfz p) P Q A B C E W G R l n r)
   as (X & T & u & J & F & L).
 replace (Nfz p+(g-Nfz p)) with g in F,L by lia.
 destruct (behind5 q p I (g-Nfz p) H M X T J l u r) as (Y & V & m & U & K & Z0).
 exists Y,V,m. split;[exact U|]. split;[|lia].
 rewrite WOv_fzB by exact P. exact (evstep_trans _ _ _ _ F K).
Qed.
Theorem passB5 q p D B g l r :
 scales5 q p -> Nfz p<=g -> within5 q (value q D) ->
 ready q D B ->
 exists dst, point q D B l (WOv (S p) *> [S0]^^g *> r) -[tm]->* dst /\
 left4 q p D B g l r dst.
Proof.
 intros H G M (J & Z0 & C).
 assert (Q:10<=q) by (destruct H as [[? ?] ?];lia).
 destruct (expose q _ _ _ ltac:(lia) J) as (W & R & E & Eq).
 destruct (frozen_sweep5 q p _ g H M G _ _ R l (counter q D B) r) as (Y & V & m & T & Run & L).
 rewrite Nat2N.id in Run,L.
 unfold point. rewrite Eq. eexists. split;[exact Run|].
 exists Y,V,m. split;[exact T|]. split;[|reflexivity].
 change (clS (waking q (value q D)) W=cellsFN (evenF q) (atJ q D)) in E.
 unfold lin3e190_merge.mass in C. lia.
Qed.
Local Open Scope Z_scope.
Lemma ending_bounds5 q p I : scales5 q p -> within5 q I ->
 let e:=finalSize q p in
 12*Z.of_nat e<=ending4 q p I /\ ending4 q p I<=5*p4 e.
Proof.
 intros S5 M e. pose proof (proj1 S5) as S0a.
 destruct (train5_bounds q p I S5 M) as (_ & L & U).
 pose proof (scale_square (p+q) ltac:(destruct S0a;lia)).
 assert (E:p4 e=16*p4 (p+q)).
 { change (p4 (S (S (p+q)))=16*p4 (p+q)). rewrite !fourS. lia. }
 assert (T:Z.of_nat e=Z.of_nat (p+q)+2) by (unfold e,finalSize;lia).
 unfold ending4. nia.
Qed.
Lemma far5 q p I g :
 let e:=finalSize q p in let V:=ending4 q p I-Z.of_nat (g-Nfz p) in
 scales5 q p -> within5 q I -> 32*p4 e<=Z.of_nat g ->
 (Nfz p<=g /\ 12*e<=g-Nfz p)%nat /\ 16*p4 e<=gdead e V.
Proof.
 intros e V H5 M G. pose proof (proj1 H5) as H.
 pose proof (proj2 (ending_bounds5 _ _ _ H5 M)) as U. fold e in U.
 pose proof (rear_cost p (proj1 H)) as K.
 pose proof (compare_p4 (S (S p)) e ltac:(unfold e,finalSize;lia)) as B. rewrite !fourS in B.
 pose proof (p4_lin e ltac:(unfold e,finalSize;destruct H;lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp (e-1)) as P. replace (S (e-1)) with e in P by (unfold e,finalSize;lia).
 assert (Q:(5<=e)%nat) by (unfold e,finalSize;destruct H;lia).
 unfold gdead,V. rewrite fourS. lia.
Qed.
Local Open Scope nat_scope.
Lemma finish5 q p D B g l tail c :
 let e:=finalSize q p in let I:=value q D in
 scales5 q p -> within5 q I -> (32*p4 e<=Z.of_nat g)%Z ->
 left4 q p D B (Nfz p) l ([S0]^^(g-Nfz p) *> tail) c ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 c -[tm]->+ exit4 e l y b tail.
Proof.
 intros e I H5 M G (W & V & m & R & A & ->). pose proof (proj1 H5) as H.
 destruct (far5 _ _ _ _ H5 M G) as ((_ & Gap) & Paid).
 pose proof (proj1 (ending_bounds5 _ _ _ H5 M)) as F.
 fold e in Gap,Paid,F.
 set (x:=N.to_nat V+(g-Nfz p)).
 set (J:=(ending4 q p I-Z.of_nat (g-Nfz p))%Z).
 assert (Q:5<=e) by (unfold e,finalSize;destruct H;lia).
 assert (T:Rep (K1,[0],e,J) W (N.of_nat x)).
 { destruct R as (X & L & B0 & U).
   split;[exact X|]. split;[exact L|]. split;[reflexivity|].
   change (Eh [0%nat] W=(16*trainValue4 q p I+16-Z.of_nat (Nfz p-Nfz p)+Z.of_N V)%Z) in U.
   unfold J,x,ending4. lia. }
 pose proof (p4_lin e Q) as P. rewrite <-p4_eq in P.
 fold J in Paid.
 destruct (death_1 0 e J W (N.of_nat x) ltac:(lia) T
   ltac:(unfold J,x;lia) ltac:(unfold x;lia) ltac:(lia) l m tail) as (y & Run & Y).
 exists y,(Z.to_nat (gdead e J)).
 split.
 - change (m+cl K1 [0] W+N.to_nat V=B+length (fzBL p (Nfz p))) in A.
   unfold credit4. fold e I. unfold J,x in Y. rewrite fourS in Y |- *. lia.
 - split.
   + unfold rest4. fold e I J. lia.
   + rewrite Nat2N.id in Run. unfold x in Run. rewrite zsplit in Run.
     replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
Theorem throughB5 q p D B g l tail :
 let e:=finalSize q p in
 scales5 q p -> within5 q (value q D) -> ready q D B -> (32*p4 e<=Z.of_nat g)%Z ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 point q D B l (WOv (S p) *> [S0]^^g *> tail) -[tm]->+ exit4 e l y b tail.
Proof.
 intros e H M R G.
 pose proof (proj1 (proj1 (far5 _ _ _ g H M G))) as E.
 destruct (passB5 q p D B (Nfz p) l ([S0]^^(g-Nfz p) *> tail) H (le_n _) M R) as (c & A & Y).
 rewrite <-zsplit in A. replace (Nfz p+(g-Nfz p)) with g in A by lia.
 destruct (finish5 q p D B g l tail c H M G Y) as (y & b & Ly & U & Walk).
 exists y,b. split;[exact Ly|]. split;[exact U|]. exact (evstep_progress_trans _ _ _ _ A Walk).
Qed.
Theorem overflowB q p D B l :
 let e:=finalSize q p in
 scales5 q p -> within5 q (value q D) -> ready q D B ->
 exists y, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 forall b, point q D B l (WOv (S p) *> 0inf) -[tm]->+ exit4 e l y b 0inf.
Proof.
 intros e H M R.
 destruct (throughB5 q p D B (Z.to_nat (32*p4 e)) l 0inf H M R) as (y & b0 & Ly & _ & Run).
 { clear. unfold e. pose proof (four_pos (finalSize q p)). lia. }
 exists y. split;[exact Ly|]. intro b.
 rewrite lin3e44_reach.zeros_blank in Run.
 unfold exit4,lin3e197_span.behind in *. rewrite lin3e44_reach.zeros_blank in Run.
 rewrite lin3e44_reach.zeros_blank. exact Run.
Qed.
End lin3h23_wordb.

Module lin3h25_failb.
Import lin3e233_word lin3e107_cfold lin3e194_cut lin3e190_merge lin3e82_tok lin3m2_ahalf lin3e257_gate lin3b1_jump lin3s3_ret lin3e9_inv
 lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3e230_cost lin3r_rules lin3e221_loop
 lin3e223_place lin3e41_tow lin3e224_rear lin3e582_path lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret
 lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e233_middle lin3h05_origin lin3h07_young lin3h08_path lin3e233_pass lin3e233_train
 lin3e233_mark lin3e216_room lin3e213_train lin3h09_down lin3h09_side lin3e93_sweep lin3h10_exit lin3e247_paid lin3e247_value lin3e249_guard
 lin3e213_contact lin3h21_fail lin3h23_wordb lin3h23_blank lin3h09_frozen lin3e242_fall lin3e242_limit.
Definition hitB_any q p b v dst l Bs s m G :=
 let I:=atOdd q s G in let f:=3+z3 q p in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 lin3e233_middle.middle q I /\
 exists y X amount,
 Rep (lin3e233_word.firstOdd q I) X (N.of_nat h) /\
 amount=(B-(cellsFN F j+h))+clS (lin3e233_word.firstOdd q I) X+h+olen1 (lastObj p (paidG p))+(b-paidG p) /\
 Z.of_nat y=credit4 f v (debt5 q p I b) amount /\
 (p4 (finalSize f v)<=Z.of_nat y)%Z /\
 dst=exit4 (finalSize f v) (ls l (btoks Bs)) y 0 0inf.
Local Transparent after_any.
Theorem hit_tailB q p b v c l Bs s m G :
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> lin3m2_ahalf.WOv (S v) *> 0inf) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ hitB_any q p b v dst l Bs s m G.
Proof.
 intros A K T (M & _ & W & Z & u & X & RX & R & -> & Balance).
 destruct (contact5 q p _ b W Z u (ls l (btoks Bs)) (lin3m2_ahalf.WOv (S v) *> 0inf) A M T R) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 destruct (overflowB _ _ _ _ (ls l (btoks Bs)) K Band Ready) as (y & (Eq & Ge) & End).
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Step (End 0))|].
 split;[exact M|].
 exists y,X,(full KE [] W u (N.to_nat Z+(b-paidG p))).
 split;[exact RX|]. split.
 - unfold full. rewrite Nat.add_assoc. exact (f_equal (fun x=>x+(b-paidG p)) Balance).
 - split;[exact Eq|]. split;[exact Ge|]. reflexivity.
Qed.
Local Opaque after_any.
Fixpoint hittenB_any ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ hitB_any (S (Pnx P)) p b v0 dst l Bs u m (Z.to_N (thirdGap P gf))
    | _::_=>hittenB_any tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque hitB_any lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_hitB_any ds ss r s n l p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 crossed_any ds ss r s n l p (paidG p) ([S0]^^(b-paidG p) *> lin3m2_ahalf.WOv (S v) *> 0inf) c ->
 exists dst, c -[tm]->+ dst /\ hittenB_any ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H K B T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (hit_tailB (S (Pnx (dP d))) p b v c _ _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Theorem rows_tailB_any ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (lin3m2_ahalf.WOv (S v) *> 0inf)=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ hittenB_any ds ss r s n l p b v dst.
Proof.
 intros A K Band E T.
 pose proof (paidG_eq p) as U. pose proof (four_pos p) as P4.
 assert (Paid:paidG p<=b) by (clear - U P4 Band;lia).
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> lin3m2_ahalf.WOv (S v) *> 0inf)=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 destruct (rows_any ds ss r s n l Rt p (paidG p) _ c A (Z.eq_le_incl _ _ (eq_sym U)) E' T)
   as (mid & Run & Rows).
 destruct (rows_hitB_any ds ss r s n l p b v mid A K Band Rows) as (dst & Path & Sent).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|exact Sent].
Qed.
Local Transparent hitB_any.
Theorem restore_hitB ds ss r s n l p b v0 dst :
 let e:=finalSize (3+z3 (child_size ds) p) v0 in
 hittenB_any ds ss r s n l p b v0 dst ->
 exists y Bs, (p4 e<=Z.of_nat y)%Z /\ ge2 Bs /\
 dst=exit4 e (ls l (btoks Bs)) y 0 0inf /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 intro e. unfold e. clear e.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Mid & a0 & X0 & amount & RepX & Am & Ya & Ge & ->).
   exists a0,Bs. refine (conj Ge (conj Y (conj eq_refl _))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) T) as (a0 & Us & Low & Ge & Run & A).
   exists a0,(Us++Bs). split;[exact Low|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold exit4 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Local Opaque hitB_any.
Theorem exit_failB_plan n Fb R Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (lin3m2_ahalf.WOv (S v) *> 0inf)=den R 0inf ->
 shortPath d ds row t rr ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst u x, c -[tm]->+ dst /\ carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x /\
 hittenB_any (d::ds) (row::t) rr u x (freeLeftT n Fb Q) p b v dst.
Proof.
 intros ka rr f E Size K Band Tail H F.
 destruct (path_stopT n Fb R Q d ds row t c E H F) as (mid & Path & u & x & C & Stop).
 destruct (rows_tailB_any _ _ _ _ _ _ R p b v mid Size K Band Tail Stop) as (dst & Run & Fall).
 exists dst,u,x. exact (conj (progress_trans _ _ _ _ Path Run) (conj C Fall)).
Qed.
Theorem return_hitB n Fb Q ds ss rr u x p b v c :
 let ka:=level n in let e:=finalSize (3+z3 (child_size ds) p) v in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x ->
 hittenB_any ds ss rr u x (freeLeftT n Fb Q) p b v c ->
 exists y R dst, (p4 e<=Z.of_nat y)%Z /\
 mk6 *> lin3e197_span.behind e 0 0inf=den R 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb R (S Q) (zoneT ds (cleared ds ss rr (N.of_nat y)) []) dst.
Proof.
 intros ka e Young Room Carry Fall.
 destruct (restore_hitB _ _ _ _ _ _ _ _ _ _ Fall) as (y & Bs & Low & Ge & -> & Gap).
 fold e in Low |- *.
 destruct (store_death e 0 0inf fin_blank) as (R & U).
 exists y,R.
 assert (Y:3<=y).
 { assert (E1:1<=e) by (unfold e;unfold finalSize;exact (Nat.le_trans 1 2 _ (le_S _ _ (le_n 1)) (Nat.le_add_r 2 _))).
   pose proof (compare_p4 1 e E1) as U1.
   change (4<=p4 e)%Z in U1. pose proof (Z.le_trans _ _ _ U1 Low) as U2. clear - U2. lia. }
 specialize (Gap (y-2) R (upperP ka)). rewrite <-U in Gap.
 replace (y-2+2) with y in Gap by (clear - Y;lia).
 destruct (shift_tokenT n Fb Q u x Bs y (lin3e197_span.behind e 0 0inf) R _ Young Room Carry Ge Y Gap)
   as (dst & Path & Out).
 exists dst. exact (conj Low (conj U (conj Path Out))).
Qed.
Theorem exit_fail_B n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let e:=finalSize f v in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (lin3m2_ahalf.WOv (S v) *> 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists y dst, (p4 e<=Z.of_nat y)%Z /\ c -[tm]->+ dst /\
 forall g, irrFar n Fb true e g 0inf (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat y)) []) dst.
Proof.
 intros ka rr f e E Size K Band Young Room H (F & R & Far & Free).
 destruct (exit_failB_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (return_hitB n Fb Q _ _ _ u x p b v mid Young Room Carry Fall)
   as (y & R' & dst & Low & Keep & Move & A).
 exists y,dst.
 refine (conj Low (conj (progress_trans _ _ _ _ Path Move) _)).
 intro g. apply (irr_blank n Fb true e 0 g). refine (conj fin_blank _).
 exists R'. exact (conj Keep A).
Qed.
Lemma final_size f v : finalSize f v=2+v+f.
Proof. unfold finalSize. lia. Qed.
End lin3h25_failb.

Module lin3h25_all.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e582_path lin3e227_relay lin3e281_clear lin3e279_rows lin3e197_span lin3c3_marker
 lin3h05_origin lin3e233_train lin3e233_mark lin3h09_side lin3e93_sweep lin3e249_guard lin3h21_fail lin3h23_blank lin3h25_failb lin3h25_dead
 lin3f83_class lin3f07_parent.
Definition farBlank n Fb (death:bool) s Q z c := forall g, irrFar n Fb death s g 0inf Q z c.
Theorem exit_fail_all n Fb Q d ds row t c p b v r X kd hd bb st :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let e:=2+v+f in
 let zone:=fun a=>zoneT (d::ds) (cleared (d::ds) (row::t) rr a) [] in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 lin3e714_reserve.margin r X kd hd (S v) bb st -> kinds8 kd hd ->
 irrFar n Fb true (S (S p)) b (lin3f07_parent.endTail st) Q (zoneT (d::ds) (row::t) []) c ->
 (kd=KV /\ exists a dst, (2<=a)%N /\ c -[tm]->+ dst /\ farBlank n Fb false e (S Q) (zone a) dst) \/
 (kd=KE /\ exists y dst, (p4 e<=Z.of_nat y)%Z /\ c -[tm]->+ dst /\ farBlank n Fb true e (S Q) (zone (N.of_nat y)) dst) \/
 (kd=K1 /\ irrFar n Fb true (S (S p)) (S b) (mk6 *> lin3e197_span.behind (S v) 0 0inf) Q (zoneT (d::ds) (row::t) []) c).
Proof.
 intros ka rr f e zone E Size K Band Young Room H Mg Kn Far.
 assert (V1:2<=S v) by (destruct K as ((V10 & _) & _);lia).
 destruct (tail_table9 r X kd hd (S v) bb st 0 V1 Mg Kn) as [(-> & _ & Tl)|[(-> & _ & Tl)|(-> & _ & Tl)]];
  rewrite Tl in Far.
 - left. split;[reflexivity|].
   destruct (exit_fail_any n Fb Q d ds row t c p b v E Size K Band Young Room H Far) as (a & dst & Low & Run & A).
   exists a,dst. split;[exact Low|]. split;[exact Run|]. intro g.
   apply (irr_blank n Fb false e 0 g). exact A.
 - right. right. split;[reflexivity|]. exact (irr_dead _ _ _ _ _ _ _ _ _ Far).
 - right. left. split;[reflexivity|].
   destruct (exit_fail_B n Fb Q d ds row t c p b v E Size K Band Young Room H Far) as (y & dst & Low & Run & A).
   exists y,dst. split;[exact Low|]. split;[exact Run|]. exact A.
Qed.
End lin3h25_all.

Module lin3h61_kind.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e366_train lin3e227_relay lin3e281_clear lin3e20_zone lin3e279_rows lin3b2_rle
 lin3r_round lin3e13_turn lin3h05_origin lin3h07_young lin3e233_train lin3h07_free lin3e233_mark lin3e93_sweep lin3e52_even lin3h25_all lin3e583_pass
 lin3e582_path lin3e42_fast lin3e626_kind lin3e626_leaf lin3e626_direct lin3e620_light lin3e529_install lin3h07_all lin3h08_path lin3h09_side
 lin3e20_asc lin3e292_room.
Local Opaque cleared zoneT roomAtO.
Definition farK n Fb (s:suffixKind) p Q z c :=
 exists R, suffix s p=den R 0inf /\ freeAtT n Fb R Q z c.
Lemma near_kind n Fb s p Q h a p0 z b w c :
 lin3e368_origin.origin true<=Q -> roomAtO true n (Q+h-1) ->
 lin3e583_pass.routeActions (upperP (level n)) (atDateO true (level n)) Q h a p0 z b p0 w ->
 farK n Fb s p Q z c ->
 exists dst, c -[tm]->* dst /\ farK n Fb s p (Q+h) w dst.
Proof.
 intros O Room Route (R & Far & Free). rewrite <-free_true in Free.
 destruct (free_actionsO true n Fb R Q h a p0 z b w c O Room Route Free) as (dst & Run & A).
 exists dst. split;[exact Run|]. rewrite free_true in A. exists R. exact (conj Far A).
Qed.
Theorem exit_kind n Fb Q d ds row t c s p P :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=child_size (d::ds) in let rho:=bres (leafReading (d::ds) (row::t) rr) in
 dP d=upperP ka -> RegA P -> q=S (Pnx P) -> directGuard s p q ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 farK n Fb s p Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ payBand p q (N.to_nat (a-2)) /\ c -[tm]->+ dst /\
  farK n Fb (nextKind s rho) (nextSize s p q rho) (S Q)
    (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr q rho E Reg Child G Young Room H (R & Far & Free).
 destruct (path_stopT n Fb R Q d ds row t c E H Free) as (mid & Path & u & x & Carry & Stop).
 destruct (direct_closed s p _ _ _ _ _ _ _ _ G Far (lin3e620_light.short_light _ _ _ _ _ P Reg Child H) Stop)
   as (R' & R0 & Bs & b & a & Tail & Band & Low & Ge & Min & Run & Gap).
 exists a.
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 rewrite <-(cleared_runs _ _ _ _ _ (upperP ka)) in Gap.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S (N.to_nat (b-2)))) _ R' _
    Young Room Carry Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[exact Low|]. split;[exact Band|]. split.
 - refine (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run _)).
   unfold Walk. unfold lin3w_wipe.CHr in Move. rewrite left_true in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
 - exists R'. rewrite free_true in F. exact (conj Tail F).
Qed.
Lemma blank_plain n Fb p Q z c :
 farBlank n Fb false (S (S p)) Q z c -> farK n Fb PlainB p Q z c.
Proof.
 intro H. destruct (H 0) as (_ & R & Far & Free). exists R. split;[|exact Free].
 unfold farSide in Far. cbn [suffix]. rewrite <-Far.
 rewrite <-(lin3e77_real.WOv_fzB (S p) 0inf) by lia. reflexivity.
Qed.
Lemma blank_death n Fb p Q z c :
 farBlank n Fb true (S (S p)) Q z c -> farK n Fb DeathTrain p Q z c.
Proof.
 intro H. destruct (H 0) as (_ & R & Far & Free). exists R. exact (conj Far Free).
Qed.
Lemma free_violet n Fb p R Q z c :
 lin3e52_even.fzV (p+2) 0inf=den R 0inf -> freeAtT n Fb R Q z c -> farK n Fb FrozenV p Q z c.
Proof.
 intros Far Free. exists R. split;[|exact Free]. cbn [suffix].
 replace (S (S p)) with (p+2) by lia. exact Far.
Qed.
Lemma guard_three s p q e :
 22<=e -> e+6<=q -> q<=2*e-5 ->
 ((s=PlainB /\ p+2=e) \/ (s=DeathTrain /\ p+2=e) \/ (s=FrozenV /\ p=e)) ->
 directGuard s p q.
Proof.
 intros A B C [(-> & E)|[(-> & E)|(-> & E)]];cbn [directGuard];
  unfold separation,lin3e233_mark.scales3;lia.
Qed.
Lemma next_three s p q rho e :
 ((s=PlainB /\ p+2=e) \/ (s=DeathTrain /\ p+2=e) \/ (s=FrozenV /\ p=e)) ->
 let s':=nextKind s rho in let p':=nextSize s p q rho in
 (s=DeathTrain /\ s'=PlainB /\ p'+2=e+q+3) \/
 (s=PlainB /\ Nat.even rho=true /\ s'=DeathTrain /\ p'+2=e+q+1) \/
 (s=PlainB /\ Nat.even rho=false /\ s'=FrozenV /\ p'+2=e+q+3) \/
 (s=FrozenV /\ Nat.even rho=true /\ s'=PlainB /\ p'+2=e+q+3) \/
 (s=FrozenV /\ Nat.even rho=false /\ s'=DeathTrain /\ p'+2=e+q+3).
Proof.
 intros [(-> & E)|[(-> & E)|(-> & E)]];cbn [nextKind nextSize];
  unfold lin3e292_choose.sizeAt,lin3e292_choose.heightAt,lin3e292_choose.widthAt,lin3e292_end.extent,
    lin3e366_train.sizeD,lin3e233_train.z3;
  destruct (Nat.even rho);cbn [negb];intuition lia.
Qed.
End lin3h61_kind.

Module lin3h62_rows.
Import List Znumtheory Zpow_facts lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Opaque lin3e227_relay.balanceAt.
Definition kindCase (kd:lin3e93_sweep.kd) (sk:lin3e626_kind.suffixKind) (pk t e1:nat) :=
 (kd=KVk /\ sk=lin3e626_kind.PlainB /\ pk+2=e1 /\ pk<=t<=e1) \/
 (kd=KEk /\ sk=lin3e626_kind.DeathTrain /\ pk+2=e1 /\ t=e1) \/
 (kd=K1k /\ sk=lin3e626_kind.FrozenV /\ pk=e1 /\ t=e1+1).
End lin3h62_rows.

Module lin3h26_deadv.
Import lin3e107_cfold lin3e82_tok lin3e82_word lin3d25_train lin3e257_gate lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_trail
 lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3e230_cost lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e224_rear lin3e582_path
 lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3e197_span lin3b2_rle lin3c3_marker lin3r_round
 lin3e233_middle lin3e13_turn lin3e25_body lin3h05_origin lin3h07_young lin3h07_all lin3h08_path lin3e233_train lin3e233_mark lin3e213_train
 lin3h09_down lin3h09_side lin3e93_sweep lin3h10_exit lin3e247_value lin3e249_guard lin3e52_even lin3e51_wake lin3d27_death lin3h25_dead.
Lemma vend_even z V : bres V=2 -> (0<=V+2)%Z ->
 vend (KE,[],z,V) true 0=Some (KV,[],3+z,(64*V+80-Z.of_N 0)%Z).
Proof.
 intros B L.
 assert (E:(0<=?lval [] z V)%Z=true).
 { apply Z.leb_le. unfold lval. rewrite B. change (hv []) with 0%Z. lia. }
 unfold vend. cbv beta iota zeta. rewrite B,E. reflexivity.
Qed.
Definition sizeT q p v := 3+(S v+(3+z3 q p)).
Definition hitT_any q p (b:nat) v dst l Bs (s m G:N) :=
 exists w, dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT q p v) 0inf).
Theorem hit_tailT q p b v c l Bs s m G :
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ hitT_any q p b v dst l Bs s m G.
Proof.
 intros A K T H.
 destruct (cross_dead q p b v c l Bs s m G A K T H) as (B & last & Run & (R & U & X & n & L & E & M & ->)).
 set (f:=3+z3 q p) in *. set (V:=trainOut f (S v) (debt5 q p (atOdd q s G) b)) in *. clearbody V.
 pose proof (four_pos 0) as P0.
 assert (RX:Rep (KE,[],S v+f,V) X 2).
 { split;[intro F;rewrite F in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 pose proof (lin3e107_cfold.vendC_ok _ _ _ _ (vend_even (S v+f) V R ltac:(lia))) as St.
 destruct (lin3e136_fs.freeze_V_blank _ _ _ (3+(S v+f)) _ ltac:(lia) St ltac:(lia) X 2%N RX (ls l (btoks Bs)) [] n)
   as (Zc & Fr & Eq).
 destruct Zc as [|w];[exfalso;lia|].
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Run Fr)|]. exists w. reflexivity.
Qed.
Fixpoint hittenT_any ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ hitT_any (S (Pnx P)) p b v0 dst l Bs u m (Z.to_N (thirdGap P gf))
    | _::_=>hittenT_any tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque after_any hitT_any lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_hitT_any ds ss r s n l p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 crossed_any ds ss r s n l p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c ->
 exists dst, c -[tm]->+ dst /\ hittenT_any ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H K B T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (hit_tailT (S (Pnx (dP d))) p b v c _ _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Theorem rows_tailT_any ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf))=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ hittenT_any ds ss r s n l p b v dst.
Proof.
 intros A K Band E T.
 pose proof (paidG_eq p) as U. pose proof (four_pos p) as P4.
 assert (Paid:paidG p<=b) by (clear - U P4 Band;lia).
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf))=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 destruct (rows_any ds ss r s n l Rt p (paidG p) _ c A (Z.eq_le_incl _ _ (eq_sym U)) E' T)
   as (mid & Run & Rows).
 destruct (rows_hitT_any ds ss r s n l p b v mid A K Band Rows) as (dst & Path & Sent).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|exact Sent].
Qed.
Local Transparent hitT_any.
Theorem restore_hitT ds ss r s n l p b v0 dst :
 hittenT_any ds ss r s n l p b v0 dst ->
 exists w Bs, ge2 Bs /\
 dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT (child_size ds) p v0) 0inf) /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & w & ->).
   exists w,Bs. refine (conj Y (conj eq_refl _)).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) T) as (w & Us & Ge & Run & A).
   exists w,(Us++Bs).
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Local Opaque hitT_any.
Theorem exit_failT_plan n Fb R Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf))=den R 0inf ->
 shortPath d ds row t rr ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst u x, c -[tm]->+ dst /\ carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x /\
 hittenT_any (d::ds) (row::t) rr u x (freeLeftT n Fb Q) p b v dst.
Proof.
 intros ka rr f E Size K Band Tail H F.
 destruct (path_stopT n Fb R Q d ds row t c E H F) as (mid & Path & u & x & C & Stop).
 destruct (rows_tailT_any _ _ _ _ _ _ R p b v mid Size K Band Tail Stop) as (dst & Run & Fall).
 exists dst,u,x. exact (conj (progress_trans _ _ _ _ Path Run) (conj C Fall)).
Qed.
Theorem exit_fail_T n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf)) Q (zoneT (d::ds) (row::t) []) c ->
 exists w R dst, c -[tm]->+ dst /\
 lin3e52_even.fzV (sizeT (child_size (d::ds)) p v) 0inf=den R 0inf /\
 freeAtT n Fb R (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat (w+2))) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H (F & R & Far & Free).
 destruct (exit_failT_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (restore_hitT _ _ _ _ _ _ _ _ _ _ Fall) as (w & Bs & Ge & -> & Gap).
 set (q':=sizeT (child_size (d::ds)) p v) in *.
 assert (Z1:Fin (lin3e52_even.fzV q' 0inf)) by exact (lin3f07_parent.Fin_endTail (KV,[],q',0%Z)).
 destruct Z1 as (R' & U).
 exists w,R'.
 specialize (Gap w R' (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep w (lin3e52_even.fzV q' 0inf)) in Gap.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S w)) (lin3e52_even.fzV q' 0inf) R' _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A).
 exists last. rewrite left_true,free_true in *.
 exact (conj (progress_trans _ _ _ _ Path Move) (conj U A)).
Qed.
Theorem exit_fail_K1 n Fb Q d ds row t c p b v g :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat (S b)<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (rs [T1;T0] (lin3e197_span.behind (S v) g 0inf)) Q (zoneT (d::ds) (row::t) []) c ->
 exists w R dst, c -[tm]->+ dst /\
 lin3e52_even.fzV (sizeT (child_size (d::ds)) p v) 0inf=den R 0inf /\
 freeAtT n Fb R (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat (w+2))) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H Far.
 pose proof (irr_dead _ _ _ _ _ _ _ _ _ Far) as Far2.
 rewrite (death_dts (S v) g 0inf ltac:(destruct K as ((V10 & _) & _);lia)),lin3e44_reach.zeros_blank in Far2.
 exact (exit_fail_T n Fb Q d ds row t c p (S b) v E Size K Band Young Room H Far2).
Qed.
Lemma sizeT_eq q p v : sizeT q p v=(2+v+(3+z3 q p))+2.
Proof. unfold sizeT. lia. Qed.
End lin3h26_deadv.

Module lin3h26_three.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e582_path lin3e227_relay lin3e281_clear lin3e279_rows lin3b2_rle lin3h05_origin
 lin3h07_young lin3e233_train lin3e233_mark lin3h09_side lin3e93_sweep lin3e249_guard lin3e52_even lin3h23_blank lin3h25_all lin3h26_deadv
 lin3f83_class lin3f07_parent.
Theorem exit_fail_three n Fb Q d ds row t c p b v r X kd hd bb st :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let e:=2+v+f in
 let zone:=fun a=>zoneT (d::ds) (cleared (d::ds) (row::t) rr a) [] in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b /\ Z.of_nat b<p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 lin3e714_reserve.margin r X kd hd (S v) bb st -> kinds8 kd hd ->
 irrFar n Fb true (S (S p)) b (lin3f07_parent.endTail st) Q (zoneT (d::ds) (row::t) []) c ->
 (kd=KV /\ exists a dst, (2<=a)%N /\ c -[tm]->+ dst /\ farBlank n Fb false e (S Q) (zone a) dst) \/
 (kd=KE /\ exists y dst, (p4 e<=Z.of_nat y)%Z /\ c -[tm]->+ dst /\ farBlank n Fb true e (S Q) (zone (N.of_nat y)) dst) \/
 (kd=K1 /\ exists w R dst, c -[tm]->+ dst /\ lin3e52_even.fzV (e+2) 0inf=den R 0inf /\
   freeAtT n Fb R (S Q) (zone (N.of_nat (w+2))) dst).
Proof.
 intros ka rr f e zone E Size K Band Young Room H Mg Kn Far.
 assert (Band0:(2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z) by (clear - Band;lia).
 destruct (exit_fail_all n Fb Q d ds row t c p b v r X kd hd bb st E Size K Band0 Young Room H Mg Kn Far)
   as [A|[A|(-> & _)]];[left;exact A|right;left;exact A|].
 right. right. split;[reflexivity|].
 assert (V1:2<=S v) by (destruct K as ((V10 & _) & _);lia).
 destruct (tail_table9 r X K1 hd (S v) bb st 0 V1 Mg Kn) as [(D & _)|[(_ & _ & Tl)|(D & _)]];try discriminate.
 rewrite Tl in Far.
 destruct (exit_fail_K1 n Fb Q d ds row t c p b v 0 E Size K ltac:(clear - Band;lia) Young Room H Far)
   as (w & R & dst & Run & U & A).
 exists w,R,dst. split;[exact Run|]. split;[|exact A].
 rewrite <-U. unfold e,f. rewrite sizeT_eq. reflexivity.
Qed.
End lin3h26_three.

Module lin3z07_band.
Import lin3e214_end lin3b1_jump lin3e9_inv lin3e276_enter lin3e20_zone lin3r_round lin3t_round lin3e233_middle lin3e233_train lin3e233_mark
 lin3e216_room lin3e213_train lin3h09_down lin3e93_sweep lin3e247_paid lin3e247_value lin3e249_guard lin3e213_contact lin3h23_wordb lin3e242_fall
 lin3e242_limit lin3e42_fast lin3e229_hit lin3e230_cost lin3h25_failb lin3h12_token lin3e239_cells lin3e246_mass lin3e529_amount lin3e351_mass.
Local Transparent hitB_any.
Lemma mul16 (a b:Z) : (16<=a)%Z -> (0<b)%Z -> (16*b<=a*b)%Z.
Proof. intros A B. apply Z.mul_le_mono_nonneg_r;lia. Qed.
Lemma mul1 (a b:Z) : (0<a)%Z -> (0<b)%Z -> (a<=a*b)%Z.
Proof. intros A B. rewrite <-(Z.mul_1_r a) at 1. apply Z.mul_le_mono_nonneg_l;lia. Qed.
Lemma hitB_upper P x g gf p b v dst l Bs u m :
 let q:=S (Pnx P) in let e:=finalSize (3+z3 q p) v in
 RegA P -> (4*x<=4^Z.of_nat P)%Z -> (0<=hitValue P x (Z.of_N g))%Z -> (thirdGap P gf<=p4 q)%Z ->
 measured_child P x g u m ->
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 hitB_any q p b v dst l Bs u m (Z.to_N (thirdGap P gf)) ->
 exists y, (p4 e<=Z.of_nat y<=11*p4 e)%Z /\ dst=exit4 e (ls l (btoks Bs)) y 0 0inf.
Proof.
 intros q e R Xb Hit Gap Meas A K T (M & y & X & amount & RX & Am & Ya & Ge & ->).
 exists y. split;[|reflexivity]. split;[exact Ge|].
 pose proof (stop_cap _ _ _ _ _ _ R Xb Hit Meas Gap) as Cap. cbv zeta in Cap. fold q in Cap.
 destruct (stop_numbers P x g gf u m Meas) as [_ E]. fold q in E. rewrite <-E in Cap.
 pose proof (fits_stop (FO q t1) u (N.to_nat m) (N.to_nat (Z.to_N (thirdGap P gf))) (or_intror eq_refl) (proj1 Meas)) as Fit.
 cbv zeta in Fit.
 pose proof (object_bound q p _ X _ (paidG p) A RX) as Ob.
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 destruct (ending_bounds5 _ _ _ K Band) as (_ & En).
 pose proof (frozen_cells v ltac:(destruct K as ((V & _) & _);exact V)) as Fz.
 unfold credit4 in Ya. fold e in Ya,En |- *. unfold size5 in En.
 assert (E1:p4 e=(16*(p4 v*p4 (3+z3 q p)))%Z).
 { unfold e,finalSize. change (p4 (S (S (v+(3+z3 q p))))=16*(p4 v*p4 (3+z3 q p)))%Z. rewrite !fourS,p4plus. ring. }
 assert (E2:p4 (3+z3 q p)=(64*p4 (z3 q p))%Z).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p))%Z. rewrite !fourS. ring. }
 pose proof (compare_p4 q (z3 q p) ltac:(unfold z3;lia)) as C1.
 pose proof (four_pos q). pose proof (four_pos v). pose proof (four_pos (z3 q p)).
 assert (V1:(16<=p4 v)%Z). { pose proof (compare_p4 2 v ltac:(destruct K as ((V & _) & _);lia)) as C. exact C. }
 rewrite fourS in Ya. pose proof (paidG_eq p) as PG.
 assert (S1:(Z.of_nat amount<=4096*p4 q+64*p4 q+Z.of_nat b+Z.of_nat (paidG p))%Z) by lia.
 set (W:=(p4 v*p4 (z3 q p))%Z) in *.
 assert (W1:(16*p4 (z3 q p)<=W)%Z) by (unfold W;exact (mul16 _ _ V1 (four_pos _))).
 assert (W2:(p4 v<=W)%Z) by (unfold W;exact (mul1 _ _ (four_pos _) (four_pos _))).
 lia.
Qed.
End lin3z07_band.

Module lin3h29_band.
Import lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e280_gap lin3e20_asc lin3e223_place lin3e41_tow lin3e529_install lin3e281_clear
 lin3e20_zone lin3e279_rows lin3e9_ret lin3b2_rle lin3r_round lin3e233_train lin3e233_mark lin3e93_sweep lin3e249_guard lin3e242_fall lin3e242_limit
 lin3h25_failb lin3h12_token.
Local Opaque hitB_any lin3e246_phase.stoppedOdd lin3e276_trail.left_labels lin3e276_enter.measured_child lin3e230_cost.thirdGap.
Theorem restore_hitB2 ds : forall ss r s n l p b v0 dst,
 let e:=finalSize (3+z3 (child_size ds) p) v0 in
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v0 ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss r ->
 hittenB_any ds ss r s n l p b v0 dst ->
 exists y Bs, (p4 e<=Z.of_nat y<=11*p4 e)%Z /\ ge2 Bs /\
 dst=exit4 e (ls l (btoks Bs)) y 0 0inf /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 induction ds as [|d t IH];intros ss r s n l p b v0 dst e A K Bd Cap T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Hb). destruct Cap as (R0 & Xb & Hit & Gap).
   cbn [child_size] in *.
   destruct (lin3z07_band.hitB_upper _ _ _ _ p b v0 dst l Bs a m R0 Xb Hit Gap M A K Bd Hb) as (a0 & Band & ->).
   exists a0,Bs. refine (conj Band (conj Y (conj eq_refl _))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) p b v0 dst A K Bd Cap T) as (a0 & Us & Low & Ge & Run & A1).
   exists a0,(Us++Bs). split;[exact Low|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold exit4 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A1 v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
End lin3h29_band.

Module lin3h61_band.
Import lin3m2_ahalf lin3b1_jump lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_enter lin3e280_gap lin3e20_asc lin3r_rules
 lin3e221_loop lin3e223_place lin3e41_tow lin3e224_rear lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret
 lin3b2_rle lin3r_round lin3t_round lin3e233_middle lin3e13_turn lin3e234_fall lin3e25_body lin3h05_origin lin3h07_young lin3h07_all lin3h08_back
 lin3e233_train lin3e233_mark lin3e216_room lin3e213_train lin3h09_down lin3h09_side lin3e93_sweep lin3e247_paid lin3e247_value lin3e249_guard
 lin3e249_room lin3e52_even lin3e213_contact lin3e42_fast lin3e229_hit lin3e230_cost lin3e529_amount lin3h23_blank lin3h25_all lin3e582_path
 lin3h21_fail lin3e250_token lin3e275_amount lin3h12_token lin3e351_mass lin3e239_cells.
Definition bandV z (a:N) := (p4 z<=Z.of_N (a-2) /\ Z.of_N a<=64*p4 z)%Z.
Lemma hit_upper P x g gf p b v dst l Bs u m :
 let q:=S (Pnx P) in let f:=3+z3 q p in
 RegA P -> (4*x<=4^Z.of_nat P)%Z -> (0<=hitValue P x (Z.of_N g))%Z -> (thirdGap P gf<=p4 q)%Z ->
 measured_child P x g u m ->
 scales3 q p -> scales5 f v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 hit_any q p b v dst l Bs u m (Z.to_N (thirdGap P gf)) ->
 exists a, (2<=a)%N /\ bandV (v+f) a /\ dst=overflow3 l Bs (final5 (v+f)) a 0 0inf.
Proof.
 intros q f R Xb Hit Gap Meas A K T (M & a & X & amount & RX & Am & Ya & Ge & ->).
 exists a. split;[exact Ge|]. split;[|reflexivity].
 pose proof (stop_cap _ _ _ _ _ _ R Xb Hit Meas Gap) as Cap. cbv zeta in Cap. fold q in Cap.
 destruct (stop_numbers P x g gf u m Meas) as [_ E]. fold q in E. rewrite <-E in Cap.
 pose proof (fits_stop (FO q t1) u (N.to_nat m) (N.to_nat (Z.to_N (thirdGap P gf))) (or_intror eq_refl) (proj1 Meas)) as Fit.
 cbv zeta in Fit.
 pose proof (object_bound q p _ X _ (paidG p) A RX) as Ob.
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 change (size5 q p) with f in Band.
 assert (E2:p4 f=(64*p4 (z3 q p))%Z).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p))%Z. rewrite !fourS. ring. }
 pose proof (compare_p4 q (z3 q p) ltac:(unfold z3;lia)) as C1.
 pose proof (compare_p4 p (z3 q p) ltac:(unfold z3;lia)) as C2.
 pose proof (four_pos q). pose proof (four_pos (z3 q p)). pose proof (paidG_eq p) as PG.
 assert (S1:(Z.of_nat amount<=9000*p4 f)%Z) by lia.
 split.
 - exact (token5_large f v _ _ a K Band Ya).
 - exact (token5_upper f v _ _ a K Band S1 Ya).
Qed.
Local Opaque hit_any lin3e246_phase.stoppedOdd lin3e276_trail.left_labels measured_child thirdGap.
Theorem restore_hit2 ds : forall ss r s n l p b v0 dst,
 let f:=3+z3 (child_size ds) p in
 scales3 (child_size ds) p -> scales5 f v0 ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss r ->
 hitten_any ds ss r s n l p b v0 dst ->
 exists a Bs, (2<=a)%N /\ bandV (v0+f) a /\ ge2 Bs /\
 dst=overflow3 l Bs (final5 (v0+f)) a 0 0inf /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 induction ds as [|d t IH];intros ss r s n l p b v0 dst f A K Bd Cap T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f0 t].
 - destruct T as (-> & Hb). destruct Cap as (R0 & Xb & Hit & Gap).
   cbn [child_size] in *.
   destruct (hit_upper _ _ _ _ p b v0 dst l Bs a m R0 Xb Hit Gap M A K Bd Hb) as (a0 & Low & Band & ->).
   exists a0,Bs. refine (conj Low (conj Band (conj Y (conj eq_refl _)))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) p b v0 dst A K Bd Cap T) as (a0 & Us & Low & Band & Ge & Run & A1).
   exists a0,(Us++Bs). split;[exact Low|]. split;[exact Band|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold overflow3 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A1 v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f0::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Theorem return_hit2 n Fb Q ds ss rr u x p b v c :
 let ka:=level n in let f:=3+z3 (child_size ds) p in let f':=final5 (v+f) in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 scales3 (child_size ds) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss rr ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x ->
 hitten_any ds ss rr u x (freeLeftT n Fb Q) p b v c ->
 exists a R dst, (2<=a)%N /\ bandV (v+f) a /\
 lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf=den R 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb R (S Q) (zoneT ds (cleared ds ss rr a) []) dst.
Proof.
 intros ka f f' Young Room A K Bd Cap Carry Fall.
 destruct (restore_hit2 _ _ _ _ _ _ _ _ _ _ A K Bd Cap Fall) as (a & Bs & Low & Band & Ge & -> & Gap).
 fold f in Gap,Band |- *. fold f' in Gap |- *.
 assert (Z1:Fin (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf)).
 { apply Fin_app. apply Fin_pow. exact fin_blank. }
 destruct Z1 as (R & U).
 exists a,R.
 specialize (Gap (N.to_nat a-2) R (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat a-2) (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf)) in Gap.
 replace (N.of_nat (N.to_nat a-2+2)) with a in Gap by lia.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S (N.to_nat a-2))) (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf) R _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A0).
 exists last. rewrite over_frozen by exact Low. rewrite left_true,free_true in *.
 exact (conj Low (conj Band (conj U (conj Move A0)))).
Qed.
Theorem exit_fail_V2 n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b (fzV (S v) 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ bandV (v+f) a /\ c -[tm]->+ dst /\
 farBlank n Fb false (2+v+f) (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H Cap (F & R & Far & Free).
 destruct (exit_fail_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (return_hit2 n Fb Q _ _ _ u x p b v mid Young Room Size K Band Cap Carry Fall)
   as (a & R' & dst & Low & Bd & Keep & Move & A).
 exists a,dst.
 refine (conj Low (conj Bd (conj (progress_trans _ _ _ _ Path Move) _))).
 intro g. apply (irr_blank n Fb false (2+v+f) 0 g). refine (conj fin_blank _).
 exists R'. exact (conj Keep A).
Qed.
Lemma band_grid z (a:N) : bandV z a ->
 exists t, z<=t<=z+2 /\ (p4 t<=Z.of_N a<=11*p4 t)%Z.
Proof.
 intros (Lo & Hi). pose proof (four_pos z) as P.
 assert (E1:p4 (z+1)=(4*p4 z)%Z) by (replace (z+1) with (S z) by lia;apply fourS).
 assert (E2:p4 (z+2)=(16*p4 z)%Z) by (replace (z+2) with (S (S z)) by lia;rewrite !fourS;ring).
 destruct (Z_le_gt_dec (Z.of_N a) (4*p4 z)) as [A|A].
 - exists z. split;[lia|]. lia.
 - destruct (Z_le_gt_dec (Z.of_N a) (16*p4 z)) as [B|B].
   + exists (z+1). split;[lia|]. rewrite E1. lia.
   + exists (z+2). split;[lia|]. rewrite E2. lia.
Qed.
End lin3h61_band.
