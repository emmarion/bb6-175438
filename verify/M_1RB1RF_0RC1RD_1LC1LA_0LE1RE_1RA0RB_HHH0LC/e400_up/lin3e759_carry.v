From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e136_foldv lin3e20_zone lin3e221_loop lin3e223_place lin3e331_unit lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e437_six lin3e551_read lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e570_block lin3e570_row lin3e570_slots lin3e572_step lin3e584_plan lin3e584_row lin3e591_orbit lin3e594_prefix lin3e597_fund lin3e608_fold lin3e640_stop lin3e642_clock lin3e644_row lin3e648_initial lin3e648_rules lin3e648_wide lin3e653_find lin3e653_site lin3e653_start lin3e671_law lin3e702_case lin3e714_train lin3e715_saved lin3e719_back lin3e722_price lin3e725_prefix lin3e725_tag lin3e727_after lin3e727_six lin3e729_inner lin3e729_law lin3e729_outer lin3e729_row lin3e729_slots lin3e730_pass lin3e732_parent lin3e734_early lin3e734_first lin3e734_move lin3e734_pair lin3e734_prices lin3e734_room lin3e734_scale lin3e734_slots lin3e735_blank lin3e735_full lin3e735_only lin3e735_plain lin3e735_read lin3e735_third lin3e735_train lin3e736_bare lin3e736_fourth lin3e736_join lin3e736_profile lin3e737_ramp lin3e737_slots lin3e738_exact lin3e738_frame lin3e738_fund lin3e738_move lin3e758_meter lin3e93_sweep lin3e96_ind lin3e9_unit lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e42_fast lin3e96_ind lin3e107_cfold lin3e608_fold lin3e714_train lin3e136_foldv lin3e727_six lin3e38_lvl lin3e41_tow lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e725_tag lin3e734_scale lin3e734_pair lin3e734_prices lin3e732_parent lin3e729_slots lin3e734_slots lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e730_pass lin3e221_loop lin3e671_law lin3e702_case lin3e719_back lin3e727_after lin3e734_early lin3e734_move lin3e734_room lin3e729_outer lin3e729_law lin3e331_unit lin3e40_w4 lin3e566_law lin3e572_step lin3e594_prefix lin3e597_fund lin3e715_saved lin3e725_prefix lin3e729_row lin3e729_inner lin3e734_first lin3e735_plain lin3e735_train lin3e735_full lin3e735_only lin3e735_read lin3e653_site lin3e584_row lin3e735_third lin3e584_plan lin3e653_find lin3e648_initial lin3e648_wide lin3e648_rules lin3e644_row lin3e735_blank lin3e736_join lin3e736_bare lin3e591_orbit lin3e736_profile lin3e551_read lin3e737_slots lin3e737_ramp lin3e738_exact lin3e738_move lin3e640_stop lin3e736_fourth lin3e738_frame lin3e642_clock.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e93_sweep lin3e738_fund lin3e758_meter.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 profile amount rowPrice lin3e257_div.token rowFund vsweepV vmk vtrain.
Definition markedNext cap n b P q T c :=
 exists s W G t,leftover b P q s /\ Rep s W G /\ c=counted n s W G t (den T) /\ meter cap s W G t.
Theorem keep_sweep_return cap n d r u b q T c :
 let P:=dP d in let h:=localDate (thirdLength u) in
 9<=u -> u mod 4=0 -> (2<=dlam d)%Z -> RegA P -> P mod 4=0 -> paidWindow d r h ->
 upRoom b P q -> tracked cap n b false P q (oldSlots d r u T) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n (b+1) true (Pnx P) (overSlots P q) T dst.
Proof.
 intros P h L D Y R M Pay Room (s & W & G & t & H & A & -> & Meter).
 destruct (count_return d r u b q s L D Y R M Pay Room H) as (a & F & V).
 destruct (sweep_lawCV _ _ _ (V []) W G A (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & Rep0 & Path & Count).
 unfold counted. rewrite slots_den.
 eexists. split;[exact Path|]. exists a,W1,G1,t1. refine (conj F (conj Rep0 (conj eq_refl _))).
 exact (meter_sweep cap _ _ _ _ _ _ _ _ _ Meter A (V []) Count).
Qed.
Theorem keep_read_original cap n q C R c :
 let k:=level n in let P:=Pnx (upperP k) in
 7<=k -> C=rootDate k -> lowerBand k q -> wideRoom k q -> horizonX k mod 4=0 ->
 tracked cap (S n) 10 false P (afterTwo n q C) (rowBase k R) c ->
 exists dst,c -[tm]->* dst /\ tracked cap (S n) 11 true (Pnx P) (afterSlots n q C) R dst.
Proof.
 intros k P K E A H M V.
 pose proof (old_enough _ K) as L. pose proof (plain_second k K) as T.
 exact (keep_sweep_return cap (S n) (secondD k) (initialUpper k) (horizonX k) 10 (afterTwo n q C)
   R c ltac:(lia) M (proj1 (proj2 (proj1 (proj1 T))))
   (regA_PL k 2 ltac:(lia)) (proj1 (proj2 T)) (second_prices k K ltac:(lia) M)
   (slots_room n q C K E A H) V).
Qed.
Theorem keep_scan_marks cap n b f P q gs T c :
 (1<=b)%Z -> 128<=P -> 64<=q -> q+length gs<=lin3e714_train.limit P -> Forall (taggedGap P) gs ->
 tracked cap n b f P q (trailRuns gs T) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n b f P (q+length gs) T dst.
Proof.
 intros B L Q C X (s & W & G & t & H & A & -> & Meter).
 destruct (same_train b _ _ _ gs B L (activeK f) X q s Q C H) as (d & E & V).
 destruct (vtrainC_ok _ _ _ E _ _ A (Lpin n) t (den T 0inf)) as (W1 & G1 & t1 & F & Run & Count).
 rewrite <-lin3e331_unit.markers in Run. unfold counted. rewrite trailRuns_den.
 eexists. split;[exact Run|]. exists d,W1,G1,t1. refine (conj V (conj F (conj eq_refl _))).
 exact (meter_train cap _ _ _ _ _ _ _ _ _ Meter A E Count).
Qed.
Theorem keep_scan_unspent cap n b f d r u q T c :
 let P:=dP d in
 (1<=b)%Z -> 128<=P -> 64<=q -> q+u/2<=lin3e714_train.limit P ->
 plainRow d r -> 0<u -> (dM d<=AP P)%Z -> rowFund d r (u-1) ->
 tracked cap n b f P q (wrapRow d r u u T) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n b f P (q+u/2) (oldSlots d r u T) dst.
Proof.
 intros P B L Q U A H M F S0.
 destruct (original_prices _ _ _ A H M F) as [D Tags].
 unfold wrapRow in S0. rewrite Nat.sub_diag in S0.
 rewrite <-D. exact (keep_scan_marks cap _ _ _ _ _ _ _ _ B L Q ltac:(rewrite D;exact U) Tags S0).
Qed.
Theorem keep_sweep_lone_row cap n d r u b q T c :
 let P:=dP d in
 9<=u -> u mod 4=3 -> plainRow d r -> RegA P -> (4*dM d<=4^Z.of_nat P)%Z ->
 (forall i,i<u -> rowFund d r i) ->
 fullRoom b P (q+u/2) -> S (q+u/2)<=lin3e714_train.limit P -> 64<=q ->
 tracked cap n b true P q (wrapRow d r u u T) c ->
 exists dst,c -[tm]->* dst /\ markedNext cap n (b+1) (Pnx P) (beyondRow P u q) T dst.
Proof.
 intros P L D A R M F Room U Q Start.
 pose proof Room as ([B _] & Size & _).
 destruct (keep_scan_unspent cap n b true d r u q T c B Size Q (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) U) A ltac:(lia)
    (marker_room d R M) (F (u-1) ltac:(lia)) Start) as (mid & Run & s & W & G & t & H & Rep0 & Eq & Meter).
 assert (Five:fivePaid d r (localDate (thirdLength u))).
 { intros i I. assert (Z:i<u).
   { pose proof (third_tail u L). pose proof (Nat.div_mod u 4 ltac:(lia)).
     unfold thirdDate,localDate in *. lia. }
   destruct (price_bounds _ _ _ (F i Z)) as [Low High]. fold P in High.
   split;[exact Low|]. split;[fold P;lia|].
   exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)). }
 destruct (count_lone d r u b (q+u/2) s L D (proj1 (proj2 (proj1 (proj1 A))))
   R (proj1 (proj2 A)) Five Room U H) as (a & Good & V).
 destruct (sweep_lawCV _ _ _ (V []) W G Rep0 (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & Rep1 & Path & Count).
 unfold counted in Eq. rewrite slots_den in Eq. rewrite Eq in Run.
 eexists. split;[exact (evstep_trans _ _ _ _ Run Path)|].
 exists a,W1,G1,t1. refine (conj Good (conj Rep1 (conj eq_refl _))).
 exact (meter_sweep cap _ _ _ _ _ _ _ _ _ Meter Rep0 (V []) Count).
Qed.
Theorem keep_read_third cap k n q T c :
 let x:=horizonX k in let y:=horizonY k in let P:=thirdP k in
 7<=k -> y=thirdLength x -> 9<=y -> y mod 4=3 -> thirdRoom k q ->
 tracked cap n 11 true P q (thirdWrap k T) c ->
 exists dst,c -[tm]->* dst /\ markedNext cap n 12 (Pnx P) (beyondRow P y q) T dst.
Proof.
 intros x y P K E L D [Room [U Q]] H.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 change (tracked cap n 11 true P q (wrapRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k))
   y (thirdLength x) T) c) in H.
 rewrite <-E,(start_regular k x ltac:(lia) X) in H.
 refine (keep_sweep_lone_row cap n (d4K k 0 0 0) (thirdValue k 0) y 11 q T c L D
   (plain_third _ K) (regA_PL k 3 ltac:(lia)) _ _ Room U Q H).
 - change (4*M4K k<=4^Z.of_nat (PL k 3))%Z. unfold M4K. pose proof (Nat2Z.is_nonneg (PL k 3)). lia.
 - intros i I. exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) I).
Qed.
Lemma keep_from_base cap k n q w R c :
 let x:=horizonX k in let y:=horizonY k in let P:=Pnx (Pnx (upperP k)) in
 7<=k -> y=thirdLength x -> 9<=y -> y mod 4=3 -> thirdRoom k q ->
 tracked cap n 11 true P q (baseRear k w R) c ->
 exists dst,c -[tm]->* dst /\ markedNext cap n 12 (Pnx (thirdP k)) (beyondRow (thirdP k) y q) (fourthRear k w R) dst.
Proof.
 intros x y P K E L D H G. unfold baseRear in G.
 exact (keep_read_third cap k n q (fourthRear k w R) c K E L D H G).
Qed.
Theorem keep_bridge_marks cap n b P q gs T c :
 (1<=b)%Z -> 128<=P -> 64<=q -> q+length gs<=lin3e714_train.limit P ->
 0<length gs -> Forall (taggedGap P) gs ->
 markedNext cap n b P q (trailRuns gs T) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n b false P (q+length gs-1) T dst.
Proof.
 intros B L Q U N G (s & W & A & t & H & D & -> & Meter).
 destruct (bridge_train _ _ _ _ _ B L Q U N G H) as (d & E & V).
 destruct (vtrainC_ok _ _ _ E _ _ D (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & F & Run & Count).
 rewrite <-lin3e331_unit.markers in Run. unfold counted. rewrite trailRuns_den.
 eexists. split;[exact Run|]. exists d,W1,G1,t1. refine (conj V (conj F (conj eq_refl _))).
 exact (meter_train cap _ _ _ _ _ _ _ _ _ Meter D E Count).
Qed.
Theorem keep_empty_row cap n d r u b q T c :
 let P:=dP d in
 9<=u -> u mod 4=1 -> plainRow d r -> RegA P -> (4*dM d<=4^Z.of_nat P)%Z ->
 (forall i,i<u -> rowFund d r i) ->
 fullRoom b P (q+u/2-1) -> q+u/2<=lin3e714_train.limit P -> 64<=q ->
 markedNext cap n b P q (wrapRow d r u u T) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n (b+1) false (Pnx P) (q+u/2) T dst.
Proof.
 intros P L D A R M F Room U Q Start.
 pose proof Room as ([B _] & Size & _).
 destruct (original_prices _ _ u A ltac:(lia) (marker_room d R M) (F (u-1) ltac:(lia))) as [Len Tags].
 unfold wrapRow in Start. rewrite Nat.sub_diag in Start.
 assert (W:0<u/2) by (pose proof (Nat.div_mod u 2 ltac:(lia));pose proof (Nat.mod_upper_bound u 2 ltac:(lia));lia).
 destruct (keep_bridge_marks cap n b P q (passGaps d r u (u/2)) (oldSlots d r u T) c B Size Q
   ltac:(rewrite Len;exact U) ltac:(rewrite Len;exact W) Tags Start) as (mid & Run & V).
 rewrite Len,bare_slots in V by (exact (proj1 (proj2 (proj1 (proj1 A))))||assumption).
 destruct V as (s & W0 & G & t & H & Rep0 & Eq & Meter).
 assert (Pay:forall i,localDate (thirdLength u)<i<localDate (thirdLength u)+4 ->
   earlyPrice P (rowPrice d r i)).
 { intros i I. assert (Z:i<u).
   { pose proof (third_tail u L). unfold thirdDate,localDate in *. lia. }
   destruct (price_bounds _ _ _ (F i Z)) as [Low High].
   split;[exact Low|]. split;[fold P in M;lia|].
   exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)). }
 pose proof (gap_reserve d r (localDate (thirdLength u)) R (proj1 (proj2 A)) Pay) as Gap.
 destruct (pay_marker _ _ _ _ _ Room Gap H) as (a & E & Good).
 replace (S (q+u/2-1)) with (q+u/2) in Good by lia.
 destruct (vtrainC_ok [keptAt d r (localDate (thirdLength u))] s a ltac:(cbn [vtrain];rewrite E;reflexivity) W0 G Rep0 (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & Rep1 & Path & Count).
 rewrite <-lin3e331_unit.markers in Path. unfold counted in Eq. rewrite trailRuns_den in Eq. rewrite Eq in Run.
 eexists. split;[exact (evstep_trans _ _ _ _ Run Path)|].
 exists a,W1,G1,t1. refine (conj Good (conj Rep1 (conj eq_refl _))).
 exact (meter_train cap _ _ _ _ _ _ _ _ [keptAt d r (localDate (thirdLength u))] Meter Rep0 (ltac:(cbn [vtrain];rewrite E;reflexivity)) Count).
Qed.
Theorem keep_profile_empty cap n k z a r B u b q T c :
 let d:=profile k z in let P:=dP d in
 7<=k -> z<=k -> rowFacts k z r a B -> (z=0 -> B=adjustment z) ->
 9<=u -> u mod 4=1 -> limitAt d r u=u ->
 fullRoom b P (q+u/2-1) -> q+u/2<=lin3e714_train.limit P -> 64<=q ->
 markedNext cap n b P q (wrapRow d r u u T) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n (b+1) false (Pnx P) (q+u/2) T dst.
Proof.
 intros d P K Z0 F E L I Cut Room U Q H.
 destruct (profiles k z K Z0) as (D & R & _).
 refine (keep_empty_row cap n d r u b q T c L I (profile_plain _ _ _ _ _ K Z0 F E) R _ _ Room U Q H).
 - change (4*((4^Z.of_nat P-(12*Z.of_nat P+16))/4)<=4^Z.of_nat P)%Z.
   pose proof (Nat2Z.is_nonneg P). lia.
 - intros i J. apply (proj1 (proj2 (proj2 (profile_rules k z a r B 5 K Z0 F E)))).
   pose proof (limit_spec d r u) as A. rewrite Cut in A. exact (proj2 (proj2 A) i J).
Qed.
Theorem keep_to_child cap n k q w R c :
 let P:=Pnx (thirdP k) in let u:=fourthAge k in
 7<=k -> u=thirdLength (horizonY k) -> 9<=u -> u mod 4=1 -> childRoom k q ->
 markedNext cap n 12 P q (fourthRear k w R) c ->
 exists dst,c -[tm]->* dst /\
 tracked cap n 13 false (Pnx P) (q+u/2) (runsZ (Pnx P) w R) dst.
Proof.
 intros P u K Cut L I [Room [U Q]] H.
 change (markedNext cap n 12 P q
   (wrapRow (profile k 0) (amount k 0) u (thirdLength (horizonY k)) (runsZ (Pnx P) w R)) c) in H.
 rewrite <-Cut in H.
 assert (E:limitAt (profile k 0) (amount k 0) u=u).
 { rewrite Cut at 1. reflexivity. }
 exact (keep_profile_empty cap n k 0 _ _ _ u 12 q (runsZ (Pnx P) w R) c K (Nat.le_0_l _)
   (fourth_facts k (k-7) ltac:(lia)) (fun _=>eq_refl) L I E Room U Q H).
Qed.
Theorem keep_sweep_exact cap n d r b q w T c :
 let P:=dP d in
 exactTen d r 3 w -> RegA P -> P mod 4=0 -> paidWindow d r 3 ->
 stagedRoom b P q -> tracked cap n b false P q (slotRuns P (visible w) T) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n (b+1+1) true (Pnx P) (overSlots P q) T dst.
Proof.
 intros P Fields R M Pay Room (s & W & G & t & H & A & -> & Meter).
 destruct (staged_return d r 3 b q s eq_refl R M Pay Room H) as (a & F & V).
 destruct (sweep_lawCV _ _ _ (V []) W G A (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & Rep0 & Path & Count).
 unfold counted,P. rewrite exact_den. unfold exactTen in Fields. rewrite Fields.
 eexists. split;[exact Path|]. exists a,W1,G1,t1. refine (conj F (conj Rep0 (conj eq_refl _))).
 exact (meter_sweep cap _ _ _ _ _ _ _ _ _ Meter A (V []) Count).
Qed.
Theorem keep_scan_ten cap n d r b q w R c v :
 let P:=dP d in
 atTen d r 3 v w -> exactTen d r 3 w -> lastPrices d r 3 ->
 plainRow d r -> RegA P -> (4*dM d<=4^Z.of_nat P)%Z ->
 stagedRoom b P (q+5) -> 64<=q ->
 tracked cap n b false P q (runsZ P w R) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n (b+1+1) true (Pnx P) (overSlots P (q+5))
    (runsZ (Pnx P) (List.tl w) R) dst.
Proof.
 intros P (Pr & _) X [[F _] V] A G M Room Q Start.
 pose proof (proj2 (clock_keep d r 10 w R Pr)) as E. fold P in E. rewrite E in Start.
 destruct (original_prices d r 10 A ltac:(lia) (marker_room d G M) (V 9 ltac:(lia))) as [L T].
 change (10/2) with 5 in L.
 pose proof Room as ([B _] & Size & _ & U).
 destruct (keep_scan_marks cap n b false P q _ _ c B Size Q ltac:(rewrite L;lia) T Start)
    as (mid & Run & Ready).
 rewrite L in Ready.
 assert (Pay:paidWindow d r 3).
 { apply paid_window;[exact A|exact M|]. intros i I. destruct (lt_dec i 7);[apply F|apply V];lia. }
 destruct (keep_sweep_exact cap n d r b (q+5) w _ mid X G (proj1 (proj2 A)) Pay Room Ready) as (dst & Path & End).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Path) End).
Qed.
Theorem keep_saved_pass cap n k b q w R c :
 let P:=savedP k in
 7<=k -> preservedEdge k 0 w R -> childExact k w ->
 stagedRoom b P (q+5) -> 64<=q ->
 tracked cap n b false P q (runsZ P w R) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n (b+1+1) true (Pnx P) (overSlots P (q+5))
    (runsZ (Pnx P) (List.tl w) R) dst.
Proof.
 intros P K (s & p & rho & v & _ & _ & _ & A) X Room Q Start.
 refine (keep_scan_ten cap n (profile k 1) (amount k 1) b q w R c v A X
   (fifth_last k (k-7) ltac:(lia)) _ _ _ Room Q Start).
 - exact (profile_plain k 1 _ _ _ K ltac:(lia) (facts_first k (k-7) ltac:(lia)) (fun _=>eq_refl)).
 - exact (proj1 (proj2 (profiles k 1 K ltac:(lia)))).
 - change (4*((4^Z.of_nat P-(12*Z.of_nat P+16))/4)<=4^Z.of_nat P)%Z.
   pose proof (Nat2Z.is_nonneg P). lia.
Qed.
