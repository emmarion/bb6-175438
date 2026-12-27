(* 13 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e106_to_e194_cut e126_to_e402_gate e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e206_to_e742_upper e208_to_e371_end e213_to_e220_choice e222_to_e364_carry
 e224_to_e483_uniform e227_to_e610_mature e229_to_e233_mark e239_to_e506_start e26_to_e485_digits e272_to_e501_sheet e27_to_e28_merge e30_to_e40_chk
 e354_to_e490_anchor e35_to_e702_cancel e362_to_e363_upper e36_to_e78_old e475_to_e487_merge e480_to_e487_window e481_to_e597_fixed e488_link_to_link
 e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e370_initial.
Import List lin3e35_kap lin3e20_zone lin3e209_supply lin3e223_place lin3e366_join lin3e366_train lin3e233_train lin3e359_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma wideD ka : upperP ka+5<=depthD ka /\ depthD ka<=upperP ka+upperP ka.
Proof.
 unfold depthD,sizeD,z3. rewrite upperSize. unfold spanD,next_size,end_size,tsize,upperP,Pnx,PK. lia.
Qed.
End lin3e370_initial.

Module lin3e490_place.
Import lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3b1_jump lin3e35_cst lin3e17_law lin3c3_marker lin3e216_room lin3e213_train lin3e89_climb
 lin3e83_law lin3e92_inv lin3e9_unit lin3e9_inv lin3e212_merge lin3e486_cross lin3e20_zone lin3s3_ret lin3e12_place lin3e17_val lin3e486_land
 lin3e490_extra lin3e490_carry lin3e223_token lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma room_three ka i k :
 (6<=ka)%nat -> (10<=i<=2*ka)%nat -> 3*p4 (upperP ka)<=Z.of_nat (k+2) ->
 let w:=lowerGap ka i 1 (N.of_nat (k+2)) in
 (4096<=k)%nat /\ 2*p4 (upperP ka)<=Z.of_nat w /\
 Z.of_nat k-4=KR (PK ka)-4*remT ka i 3+
 (8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4)+Z.of_nat w.
Proof.
 intros K J Y w.
 destruct (proj2 (rem_amount3 ka i K ltac:(lia))) as (T & _).
 pose proof (compare_p4 (S (S (S (PK ka)))) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 rewrite !fourS in U. pose proof (lin3e17_law.LpN_Z (PK ka)) as L.
 rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as G.
 change (4096<=p4 (upperP ka)) in G.
 unfold w,lowerGap. change (2+1)%nat with 3%nat. rewrite KR_K by lia. lia.
Qed.
Definition three_paid ka j l w r :=
 walkS l (Z.to_N (tokJ ka j 3)::kept_at ka j) (N.of_nat (6*Lp (PK ka)+2))
   (trainS (PK ka) (N.of_nat w) r).
Theorem place_three ka i l k r :
 (6<=ka)%nat -> (8<=i)%nat -> (i+2<=2*ka)%nat ->
 3*p4 (upperP ka)<=Z.of_nat (k+2) ->
 let j:=(i+2)%nat in let w:=lowerGap ka j 1 (N.of_nat (k+2)) in
 2*p4 (upperP ka)<=Z.of_nat w /\
 after_train_in ka i l k r -[tm]->+ three_paid ka j l w (mk6 *> r).
Proof.
 intros K I J V j w.
 destruct (room_three ka j k K ltac:(unfold j;lia) V) as (B & W & Eq).
 split;[exact W|].
 destruct (cross_extra ka i l k r K I J B) as (A & S1 & E & D & Run).
 fold j in A,S1,E,D,Run. set (P:=PK ka) in *.
 set (s:=exS P (Z.to_N (remT ka j 3))) in *.
 set (n:=exN P (Z.to_N (remT ka j 3))) in *.
 fold w in Eq.
 assert (H:(1<=P)%nat) by (unfold P,PK;lia).
 assert (Pl:placeB P s (N.of_nat k-4) = Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. fold P. clear - B D Eq P j s w;lia. }
 pose proof (e12_placeB P s n _ _ (ls l (btoks (kept_at ka j))) (mk6 *> r) H Pl) as Q.
 rewrite dts_train in Q by exact H.
 eapply progress_trans;[exact Run|].
 pose proof (proj1 (rem_amount3 ka j K ltac:(unfold j;lia))) as M. fold P in M.
 unfold three_paid,walkS,trainS. fold P. rewrite Nat2N.id.
 change (btoks (Z.to_N (tokJ ka j 3)::kept_at ka j)) with
   ([2;N.to_nat (Z.to_N (tokJ ka j 3))]%nat++btoks (kept_at ka j)).
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka j 3))) with
   (6+3*N.to_nat s+N.to_nat n)%nat by (clear - A D E M P j n s;lia). exact Q.
Qed.
End lin3e490_place.

Module lin3e365_bound.
Import lin3e35_kap lin3e36_res lin3e17_law lin3e38_lvk lin3e208_value lin3e209_supply lin3e216_room lin3e213_train lin3e226_descent lin3e214_end
 lin3e20_zone lin3e361_end lin3e361_merge lin3e361_zero lin3e213_contact lin3e359_end lin3e360_pair lin3e360_head lin3e360_gap lin3e365_anchor
 lin3e222_guard lin3e222_child lin3e213_pair lin3e38_l1c lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma left_ceiling ka i c v :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> (c<=4)%nat ->
 leftE ka i c v<=Z.of_nat v.
Proof.
 intros H J C. pose proof (offset_upper ka i c H J C).
 pose proof (high_value ka i H J) as A. rewrite fourS in A.
 pose proof (four_pos (P0K ka)). pose proof (four_pos (S (baseE ka))).
 unfold leftE,exitCost. lia.
Qed.
Lemma available ka v : (3<=ka)%nat ->
 let q:=next_size (P0K ka) in let z:=sizeM ka in
 Z.of_nat v<=3*p4 (S q) -> Z.of_nat v<=p4 z*p4 z.
Proof.
 intros H q z V. rewrite <-p4plus.
 pose proof (compare_p4 (S (S q)) (z+z)
  ltac:(unfold q,z,sizeM,PEof,PK,next_size,end_size,tsize;lia)) as T.
 rewrite fourS in T. pose proof (four_pos (S q)). lia.
Qed.
End lin3e365_bound.

Module lin3e365_middle.
Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e38_lvk lin3e213_train lin3e214_end lin3e20_zone lin3r13_psi lin3e222_guard lin3e222_child
 lin3e222_values lin3e213_pair lin3e232_high lin3e233_middle lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem child_middle ka i j w s n G : (3<=ka)%nat ->
 childNumbers ka i j w s n ->
 0<childTest ka i j w -> 4*childTest ka i j w<=p4 (sizeM ka) ->
 Z.of_N G<=p4 (sizeM ka)*p4 (sizeM ka) ->
 let q:=above ka in
 Z.of_N G<psi (FO q tE) s /\ middle q (atOdd q s G).
Proof.
 intros K (_ & E & _) A B D q. set (p:=PK ka) in *.
 assert (R:(5<=p)%nat) by (unfold p,PK;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 unfold childTest in A,B. unfold sizeM in B.
 replace (PEof (PK ka)) with (2*S p+2)%nat in B by (unfold PEof,p;lia).
 pose proof (high_region p (psiIn ka i j-(Z.of_nat w-4)) R B) as T.
 pose proof (high_ceiling p (psiIn ka i j-(Z.of_nat w-4)) (Z.lt_le_incl _ _ A)) as U.
 unfold childPsi15,childWidth in E. fold p q in E. rewrite <-E in T,U.
 assert (Q:S (Pnx p)=q) by (unfold q,p;rewrite upperSize;reflexivity).
 rewrite Q in T,U.
 assert (M:p4 q=4*(p4 (sizeM ka)*p4 (sizeM ka))).
 { replace q with (S (sizeM ka+sizeM ka)) by (unfold q,above,childWidth,sizeM,PEof;lia).
   rewrite fourS,p4plus. reflexivity. }
 assert (L:(5<=q)%nat) by (unfold q,above,childWidth;lia).
 pose proof (lin3e38_lvk.p4_lin q L) as V. rewrite <-p4_eq in V.
 unfold middle,atOdd. rewrite fourS. clear - T U D M L V. lia.
Qed.
End lin3e365_middle.

Module lin3e365_odd.
Import List lin3e9_inv lin3e20_zone lin3e222_guard lin3e222_child lin3e222_values lin3e213_pair lin3e233_middle lin3e233_word lin3e232_odd
 lin3e230_enter lin3e223_place lin3e365_middle lin3d31_orbit lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3e190_merge lin3e194_cut lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition oddStop q s n G l r src :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in
 let j:=stopAt F U in let h:=remGap F U in let B:=mass F s (N.to_nat n) (N.to_nat G) in
 let I:=atOdd q s G in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q I /\
 exists W, Rep (firstOdd q I) W (N.of_nat h) /\
 src -[tm]->* cfgS (firstOdd q I) W l (B-(cellsFN F j+h)) ([S0]^^h *> r).
Theorem next_stop ka i j w s n g l Xs r : 3<=ka ->
 childNumbers ka i j w s n ->
 (0<childTest ka i j w /\ 4*childTest ka i j w<=p4 (sizeM ka))%Z ->
 let G:=N.of_nat (afterChild ka g) in
 (Z.of_N G<=p4 (sizeM ka)*p4 (sizeM ka))%Z ->
 oddStop (above ka) s n G (ls l (btoks Xs)) r (ascent ka l Xs s n g r).
Proof.
 intros H T (A & B) G D.
 destruct (child_middle ka i j w s n G H T A B D) as (L & M).
 destruct T as (S1 & _). unfold oddStop,ascent.
 rewrite upperSize in S1,L,M |- *.
 destruct (stop_odd (upperP ka) s n G S1 L) as (Hit & Path).
 split;[exact Hit|]. split;[exact M|].
 destruct (odd_word (S (upperP ka)) _ _ s G ltac:(unfold upperP,Pnx;lia) Hit M) as (W & Q & Eq).
 exists W. split;[exact Q|].
 rewrite <-Eq. specialize (Path (ls l (btoks Xs)) r).
 unfold upAt in Path. rewrite lin3d31_orbit.phiO_N in Path.
 unfold G in *. rewrite !Nat2N.id in Path |- *. exact Path.
Qed.
End lin3e365_odd.

Module lin3e489_prove.
Import List lin3e35_kap lin3e485_clock lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res lin3e488_link lin3e489_map lin3e489_test lin3e214_end
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma num_residue n :
 child_res (n+20) (S (n+25))=Z.of_N (number n).
Proof.
 pose proof (number_eq n) as V. apply (f_equal Z.of_N) in V.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in V.
 pose proof (radix_Z n). pose proof (number_bound n) as (L & U).
 assert (E:p4 (S (n+25))=4503599627370496*p4 n).
 { rewrite <-radix_Z,modulus_power. unfold modulus. rewrite N2Z.inj_mul,radix_Z. reflexivity. }
 assert (F:p4 (n+20)=1099511627776*p4 n).
 { rewrite p4plus. change (p4 20) with 1099511627776. ring. }
 assert (A:15*Z.of_N (number n)=34574126285075+11922112513600*p4 (n+20)+p4 (S (n+25))*(-2910672000)).
 { rewrite E,F. lia. }
 unfold child_res. rewrite <-(residue15 _ _ _ _ A). apply Z.mod_small.
 rewrite <-radix_Z,modulus_power. lia.
Qed.
Local Open Scope nat_scope.
Theorem all_tests ka : 6<=ka -> arith_test ka (ka+5)=true.
Proof.
 intro K. destruct (le_dec 20 ka) as [H|H];[|apply early_tests;lia].
 unfold arith_test. rewrite <-compact_size by exact K.
 set (n:=ka-20). assert (D:ka=n+20) by (unfold n;lia).
 replace (ka+5) with (n+25) by lia. replace (ka+4) with (n+24) by lia.
 rewrite D at 2. rewrite num_residue,N2Z.id. apply test_late.
 - unfold child_size,PK. pose proof (fits_digits ka K). lia.
 - apply (proj2 (min_width ka (n+24) ltac:(lia))). lia.
Qed.
Theorem child_window ka : 6<=ka -> 4100<=reserve10 ka ->
 (0<childTest ka 10 3 (reserve10 ka))%Z ->
 winC (child_size ka) (ka+4) (ka+5) 0
  (Z.to_N (childTest ka 10 3 (reserve10 ka)) mod 4^N.of_nat (S (ka+5)))=true.
Proof.
 intros K W H. rewrite (compact_window _ _ K (fits_digits ka K) W H).
 exact (all_tests ka K).
Qed.
End lin3e489_prove.

Module lin3e489_up.
Import lin3r_rules lin3e35_kap lin3m2_ahalf lin3e213_train lin3e361_train lin3e485_same lin3e485_clock lin3e220_merge lin3e213_pair lin3e487_bound
 lin3e489_prove lin3e364_carry lin3e222_child lin3e222_values lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem climb_fixed ka l Xs t r rho m :
 6<=ka -> 4100<=reserve10 ka -> paidM ka 10 3 rho m ->
 short_space (PK ka) (gap_at_six ka) ->
 (12*p4 (sizeM ka)<=Z.of_nat t)%Z ->
 let w:=reserve10 ka in
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t))%Z /\
 exists s u, childNumbers ka 10 3 w s u /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^t *> r) rho m -[tm]->+
 ascent ka l Xs s u t r.
Proof.
 intros K W P F T w. assert (H:3<=ka) by lia.
 pose proof (proj2 (falls_all ka K F)) as A.
 pose proof (test_bound ka K F) as C. pose proof (four_pos (sizeM ka)).
 destruct (gap_child ka (S (sizeM ka)) t H (le_n _) ltac:(rewrite fourS;lia)) as (L & _ & V).
 split;[exact V|].
 destruct (window_child ka 10 3 w rho m (ka+4) (ka+5) 0 H W P A
   ltac:(unfold w;lia) (child_window ka K W A)) as (ct & s & inc & Check & Y).
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W P Check Y).
 - exact (climb_child ka rho m w t l Xs r ct s inc Check L).
Qed.
End lin3e489_up.

Module lin3e490_max.
Import lin3e35_kap lin3e36_res lin3e17_law lin3e38_lvk lin3e213_train lin3e361_merge lin3e361_zero lin3e361_end lin3e485_same lin3e222_guard
 lin3e213_contact lin3e222_child lin3e365_bound lin3e38_l1c lin3e490_anchor lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma saved_ceiling ka v c b : (3<=ka)%nat -> (5<=i0K ka)%nat ->
 saved ka v c b -> let g:=gap_at_six ka in
 Z.of_nat (afterChild ka (remainE (PK ka) g b))<=Z.of_nat v.
Proof.
 intros H J (_ & C & E & P & Q & Z & L) g. fold g in P,Z,L.
 pose proof (left_ceiling ka 4 c v H J C).
 pose proof (exit_scale _ _ P) as ((M & U) & _).
 pose proof (base_range (sizeE (PK ka))).
 pose proof (four_pos (S (PK ka))).
 pose proof (ccU_K ka H) as D.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as A. rewrite <-p4_eq in A.
 pose proof (lin3e38_lvk.p4_lin (S (childWidth ka)) ltac:(unfold childWidth,PK;lia)) as F.
 rewrite <-p4_eq in F. unfold childWidth in A,F. unfold afterChild,remainE. lia.
Qed.
End lin3e490_max.

Module lin3e487_pair.
Import lin3r_rules lin3k_phi lin3e35_kap lin3b1_jump lin3e212_merge lin3e484_place lin3e486_front lin3e486_cross lin3e487_merge lin3e220_merge
 lin3e35_size.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem merge_pair ka i l w r :
 6<=ka -> 8<=i -> i+2<=2*ka -> 4100<=w ->
 exists rho m, paidM ka (i+2) 3 rho m /\
 pair_paid ka i (two_in ka i l) w r -[tm]->+
 mergedM ka l (kept_at ka (i+2)) w r rho m.
Proof.
 intros K I J W. set (P:=PK ka).
 assert (V:4096<=6*Lp P).
 { pose proof (hl_K ka ltac:(lia)) as T. fold P in T. rewrite LpN_eq in T. clear - P T;lia. }
 destruct (cross_two ka i l (6*Lp P) (trainS P (N.of_nat w) r) K I J V)
   as (B & S1 & E & D & Run).
 destruct (merge_all ka (i+2) l (kept_at ka (i+2)) w r _ _ K ltac:(clear - I J;lia) W B S1 E D)
   as (rho & m & A & Path).
 exists rho,m. split;[exact A|]. eapply progress_trans;[exact Run|].
 unfold crossed_at. fold P in Path |- *.
 replace (N.of_nat (6*Lp P)) with (6*LpN P)%N by (rewrite LpN_eq;lia). exact Path.
Qed.
End lin3e487_pair.

Module lin3e490_ten.
Import lin3r_rules lin3e16_res lin3e35_kap lin3e78_old lin3e137_cnt lin3m2_ahalf lin3e216_room lin3e361_train lin3e361_zero lin3e9_inv lin3e484_both
 lin3e212_merge lin3e360_open lin3e361_end lin3e362_room lin3e484_place lin3e362_count lin3e485_pair lin3e485_same lin3e485_clock lin3e486_front
 lin3e486_cross lin3e220_merge lin3e20_zone lin3e213_pair lin3e487_pair lin3e365_merge lin3e490_anchor lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem spend_saved m Fb R v h c b :
 let ka:=S m+2 in
 6<=ka -> saved ka v c b ->
 let g:=gap_at_six ka in
 4100<=reserve10 ka /\
 at_eight m Fb R b h -[tm]->+
 pair_paid ka 8 (from_index m Fb 10) (reserve10 ka) (frozen10 m R g b h).
Proof.
 intros ka K (_ & _ & _ & F & _ & E & _) g.
 fold g in F,E.
 destruct (counter_exact _ _ _ F E) as (Y & T).
 change (29*p4 (tailSize (PK ka))<=start_count ka)%Z in T.
 destruct (payment _ K T) as (P & W & G).
 split.
 { pose proof (compare_p4 6 (tailSize (PK ka)) ltac:(unfold tailSize;destruct F;lia)) as D.
   change (4096<=p4 (tailSize (PK ka)))%Z in D. lia. }
 pose proof (place_early ka 6 (from_index m Fb 10) _ _ (frozen10 m R g b h)
    ltac:(lia) (le_n 6) ltac:(lia) P W) as Run.
 assert (J:from_index m Fb 8=
    resN (from_index m Fb 10) [lin3e78_old.chk ka 8;lin3e78_old.chk ka 9]).
 { unfold from_index. replace (cntA m false-8) with (S (S (cntA m false-10)))
   by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia). reflexivity. }
 change (Z.of_nat (countE (PK ka) g b)=start_count ka) in Y.
 change (6+2) with 8 in Run. rewrite <-J,<-Y,Nat2Z.id in Run.
 rewrite (walkS_chr _ _ (N.of_nat (5+countE (PK ka) g b)) _ (3+countE (PK ka) g b)
   ltac:(rewrite Nat2N.id;(clear - g ka;lia))) in Run.
 change (btoks [Z.to_N (amount ka 6)]) with [2;N.to_nat (Z.to_N (amount ka 6))] in Run.
 replace (N.to_nat (Z.to_N (amount ka 6))) with (Z.to_nat (amount ka 6)) in Run by lia.
 exact Run.
Qed.
Theorem saved_merge m Fb R v h c b :
 let ka:=S m+2 in
 6<=ka -> saved ka v c b ->
 let g:=gap_at_six ka in let w:=reserve10 ka in
 4100<=w /\ exists rho u, paidM ka 10 3 rho u /\
 at_eight m Fb R b h -[tm]->+
 mergedM ka (from_index m Fb 12) (kept_at ka 10) w
    (WOv (sizeM ka) *> [S0]^^(remainE (PK ka) g b) *> suffix12 m R h) rho u.
Proof.
 intros ka K X g w.
 destruct (spend_saved m Fb R v h c b K X) as (W & Path).
 fold ka g w in Path.
 assert (J:from_index m Fb 10=two_in ka 8 (from_index m Fb 12)).
 { unfold from_index. replace (cntA m false-10) with (S (S (cntA m false-12)))
   by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);(clear - H K ka;lia)). reflexivity. }
 rewrite J in Path. split;[exact W|].
 destruct (merge_pair ka 8 (from_index m Fb 12) w (frozen10 m R g b h) K (le_n 8) ltac:(clear - K ka;lia) W)
   as (rho & u & T & Run).
 exists rho,u. split;[exact T|].
 assert (E:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia).
 rewrite <-E. eapply progress_trans;[exact Path|exact Run].
Qed.
End lin3e490_ten.

Module lin3e490_return.
Import lin3r_rules lin3r_round lin3e35_kap lin3e203_ret lin3e359_stack lin3e359_end lin3e361_train lin3e361_zero lin3e9_inv lin3e480_early
 lin3e360_open lin3e358_entry lin3e361_end lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e485_same lin3e485_clock lin3e486_cross
 lin3e20_zone lin3e213_pair lin3e487_bound lin3e365_merge lin3e222_child lin3e222_values lin3e489_up lin3e365_start lin3e365_bound lin3e365_odd
 lin3e358_four lin3e368_regular lin3e473_tower lin3e480_parent lin3e490_anchor lin3e490_max lin3e490_ten lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition saved_return m Fb R d src :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 let l:=from_index m Fb 12 in let g:=gap_at_six ka in let w:=reserve10 ka in
 exists v h c b, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ d-power q<=Z.of_nat h)%Z /\
 saved ka v c b /\
 let t:=remainE (PK ka) g b in let r:=suffix12 m R h in
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t)<=Z.of_nat v)%Z /\
 exists s n, childNumbers ka 10 3 w s n /\
 let dst:=ascent ka l (kept_at ka 10) s n t r in
 src -[tm]->+ dst /\
 oddStop (above ka) s n (N.of_nat (afterChild ka t)) (ls l (btoks (kept_at ka 10))) r dst.
Theorem return_stack m Fb R d src : 6<=S m+2 ->
 regular_stack m Fb R d src -> saved_return m Fb R d src.
Proof.
 intros K Start. set (ka:=S m+2) in *. assert (H:3<=ka) by lia.
 pose proof (proj1 (fits_open ka K)) as J.
 destruct (stack_budget m Fb R d src J Start) as (v & h & ((Lo & Hi) & Far) & Run).
 destruct (save_both m Fb R v h K Lo) as (c & b & X & Next).
 destruct (saved_merge m Fb R v h c b K X) as (W & rho & n & Paid & Step).
 fold ka in Lo,Hi,Far,X,W,Paid,Step.
 pose proof X as (_ & _ & _ & F & _ & _ & L).
 set (t:=remainE (PK ka) (gap_at_six ka) b) in *.
 assert (Y0:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia). rewrite Y0 in L.
 destruct (climb_fixed ka (from_index m Fb 12) (kept_at ka 10) t (suffix12 m R h) rho n K W Paid F L)
  as (G & s & z & Num & Up).
 pose proof (test_bound _ K F) as Limit.
 pose proof (proj2 (falls_all _ K F)) as Y.
 pose proof (saved_ceiling ka v c b H J X) as Room. fold t in Room.
 pose proof (available ka v H Hi) as U.
 exists v,h,c,b. split;[exact (conj (conj Lo Hi) Far)|]. split;[exact X|].
 split;[exact (conj G Room)|]. exists s,z. split;[exact Num|]. split.
 - eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Next|].
   eapply progress_trans;[exact Step|exact Up].
 - apply (next_stop _ _ _ _ _ _ _ _ _ _ H Num (conj Y Limit)).
   rewrite nat_N_Z. exact (Z.le_trans _ _ _ Room U).
Qed.
Theorem regular_odd n gd R e :
 6<=level n ->
 throughD (level n) (depthD (level n))+3<=e ->
 room_after n gd (3*p4 e)%Z ->
 saved_return (S n) (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros K M D. destruct (budget_start _ _ (proj1 (enough_depth _ _ M))) as (A & B).
 pose proof (parent_here n gd R _ A D) as U.
 pose proof (regular_four_more _ _ _ _ _ (le_n_S 0 n (Nat.le_0_l n)) U) as V.
 exact (return_stack (S n) _ _ _ _ K
    (regular_stack_law _ _ _ _ _ (le_n_S 0 n (Nat.le_0_l n)) B V)).
Qed.
End lin3e490_return.

Module lin3e491_bounds.
Import lin3r_rules lin3e35_kap lin3e203_ret lin3e209_supply lin3e216_room lin3e213_train lin3e361_zero lin3e359_end lin3e222_child lin3e222_guard
 lin3e366_drop lin3e366_join lin3e370_limit lin3e490_post lin3e490_return lin3e491_mass lin3e485_same lin3e485_clock lin3e487_bound lin3e480_prices
 lin3e134_tok lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition funded_saved m Fb R d src :=
 let ka:=S m+2 in let z:=depthD ka in
 exists y f, (p4 (S z)<=Z.of_nat y<=120*p4 z /\ d-power (next_size (P0K ka))-power z<=Z.of_nat f)%Z /\
 src -[tm]->+ post_saved m Fb R y f.
Theorem saved_bounds m Fb R d src :
 let ka:=S m+2 in
 6<=ka ->
 (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z ->
 saved_return m Fb R d src -> funded_saved m Fb R d src.
Proof.
 intros ka K6 Budget (v & h & c & b & ((_ & Hi) & Far) & X & (_ & Cap) & s & n & T & Run & Hit & M & W & Q & Path).
 assert (K:3<=ka) by (unfold ka;lia).
 fold ka in Hi,Far,X,T.
 pose proof X as (_ & _ & _ & Space & _).
 pose proof (falls_all ka K6 Space) as (Pos & _).
 pose proof (four_pos (PK ka)).
 pose proof (proj2 (early_price ka 10 3 K6 ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as A.
 fold ka in Cap.
 pose proof (compare_p4 (S (S (next_size (P0K ka)))) (above ka)
   ltac:(unfold above,childWidth,PK,next_size,end_size,tsize;lia)) as Scale.
 rewrite fourS in Scale. pose proof (four_pos (S (next_size (P0K ka)))).
 pose proof (ascent_band ka 10 (reserve10 ka) s n (N.of_nat (afterChild ka (remainE (PK ka) (gap_at_six ka) b)))
   K A ltac:(clear - Pos H;lia) T ltac:(clear - Scale Hi Cap H0;lia)) as Bound.
 destruct Hit as (_ & _ & Small & _).
 rewrite (shapeD m R h) in Path,Run.
 destruct (train_return (above ka) (spanD ka) _ W _ h (scalesD ka) M Q
   ltac:(clear - Budget Far;unfold depthD in Budget;lia)) as (((L & U) & E) & Step).
 match type of Path with _ -[_]->* cfgS _ _ ?l ?j _ =>
 destruct (Step l j R) as (y & (Y & Exact) & Move);
 pose proof (return_limit _ _ _ _ _ j (scalesD ka) M Q Small
   ltac:(eapply Z.le_trans;[|exact Bound];apply Nat2Z.inj_le;apply Nat.le_sub_l)) as Max end.
 rewrite (Nat2N.id (lin3e194_cut.remGap _ _)) in Exact.
 rewrite Nat2N.id in Move,Path. rewrite Nat2N.id in Move.
 match type of E with Z.of_nat ?f = _ => exists y,f end. split.
 - split;[split;[exact Y|clear - Max Exact;unfold depthD;unfold ka in *;rewrite Exact;exact Max]|]. unfold depthD. fold ka. clear - E Far U. unfold ka in *. lia.
 - eapply progress_evstep_trans;[exact Run|]. eapply evstep_trans;[exact Path|exact Move].
Qed.
End lin3e491_bounds.

Module lin3e491_fund.
Import lin3r_rules lin3e35_kap lin3e137_cnt lin3e35_cst lin3e17_law lin3c3_marker lin3e216_room lin3e213_train lin3e359_end lin3e92_inv lin3e92_crossz
 lin3e480_prices lin3e134_tok lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e486_front
 lin3e20_zone lin3e490_post lin3e490_return lin3e490_place lin3e223_token lin3e223_place lin3e203_ret lin3e473_tower lin3e491_bounds lin3e370_initial
 lin3e367_join lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma paid_range ka y z :
 (6<=ka)%nat -> (upperP ka+5<=z)%nat ->
 p4 (S z)<=Z.of_nat y<=120*p4 z ->
 let w:=lowerGap ka 12 1 (N.of_nat y) in 2*p4 z<=Z.of_nat w<=120*p4 z.
Proof.
 intros K H (L & U) w.
 pose proof (compare_p4 (upperP ka) z ltac:(lia)).
 pose proof (four_pos (upperP ka)). rewrite fourS in L.
 pose proof (early_price ka 12 3 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia)) as (C & _).
 pose proof (capK_big ka ltac:(lia)).
 destruct (remT_range ka ltac:(lia) 12 3 ltac:(lia) ltac:(unfold expOK;lia) C) as (G & _).
 pose proof (compare_p4 (S (S (S (PK ka)))) z ltac:(unfold upperP,Pnx in H;lia)) as A.
 rewrite !fourS in A. pose proof (lin3e17_law.LpN_Z (PK ka)) as T.
 rewrite <-p4_eq,fourS in T.
 pose proof (tok_div3 ka ltac:(lia) 12 3 ltac:(lia) ltac:(unfold expOK;lia)) as D.
 rewrite KR_K in D by lia.
 unfold w,lowerGap. change (2+1)%nat with 3%nat. lia.
Qed.
Local Open Scope nat_scope.
Definition funded14 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in
 exists f w, (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat w<=120*p4 z)%Z /\
 src -[tm]->+ three_paid ka 12 (from_index (S n) Fb 14) w (mk6 *> end_train z f R).
Theorem funded_open n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 funded14 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K M D.
 destruct (saved_bounds (S n) (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R)
   K (proj1 (enough_depth ka e M)) (regular_odd n gd R e K M D)) as (y & f & (B & F) & Run).
 fold ka in B,F.
 pose proof (paid_range ka y _ K (proj1 (wideD ka)) B) as Y.
 pose proof (return_room ka y (proj1 B)) as U.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
 change (4096<=p4 (upperP ka))%Z in O.
 set (k:=y-2). assert (A:y=k+2) by (unfold k;lia).
 exists f,(lowerGap ka 12 1 (N.of_nat y)). split;[exact (conj F Y)|].
 rewrite A in U,Run |- *.
 destruct (place_three ka 10 (from_index (S n) (Fb1R (S n)) 14) k (end_train (depthD ka) f R)
   K ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & Path).
 assert (J:from_index (S n) (Fb1R (S n)) 12=two_in ka 10 (from_index (S n) (Fb1R (S n)) 14)).
 { unfold from_index. replace (cntA (S n) false-12) with (S (S (cntA (S n) false-14)))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia). reflexivity. }
 unfold post_saved in Run. rewrite J in Run. eapply progress_trans;[exact Run|exact Path].
Qed.
End lin3e491_fund.
