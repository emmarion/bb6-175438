(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi e101_to_i18_meter e107_to_e472_return
 e111_conv_to_int e115_to_e211_gate e121_to_e202_path e122_to_i44_rear e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e618_low
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e22_to_e57_ev e235_to_x75_room e270_to_e615_leaf e311_to_e525_entry
 e318_to_i23_rows e326_to_e326_convert e331_to_e709_stage e37_to_e127_toti e445_to_i49_final e456_to_i05_res e478_to_e478_gen e478_to_f03_fits
 e488_to_e607_rise e494_to_h10_route e56_to_e84_odd e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range
 f10_to_f10_stage.
From L3 Require lin3e705_price.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e787_stop.
Import lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay lin3e699_guard lin3e699_bound lin3e699_space lin3e308_factor lin3e134_tok
 lin3e221_full lin3e221_blocks lin3e92_inv lin3e699_pin.
Local Open Scope Z_scope.
Local Opaque pK lastTurn measured.
Inductive stopKind := CrossOne | CrossTwo | MergeTwo | CrossThree | CrossFour | MergeFour.
Definition chooseStop k q :=
 let y:=measured k q in let a:=2^pK k in
 if a<=?5*y then CrossOne else
 if a<=?5*1021*y then CrossTwo else
 if a<=?160*1021*y then MergeTwo else
 if a<=?5*256*1021*y then CrossThree else
 if a<=?5*1021*256*1021*y then CrossFour else MergeFour.
Definition stopSpec k i t mode :=
 let one:=enables k i t in
 let two:=enables k (i+2) (S t) in
 let pay:=mergeOK k (i+2) (S t) in
 let three:=enables k (i+4) (S t) in
 let four:=enables k (i+6) (S (S t)) in
 match mode with
 | CrossOne=> ~one
 | CrossTwo=> one /\ ~two
 | MergeTwo=> one /\ two /\ ~pay
 | CrossThree=> one /\ pay /\ ~three
 | CrossFour=> one /\ pay /\ three /\ ~four
 | MergeFour=> fourthFailure k i t
 end.
Lemma crossing_amount k i t : (3<=k)%nat -> valOKh k i (2+t) ->
 (enables k i t <-> 5*amount k i t<2^pK k).
Proof.
 intros K V. unfold enables.
 rewrite (cross_Y k K i (2+t) ltac:(lia) (valOKh_exp k K _ _ V)).
 fold (amount k i t). pose proof (valOKh_valOK k K _ _ V). tauto.
Qed.
(* the kind of the stop, at any date q where the turn is refused *)
Theorem stop_at k q :
 (3<=k)%nat -> (lin3e502_date.first_date k<=q+2)%nat -> turnsOK k q=false ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) (chooseStop k q).
Proof.
 intros K L Bad.
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (B & C & D & _).
 assert (U:amount k i t=measured k q) by (apply meter_formula).
 assert (Bound:2^pK k<=160*1021*256*1021*measured k q).
 { unfold turnsOK in Bad. apply Z.ltb_ge in Bad. exact Bad. }
 unfold stopSpec,fourthFailure,chooseStop. cbv zeta.
 destruct (Z.leb_spec (2^pK k) (5*measured k q));[rewrite crossing_amount by (try lia;apply V;lia);lia|].
 destruct (Z.leb_spec (2^pK k) (5*1021*measured k q));[rewrite !crossing_amount by (try lia;apply V;(clear - i t;lia));(clear - B H H0 U i q t;lia)|].
 destruct (Z.leb_spec (2^pK k) (160*1021*measured k q)).
 { rewrite !crossing_amount,merge_amount by (try lia;apply V;lia). lia. }
 destruct (Z.leb_spec (2^pK k) (5*256*1021*measured k q)).
 { rewrite !crossing_amount,merge_amount by (try lia;apply V;lia). lia. }
 destruct (Z.leb_spec (2^pK k) (5*1021*256*1021*measured k q)).
 - rewrite !crossing_amount,merge_amount by (try lia;apply V;(clear - i t;lia)). lia.
 - unfold fourthFailure. rewrite !crossing_amount,!merge_amount by (try lia;apply V;(clear - i t;lia)). lia.
Qed.
Theorem stop_exact k q :
 (6<=k)%nat -> lastTurn k=q ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) (chooseStop k q).
Proof.
 intros K <-. destruct (turn_spec k K) as (L & Bad & _). pose proof (mature_room k K) as M.
 exact (stop_at k (lastTurn k) ltac:(lia) ltac:(lia) Bad).
Qed.
End lin3e787_stop.

Module lin3e20_den.
Import lin3b2_rle lin3d25_train.
Fixpoint trainRunsN (hs : list N) (Rr : list run) : list run :=
  match hs with [] => Rr | h :: hs' => (S1, 6%N) :: (S0, h) :: trainRunsN hs' Rr end.
Lemma trainRunsN_den hs Rr : den (trainRunsN hs Rr) 0inf = trainR (map N.to_nat hs) (den Rr 0inf).
Proof. induction hs as [|h hs IH]; [reflexivity|]. cbn [trainRunsN den map trainR]. rewrite IH. reflexivity. Qed.
End lin3e20_den.

Module lin3f01_enter.
Import lin3e221_loop lin3k_phi lin3b2_rle lin3e17_val lin3e221_blocks lin3e787_stop lin3b2_sim lin3d40_bridge lin3e20_den lin3e25_stop lin3b1_jump
 lin3e0_fastphi lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e212_merge lin3e213_pair lin3e221_place lin3e222_pair lin3e308_gate
 lin3e326_tokens lin3e326_convert lin3e368_origin lin3e36_res lin3e36_resK lin3e115_entry lin3e92_inv lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Definition trainRuns P (w:nat) (Rr:list run) : list run :=
 trainRunsN (dtsN P) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::Rr).
Lemma train_runs P w Rr :
 den (trainRuns P w Rr) 0inf=trainS P (N.of_nat w) (den Rr 0inf).
Proof.
 unfold trainRuns,trainS. rewrite trainRunsN_den,lin3b2_sim.den_app,den_Dd. reflexivity.
Qed.
Definition olderRuns ka (g:nat) (Rr:list run) : list run :=
 rle_cells (lin3s10_core.WOvC (sizeM ka))++(S0,N.of_nat g)::Rr.
Lemma older_runs ka g Rr :
 den (olderRuns ka g Rr) 0inf=olderGap ka g (den Rr 0inf).
Proof.
 unfold olderRuns,olderGap. rewrite WOvR_den. cbn [den]. rewrite Nat2N.id. reflexivity.
Qed.
Lemma cross_fail ka i t :
 3<=ka -> valOKh ka (i+2) (2+t) -> expOK i (2+t) -> ~enables ka (i+2) t ->
 (2^pK ka<=1280*Yq ka i (2+t))%Z.
Proof.
 intros K V E Bad.
 pose proof (proj2 (crossing_amount ka (i+2) t K V)) as H.
 unfold lin3e308_gate.amount in H.
 rewrite (lin3e134_tok.Yq_i2 ka K i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in H.
 destruct (Z_lt_le_dec (5*(256*Yq ka i (2+t))) (2^pK ka)) as [L|L];[exfalso;exact (Bad (H L))|lia].
Qed.
Definition trailIndex ka h := pairBase ka false h+2.
Lemma slot_index ka h :
 i0K ka+4<=firstIndex false h ->
 4<=trailIndex ka h /\ firstIndex false h=i0K ka+trailIndex ka h /\
 i4K ka (pairBase ka false h)=i0K ka+(trailIndex ka h-2) /\
 i0K ka+(trailIndex ka h-2)+2=firstIndex false h.
Proof. unfold trailIndex,pairBase,i4K. lia. Qed.
Theorem placed_trail n h t w l Rr c nn :
 let ka:=level n in let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex false h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n false h t (Placed w) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (6*Lp (PK ka)))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (6*Lp (PK ka))) [] (trainRuns (PK ka) w Rr)
   (restAt ka false (cntA (S n) false) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & _ & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_index ka h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[rewrite LpF_eq,LpN_eq;lia|].
 unfold walking. rewrite E,<-train_runs.
 replace (N.of_nat (6*Lp (PK ka)+2)) with (N.of_nat (6*Lp (PK ka))+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
Theorem returned_trail n h t m l Rr c nn :
 let ka:=level n in let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex false h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n false h t (Returned m) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (m+3))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (m+3)) [] Rr
   (restAt ka false (cntA (S n) false) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & M & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_index ka h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[exact (ample_trail _ _ K M)|].
 unfold walking. rewrite E.
 replace (N.of_nat (5+m)) with (N.of_nat (m+3)+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
End lin3f01_enter.

Module lin3h94_placed.
Import lin3r_rules lin3k_phi lin3b2_rle lin3e221_loop lin3b1_jump lin3e0_fastphi lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_place
 lin3e326_tokens lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e35_kap lin3f01_enter lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem placed_trailO o n h t w l Rr c nn :
 let ka:=level n in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h -> fitsK ka nn -> a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 lin3e368_origin.slot n o h t (Placed w) l (den Rr 0inf) c ->
 (L6K ka<=N.of_nat (6*Lp (PK ka)))%N /\
 lin3e108_l1s.TrL ka a t (N.of_nat (6*Lp (PK ka))) [] (trainRuns (PK ka) w Rr)
   (restAt ka o (cntA (S n) o) h l) c.
Proof.
 intros ka a i I F A T V (_ & _ & (Floor & _ & ->)).
 fold ka. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_indexO ka o h I) as (A4 & _ & E & _). fold a in A4,E. fold i in E.
 split;[rewrite LpF_eq,LpN_eq;lia|].
 unfold walking. rewrite E,<-train_runs.
 replace (N.of_nat (6*Lp (PK ka)+2)) with (N.of_nat (6*Lp (PK ka))+2)%N by lia.
 apply (truncated_walk ka nn a t _ _ _ K F (conj A4 A) T V).
 fold i. rewrite <-E. apply (proj2 Floor). lia.
Qed.
End lin3h94_placed.

Module lin3h94_fold.
Import lin3e221_loop lin3e36_res lin3e92_inv lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e478_moves lin3e96_ind lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition finalPlanO o n h := plan (level n) (tailOffsetO o (S n)) (turnsLeftO o (S n) h-1).
Definition rearRunsO o n h a t g R :=
 let k:=level n in let i:=i0K k+(a-2) in
 runsL k (trlO k i t g [] (finalPlanO o n h)) R.
Lemma stack_eqO o m :
 cntA m o+origin o=i0K (S m+2)+nnL m+1.
Proof.
 pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
 unfold nnL,cntA,i0K. unfold kL in *. destruct o;cbn [origin];destruct (Nat.even m);lia.
Qed.
Lemma terminal_indexO o n h a :
 let m:=S n in let k:=level n in
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> leftCountO o m=1 ->
 a+2*turnsLeftO o m h=nnL m.
Proof.
 intros m k H C One. destruct (turns_specO o m h C) as (_ & T).
 pose proof (stack_eqO o m) as Z. change (cntA m o+origin o=i0K k+nnL m+1) in Z.
 unfold firstIndex in *. lia.
Qed.
Lemma final_expO o m :
 let k:=S m+2 in
 Nat.even m=true -> leftCountO o m=1 ->
 expOK (i0K k+(nnL m-2)) (tailSeedO o m+1+1).
Proof.
 intros k E One. pose proof (kL_ge m).
 pose proof (Nat.Div0.mul_div_le k 2).
 unfold tailSeedO. rewrite E,One.
 unfold expOK,nnL,k,i0K in *. rewrite E.
 unfold kL in *. lia.
Qed.
Lemma left_line m : Nat.even m=true -> Nat.even (kL m)=true -> leftCountO true m=1.
Proof.
 intros E K. unfold leftCountO,cntA. rewrite E.
 destruct (Nat.even (kL m-1)) eqn:D;[|reflexivity]. exfalso.
 apply Nat.even_spec in D. destruct D as [x Dx]. apply Nat.even_spec in K. destruct K as [y Ky].
 pose proof (kL_ge m). lia.
Qed.
End lin3h94_fold.

Module lin3h96_stop.
(* A stop that adds c pairs of blocks to the pile of date Q: where the trail behind it begins, and its series.
   All series of stops (c = 0 to 4) are cases of these theorems. *)
(* where the trail begins, for any trail length t that the added pairs allow *)
Import Individual62 lin3e221_loop lin3e227_relay lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_full lin3e308_gate lin3e368_origin lin3e36_res
 lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3e478_seed lin3f01_tight lin3e478_ratio lin3e705_price lin3f11_walk lin3f11_trail
 lin3h94_tail lin3h94_fold lin3h05_origin.
Local Open Scope nat_scope.
Lemma stop_index o n Q c h t :
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> h=pairsO o Q+c -> t<=d+c -> t<=d+2 ->
 3<=ka /\ 4<=a /\ firstIndex o h=i0K ka+a /\ i+2=j+2*c /\ 2*t<=firstIndex o h+2 /\ largeExp ka j d /\ expOK i (2+t).
Proof.
 intros ka j d a i L E T1 T2. assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 apply correct_dateO in L. pose proof (Nat.Div0.mul_div_le ka 2) as H.
 subst i a h j d. unfold largeExp,expOK,trailIndexO,pairBase,firstIndex,pairsO,nextEight,indexO,i0K,twoExtra,countO in *.
 clearbody ka. revert K L T1 T2 Og H. generalize (origin o). clear. intros. repeat split;clear - K L H Og T1;lia.
Qed.
(* the schedule of the turns that are left, and where the last turn ends *)
Lemma stop_turns o n h :
 let ka:=level n in let m:=S n in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA m o ->
 exists v,u=S v /\ 1<=tailSeedO o m<8 /\ bracket (cqK ka) (start_at ka (tailOffsetO o m)) (tailSeedO o m) /\
  (start_at ka (tailOffsetO o m)+8*Z.of_nat (S v)=pK ka+6-4*Z.of_nat i)%Z /\ 2*h+2*u<=cntA m o.
Proof.
 intros ka m a u i A4 X N. assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 pose proof (align_lastO o m i u ltac:(unfold firstIndex in X;unfold i;clearbody a u;lia)) as H.
 destruct (seed_casesO o m) as (B & D). cbv zeta in H. rewrite M in H,D.
 exists (u-1). replace (S (u-1)) with u by lia.
 refine (conj eq_refl (conj B (conj D (conj H _)))). lia.
Qed.
(* a contact that does not pay for a merge leaves 2^p<=160*Y *)
Lemma stop_price ka i t : 3<=ka -> valOKh ka i (2+t) -> ~mergeOK ka i t -> (0<2^pK ka<=160*Yq ka i (2+t))%Z.
Proof.
 intros K V No. split;[apply Z.pow_pos_nonneg;unfold pK;lia|].
 apply Z.nlt_ge. intro Lt. exact (No (proj2 (merge_amount ka i t K V) Lt)).
Qed.
(* then the first count of the schedule fits below the trail *)
Lemma stop_fits o n h t :
 let ka:=level n in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o -> 1<=t -> expOK i (2+t) -> (2^pK ka<=160*Yq ka i (2+t))%Z ->
 headFitsO o n h t.
Proof.
 intros ka a i A4 X N T Ex P. destruct (stop_turns o n h A4 X N) as (v & U & B & D & H & _).
 unfold headFitsO. rewrite U. replace (S v-1) with v by lia. apply slack_room. unfold firstCount.
 exact (count_room ka i t _ _ v B D T Ex H P).
Qed.
(* the series, once 2^p<=1280*Y and the token before it is full *)
Theorem stop_series o n h t g :
 let ka:=level n in let m:=S n in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA m o -> 1<=t -> expOK i (2+t) ->
 (2^pK ka<=1280*Yq ka i (2+t))%Z -> (4*2^pK ka<=3840*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka i (t+1))%Z -> (L6K ka<=g)%N ->
 seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\ 1<=u /\ (2*t<=firstIndex o h+2 -> 2*t+2*u<=cntA m o+2).
Proof.
 intros ka m a u i A4 X N T Ex Price Full C Pay. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (stop_turns o n h A4 X N) as (v & U & B & D & H & Le). fold ka m a u i in U,B,D,H,Le.
 split;[|split;[lia|unfold firstIndex;destruct o;cbn [origin];lia]].
 unfold finalPlanO. fold m ka u. rewrite U. replace (S v-1) with v by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H Price) as Ct.
 apply (plan_seriesW ka _ _ v i t g K B D Ct);[|exact H|unfold expOK in *;lia|exact Pay|exact C].
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) t) as [Lt|Lt];[left;exact Lt|right].
 destruct (all_schedules ka (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & (Hx & _) & _).
 apply tag_full;[exact Hx|]. replace (_+1) with t by (unfold firstCount in *;lia).
 exact (price_full ka i t (start_at ka (tailOffsetO o m)+8*Z.of_nat v) Ex ltac:(lia) Hx Full).
Qed.
End lin3h96_stop.

Module lin3v04_band.
Import lin3e92_crossz lin3e134_tok lin3e35_kap lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_guard
 lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin lin3e701_range lin3e787_stop.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Yq lastTurn.
Lemma deficit_Y ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 exists z, Yq ka i j=5*z+2 /\ 0<=z /\
 let a:=2^pK ka in let Y:=5*z+2 in
 3*deficit ka i j=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*uK ka-4*z-60 /\
 4^Z.of_nat (PK ka)=16*(a*a*a*a).
Proof.
 intros K J E. destruct (Yq_form ka i j J E) as (z & Z0 & U).
 exists z. split; [exact Z0|]. split; [exact U|]. split; [|exact (lin3e134_tok.Price.width ka)].
 pose proof (lin3e134_tok.Price.amount_exact ka i j K J E) as Eq.
 rewrite Z0 in Eq. unfold lin3e134_tok.Price.charge15 in Eq. ring_simplify in Eq. lia.
Qed.
Local Opaque pK.
Definition fullBand k q :=
 let x:=1021*measured k q in 75*x<11*2^pK k /\ 2^pK k<=160*x.
Lemma full_stop k q : fullBand k q -> chooseStop k q=MergeTwo.
Proof.
 unfold fullBand,chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 destruct (Z.leb_spec (2^pK k) (160*1021*measured k q));[reflexivity|lia].
Qed.
Lemma pair_two_at k q : (3<=k)%nat -> (lin3e502_date.first_date k<=q)%nat ->
 let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 expOK (j+2) (2+S d) /\ Yq k (j+2) (2+S d)=1021*measured k q.
Proof.
 intros K F j d.
 set (i:=(20+8*(q+2))%nat).
 assert (A:largeExp k i d) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 assert (Ej:(j+2=i+2)%nat) by (unfold j,i,firstIndex,origin;lia).
 rewrite Ej.
 pose proof (V (i+2)%nat (S d) ltac:(lia)) as G.
 split;[exact (valOKh_exp k K _ _ G)|].
 destruct (four_amounts k i d K A) as (D & _).
 fold (amount k (i+2) (S d)). rewrite D.
 assert (U:amount k i d=measured k q) by apply meter_formula.
 rewrite U. reflexivity.
Qed.
Lemma pair_two_price k : (6<=k)%nat ->
 let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 expOK (j+2) (2+S d) /\ Yq k (j+2) (2+S d)=1021*measured k q.
Proof.
 intros K q. pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K). exact (pair_two_at k q ltac:(lia) ltac:(unfold q;lia)).
Qed.
Theorem full_deficit k : (6<=k)%nat ->
 let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 fullBand k q -> 15*deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k).
Proof.
 intros K q j d [Lo _]. destruct (pair_two_price k K) as [E Y]. fold q j d in E,Y.
 apply (proj2 (lin3e134_tok.Price.full_or_short k (j+2) (2+S d) ltac:(lia) ltac:(lia) E)).
 rewrite Y. exact Lo.
Qed.
End lin3v04_band.

Module lin3i39_tail.
Import lin3e526_path lin3r_rules lin3b2_rle lin3e9_ret lin3e20_asc lin3e20_zone lin3e672_lean lin3h05_origin lin3e223_cycle lin3e369_relay lin3e221_loop
 lin3e223_place lin3e224_rear lin3e227_relay lin3e36_res.
Local Open Scope nat_scope.
Local Opaque upperP freeAtO.
Definition beforeShiftO (o:bool) n Fb Q (out:side) c :=
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 gates ka b u /\
 exists s x Bs a R,carryData ka b u s x /\ ge2 Bs /\ (2<=a)%N /\
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den R 0inf)=[S0]^^(N.to_nat (bigToken s x-2)) *> out /\
 c=Walk (freeLeftO o n Fb Q) Bs a R.
Theorem shift_first o n Fb R Q z c T post :
 let k:=level n in
 first_dateO o k<=Q ->
 freeAtO o n Fb R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ beforeShiftO o n Fb Q (denZ (upperP k) post T) dst.
Proof.
 intros k L H W.
 pose proof H as A0. rewrite (free_mature o n Fb R Q z c L) in A0. unfold matureO,RelayAt in A0.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A0))))) as Next. clear A0.
 replace (nextEight (indexO o Q)) with (indexO o Q+8) in Next by (unfold nextEight;lia).
 replace (twoExtra (countO o Q)) with (S (S (countO o Q))) in Next by (unfold twoExtra;lia).
 destruct (open_upO _ _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W (lin3e526_path.freeLeftO o n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 eexists. split;[exact Run|]. split;[exact Next|].
 exists s,x,Bs,b,R0. exact (conj C (conj Ge (conj B (conj Gap eq_refl)))).
Qed.
End lin3i39_tail.

Module lin3h94_lead.
Import lin3e35_kap lin3e83_law lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e707_token lin3e36_res lin3e96_ind lin3e137_cnt lin3e478_seed lin3e130_ind
 lin3e707_train lin3e707_lead lin3e93_sweep lin3e707_start lin3h94_tail lin3h94_fold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma terminal_capO o m :
 let k:=S m+2 in let i:=i0K k+(nnL m-2) in
 Nat.even m=true -> leftCountO o m=1 ->
 expOK i 4 /\ (capK k<=tokJ k i 4)%Z.
Proof.
 intros k i E L. pose proof (final_expO o m E L) as D. cbv zeta in D.
 unfold tailSeedO in D. rewrite E,L in D.
 change (expOK i 4) in D. split;[assumption|].
 destruct (seed_casesO o m) as (_ & T).
 unfold tailSeedO in T. rewrite E,L in T.
 pose proof (stack_eqO o m) as H. fold k in H.
 assert (N:2<=nnL m).
 { unfold nnL. pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
   unfold kL,i0K in *. rewrite E. lia. }
 pose proof (align_lastO o m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 exact (price_fit k i 2 (start_at k (tailOffsetO o m)) ltac:(unfold k;lia) ltac:(lia) D T).
Qed.
Theorem lead_passO o m fb :
 let k:=S m+2 in Nat.even m=true -> leftCountO o m=1 ->
 exists d, vtrain (sEA m fb) (front m)=Some d /\ snug k K1 0 (PK k+7) 2 d.
Proof.
 intros k E L. destruct (init_margin m fb E) as [b B].
 set (i:=i0K k+(nnL m-2)).
 destruct (terminal_capO o m E L) as (X & T). fold k i in X,T.
 assert (A:3<=k) by (unfold k;lia).
 destruct (mark_price k i 4 A ltac:(lia) X T) as (H & _).
 pose proof (tokJ_anti k i 3 4 ltac:(lia) ltac:(lia) ltac:(unfold expOK in X;lia)) as J.
 destruct (mark_price k i 3 A ltac:(lia) ltac:(unfold expOK in *;lia) ltac:(lia)) as (G & _).
 destruct (last_gap k A) as (D & R).
 pose proof (proj1 (large_scale k A)) as Q.
 assert (Y:Forall (broad k) [mark k i 3;mark k i 4]) by (constructor;[exact G|constructor;[exact H|constructor]]).
 destruct (broad_train k K1 0 _ _ A ltac:(discriminate) Y D (PK k+4) b _
   ltac:(unfold PK;lia) ltac:(cbn [length];unfold PK,ceiling;rewrite Nat.pow_2_r;nia) B)
    as (d & F & U).
 rewrite R in U. cbn [length] in U.
 replace (PK k+4+2+1) with (PK k+7) in U by lia.
 exists d. exact (conj F U).
Qed.
End lin3h94_lead.

Module lin3i03_lead.
Import Individual62 lin3r_rules lin3e221_loop lin3e707_train lin3e707_start lin3e35_kap lin3e130_ind lin3e108_l1s lin3e478_moves lin3e332_append lin3e331_unit
 lin3b2_rle lin3e93_sweep lin3h94_tail lin3h94_fold lin3h94_lead lin3e760_fold lin3i03_meter.
Local Open Scope nat_scope.
Definition frontP m Fb (d:sst) : Prop := vtrain (sEA m Fb) (front m)=Some d /\ snug (S m+2) K1 0 (PK (S m+2)+7) 2 d.
Definition frontM (M:Z) m Fb (rear:list run) (dst:Q*tape) : Prop := metAt M m (frontP m Fb) (den rear) dst.
Theorem met_pass_frontO o n Fb h a t g R src :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCountO o m=1 ->
 metFold m Fb (tailSeedO o m+1) (trlG k g (finalPlanO o n h)) (rearRunsO o n h a t g R) src ->
 exists dst,src -[tm]->* dst /\ frontM (lin3e395_band.initial_width m Fb) m Fb (rearRunsO o n h a t g R) dst.
Proof.
 intros m k E L F.
 assert (J:finalPlanO o n h<>[]).
 { unfold finalPlanO. intro C. apply (f_equal (@length _)) in C.
   rewrite plan_length in C. discriminate. }
 rewrite (reset_G k g _ J) in F.
 unfold tailSeedO in F. rewrite E,L in F.
 destruct F as (W & u0 & A & -> & Mt).
 destruct (lead_passO o m Fb E L) as (d & P & D).
 destruct (met_run _ m _ _ _ _ _ _ _ (den (rearRunsO o n h a t g R) 0inf) (trainM_ok _ _ _ P) A Mt) as (W' & G' & u & V & Y & Mt').
 unfold front in Y. rewrite <- markers in Y.
 eexists. split;[exact Y|]. exists d,W',G',u. exact (conj (conj P D) (conj V (conj eq_refl Mt'))).
Qed.
End lin3i03_lead.

Module lin3f13_dead.
Import Individual62 lin3e111_int lin3e35_kap lin3e108_l1s lin3b2_rle lin3e17_val lin3f01_enter lin3e709_render lin3e707_train lin3e707_token lin3f10_guard
 lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma units_any r k j h q c s p :
 rOK r -> 3<=k -> j<>KV -> 1<=p<=PK k -> 64<=q -> (c=2 \/ c=4) -> snugR r k j h q c s ->
 exists d,vtrain s (dtsN p)=Some d /\ snugR r k j h (q+p) 2 d.
Proof.
 intros (R0 & _) K J P Q Cc F. pose proof (large_scale k K). apply (pay_train r (PK k) j h q c s p);auto;[unfold PK;lia|lia|].
 destruct (six_bound (p-1) (PK k) ltac:(lia)) as (L & _). destruct Cc;subst c;(destruct j;[exact (N2Z.is_nonneg _)|exact L|contradiction]).
Qed.
(* a dead train of p markers (train, one more reserve at the scale Y, end): from KE or K1, and from KV (short_v) *)
Theorem train_end r k j h c p q g Y k' h' q' s :
 rOK r -> rOK (r+1) -> 3<=k -> j<>KV -> (c=2 \/ c=4) -> 64<=q -> 1<=p<=PK k -> (64<=Y)%Z -> lin3xs6_rel.liftR r Y (q+p) ->
 (BQ (q+p)<=Z.of_N g<=64*Y)%Z -> kend (j,h,q+p,2) true (rN g)=Some (k',h',q',rN g) -> snugR r k j h q c s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\ margin (r+1) Y k' h' q' (rN g) d.
Proof.
 intros R0 R1 K J Cc Q P Y0 Lf (Lo & Hi) Ke F. destruct (large_scale k K) as (L & A & B). cbn [vobj].
 destruct (units_any r k j h q c s p R0 K J P Q Cc F) as (a & E & G1). rewrite E.
 pose proof (lift_reserve r (p4 (PK k)) Y _ _ _ _ _ (proj1 R0) ltac:(lia) ltac:(lia) Lf G1) as G2.
 exact (end_r (r+1)%Z Y j h (q+p) a g k' h' q' R1 Y0 ltac:(lia) J G2 Lo Hi Ke).
Qed.
Theorem short_v r k h p q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> P0K k<p<=PK k -> q+PK k+1<=ceiling k ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+(p-1))) ->
 (BQ (q+(p-1))<=Z.of_N g<=64*Y)%Z -> snugR r k KV h q 2 s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\ margin (r+1) Y KV h (q+p+2) (rN g) d.
Proof.
 intros R0 R1 K Q P C Y0 Lf G F. destruct (large_scale k K) as (P1 & A & B). destruct p as [|x];[lia|]. replace (S x-1) with x in * by lia.
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold ceiling in C;lia)) as Sc. pose proof (lin3e709_body.inner_gap k x ltac:(lia)) as (G1 & G2).
 destruct (turn_any r (p4 (PK k)) h q 2 s _ (proj1 R0) ltac:(lia) ltac:(lia) (or_introl Q) (or_introl eq_refl) F ltac:(exact (Z.le_trans _ _ _ Sc G1)) ltac:(clear - A B G2;lia)) as (a & E & Fa).
 rewrite six_res in Fa.
 destruct (train_end r k KE h 2 x q g Y KV h (3+(q+x)) a R0 R1 K ltac:(discriminate) (or_introl eq_refl) Q ltac:(lia) Y0 Lf G eq_refl Fa) as (d & V & M).
 exists d. replace (q+S x+2) with (3+(q+x)) by lia. split;[|exact M]. cbn [vobj dtsN vtrain] in *. rewrite E. exact V.
Qed.
Theorem short_e r k h p q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> 1<=p<=PK k ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+p)) ->
 (BQ (q+p)<=Z.of_N g<=64*Y)%Z -> snugR r k KE h q 2 s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\ margin (r+1) Y KV h (q+p+3) (rN g) d.
Proof.
 intros R0 R1 K Q P Y0 Lf G F. replace (q+p+3) with (3+(q+p)) by lia.
 exact (train_end r k KE h 2 p q g Y KV h _ s R0 R1 K ltac:(discriminate) (or_introl eq_refl) Q P Y0 Lf G eq_refl F).
Qed.
Lemma dead_render k w Rr :
 den (trainRuns (PK k) w Rr) 0inf=wordSide k (OFull (N.of_nat w,[])) (den Rr 0inf).
Proof. rewrite train_runs. reflexivity. Qed.
End lin3f13_dead.

Module lin3i05_unit.
Import Individual62 lin3e37_lean lin3e92_inv lin3e51_sweepv lin3e17_val lin3f10_stage lin3e707_train lin3e707_token lin3f10_guard lin3f10_train
 lin3e35_kap lin3e83_law lin3e89_tokj lin3e92_crossz lin3e134_tok lin3e477_index lin3e72_ind lin3e72_join lin3e76_gap lin3e96_ind lin3e137_cnt
 lin3e140_dth lin3e196_num lin3e196_train lin3e456_mar lin3e456_fit lin3e705_end lin3e706_shape lin3e707_lead lin3e707_cost lin3e108_l1s lin3e105_skel
 lin3e123_tg lin3e111_marg lin3e714_reserve lin3f13_dead lin3e36_res lin3e478_seed lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma gap_arith A u z E V g :
 1024<=A -> 0<=u<=A -> 0<=z -> 0<=E -> 64*E<=V -> A=V*131072 -> 5*z+2=E*128673+V*44370 ->
 3*g=14-TA A u z -> A*A<=g<=1024*(A*A*A*A).
Proof.
 intros HA Hu Hz HE HV EA EY G. unfold TA in G.
 remember (5*z+2) as Y eqn:HY.
 assert (Y1:4*A<=15*Y) by lia. assert (Y2:15*Y<=6*A) by lia.
 assert (S2:0<=A*A) by (apply Z.mul_nonneg_nonneg;lia).
 assert (S3:0<=A*A*A) by (apply Z.mul_nonneg_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l 1024 A A ltac:(lia) HA) as A2.
 pose proof (Z.mul_le_mono_nonneg_l 1024 A (A*A) S2 HA) as A3.
 pose proof (Z.mul_le_mono_nonneg_l 1024 A (A*A*A) S3 HA) as A4.
 assert (P1:0<=A*A*A*(15*Y-4*A)) by (apply Z.mul_nonneg_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l (15*Y-4*A) (2*A) (A*A*A) S3 ltac:(lia)) as P2.
 pose proof (Z.mul_le_mono_nonneg_l (4*A) (15*Y) (A*A) S2 Y1) as P3.
 pose proof (Z.mul_le_mono_nonneg_l (15*Y) (6*A) (A*A) S2 Y2) as P4.
 pose proof (Z.mul_le_mono_nonneg_l (4*A) (15*Y) A ltac:(lia) Y1) as P5.
 pose proof (Z.mul_le_mono_nonneg_l (15*Y) (6*A) A ltac:(lia) Y2) as P6.
 assert (G2:3*g=14-512*(A*A*A*A)+1920*(A*A*A*Y)+96*(A*A*Y)-4*(A*Y)-24*A-64*u-21-z) by (rewrite G;ring).
 assert (B3:1024*(A*A)<=A*A*A) by (clear -A3;lia).
 assert (B4:1024*(A*A*A)<=A*A*A*A) by (clear -A4;lia).
 assert (Q1:0<=15*(A*A*A*Y)-4*(A*A*A*A)) by (clear -P1;lia).
 assert (Q2:15*(A*A*A*Y)-4*(A*A*A*A)<=2*(A*A*A*A)) by (clear -P2;lia).
 assert (Q3:4*(A*A*A)<=15*(A*A*Y)) by (clear -P3;lia).
 assert (Q4:15*(A*A*Y)<=6*(A*A*A)) by (clear -P4;lia).
 assert (Q6:15*(A*Y)<=6*(A*A)) by (clear -P6;lia).
 assert (Zy:z<=Y) by lia.
 clear G P1 P2 P3 P4 P5 P6 A3 A4 S2 S3 HY EA EY.
 remember (A*A*A*A) as X4. remember (A*A*A*Y) as M3. remember (A*A*A) as X3.
 remember (A*A*Y) as M2. remember (A*A) as X2. remember (A*Y) as M1.
 split;lia.
Qed.
Lemma gap_broad m gz :
 let ka:=(m+3)%nat in let i:=last_index m false in
 Nat.even m=false -> 3*Z.of_nat gz=14-tokJ ka i 2 -> broad ka (N.of_nat gz).
Proof.
 intros ka i Ev G. pose proof (last_exp m false) as E. fold i in E.
 pose proof (final_scale m false) as F. cbv zeta in F. fold ka i in F. rewrite Ev in F.
 assert (K:(3<=ka)%nat) by (unfold ka;lia).
 assert (B:64<=lin3e83_law.uK ka) by (change (4^3<=4^Z.of_nat ka);apply Z.pow_le_mono_r;lia).
 assert (P:0<2^expZ i 2) by (apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ P) B) as D.
 assert (Y:Yq ka i 2=2^expZ i 2*(87*1479)+2^expZ i 2*lin3e83_law.uK ka*(30*1479)).
 { unfold Yq. rewrite p2_pow.
   change (1479*cqK ka*1*2^expZ i 2=2^expZ i 2*(87*1479)+2^expZ i 2*lin3e83_law.uK ka*(30*1479)). unfold cqK. ring. }
 destruct (Yq_form ka i 2 (le_n _) ltac:(unfold expZ in E;lia)) as (z & Ez & Hz).
 rewrite (tokJ_TA ka i 2 z ltac:(lia) Ez) in G.
 pose proof (proj1 (A_big ka K)) as HA. pose proof (u_le ka K) as Hu.
 assert (R:2^pK ka*(2^pK ka)<=Z.of_nat gz<=1024*(2^pK ka*(2^pK ka)*(2^pK ka)*(2^pK ka))).
 { apply (gap_arith (2^pK ka) (lin3e83_law.uK ka) z (2^expZ i 2) (2^expZ i 2*lin3e83_law.uK ka) (Z.of_nat gz) HA Hu Hz
     (Z.lt_le_incl _ _ P));[lia|rewrite F;ring|lia|exact G]. }
 unfold broad. rewrite nat_N_Z,!p4_eq.
 replace (Z.of_nat (PK ka)) with (Z.of_nat (P0K ka)+Z.of_nat (P0K ka)+2) by (unfold PK;lia).
 rewrite !Z.pow_add_r by lia.
 assert (Q:4^Z.of_nat (P0K ka)=2^pK ka*2^pK ka).
 { unfold pK. change 4 with (2*2). apply Z.pow_mul_l. }
 rewrite Q. change (4^2) with 16. lia.
Qed.
Local Open Scope nat_scope.
Lemma pinch_size m : sweep_size m=3*P0K (S m+2)+10.
Proof.
 pose proof (memo_seq_closed m) as (_ & HN & HL & _).
 pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) HN HL) as EP.
 unfold sweep_size,shortP,sizeC. lia.
Qed.
Lemma swept_start m b :
 Nat.odd m=true -> residue m b=1 -> snugR 5 (S m+2) KV 1 (sweep_size m) 1 (sweptC m b).
Proof.
 intros O R. apply lin3xs6_rel.marginF_low;[lia|]. destruct (start_margin m b O) as (F & mm & M & C). rewrite R in F.
 split;[exact F|]. exists mm. split;[exact M|].
 set (k:=S m+2) in *.
 change (zl (sweptC m b)) with (4*p4 (sweep_size m))%Z in *.
 rewrite sweep_volume in *. change (keep KV (p4 (PK k))) with (256*p4 (PK k))%Z.
 change UU with 4294967296%Z in C.
 assert (Xb:(1024*p4 (PK k)<=scale m^3)%Z).
 { pose proof (pinch_size m) as Sz. fold k in Sz.
   rewrite p4_eq,<-scale_q,<-Z.pow_mul_r by lia.
   assert (H:(4^(Z.of_nat (PK k)+5)<=4^(Z.of_nat (S (qS m))*3))%Z).
   { apply Z.pow_le_mono_r;[lia|]. unfold sweep_size,shortP,sizeC,qS,PK in *. lia. }
   rewrite Z.pow_add_r in H by lia. change (4^5)%Z with 1024%Z in H. lia. }
 pose proof (lin3e111_conv.p4_pos (PK k)) as Pp.
 lia.
Qed.
Theorem first_unit r k q s gz :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k -> snugR r k KV 1 q 1 s -> broad k gz ->
 exists d,vobj s (OA (dtsN (S (PK k))) gz)=Some d /\ snugR r k KE 1 (q+PK k+2) (rN gz) d.
Proof.
 intros R0 K Q C F (Lo & Hi).
 destruct (large_scale k K) as (P & A & B).
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V0.
 pose proof (small_cost (P0K k) (q+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V.
 destruct (last_gap k K) as ((Lo6 & Hi6) & R6).
 destruct (unwrap_r r (p4 (PK k)) 1 q s (L6K k) R0 ltac:(lia) Q F ltac:(lia) Hi6) as (a & E1 & F1).
 rewrite R6 in F1. change (4+2 mod 2) with 4 in F1. change (flipH 1) with 0 in F1.
 change (if Nat.eqb 1 1 then q else q-1) with q in F1.
 destruct (units_any r k K1 0 q 4 a (PK k) R0 K ltac:(discriminate) ltac:(unfold PK;lia) Q
   (or_intror eq_refl) F1) as (b & E2 & F2).
 cbn [vobj dtsN vtrain]. rewrite E1,E2.
 replace (q+PK k+2) with (2+(q+PK k)) by lia.
 apply (end_r r) with (k:=K1) (h:=0) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
Qed.
Lemma pair_cap m :
 let k:=S m+2 in let i:=i0K k+(nnL m-3) in
 Nat.even m=false -> leftCount m=2 -> expOK i 5 /\ (capK k<=tokJ k i 5)%Z.
Proof.
 intros k i E L.
 assert (X:expOK i 5).
 { pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le k 2).
   unfold expOK,i,nnL,k,i0K in *. rewrite E. unfold kL in *. lia. }
 split;[exact X|].
 destruct (seed_cases m) as (_ & T). unfold tailSeed in T. rewrite E,L in T.
 change (2*2-1) with 3 in T.
 pose proof (stack_eq m) as H. fold k in H.
 assert (N:5<=nnL m).
 { pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le k 2). unfold nnL,k,i0K in *. rewrite E. unfold kL in *. lia. }
 pose proof (align_last m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 exact (price_fit k i 3 (start_at k (tailOffset m)) ltac:(unfold k;lia) ltac:(lia) X T).
Qed.
Theorem marks_read r k i q b s :
 rOK r -> 3<=k -> expOK i 5 -> (capK k<=tokJ k i 5)%Z -> 64<=q -> q+5<=lin3e707_train.ceiling k ->
 snugR r k KE 1 q b s ->
 exists d,vtrain s (GsT k i 4 (L6K k))=Some d /\ phase_r r k true (q+5) d.
Proof.
 intros R0 K X T Q C F.
 assert (M:forall j,2<=j<=5 -> broad k (mark k i j)).
 { intros j J.
   assert (Xj:expOK i j) by (unfold expOK in *;lia).
   assert (Tj:(capK k<=tokJ k i j)%Z).
   { destruct (Nat.eq_dec j 5) as [->|Nj];[exact T|].
     pose proof (tokJ_anti k i j 5 ltac:(lia) ltac:(lia) ltac:(unfold expOK in X;lia)). lia. }
   exact (proj1 (mark_price k i j K ltac:(lia) Xj Tj)). }
 destruct (last_gap k K) as (D & R).
 assert (Y:Forall (broad k) [mark k i 2;mark k i 3;mark k i 4;mark k i 5]).
 { repeat constructor;apply M;lia. }
 destruct (broad_train_r r k KE 1 _ _ R0 K ltac:(discriminate) Y D q b s Q
   ltac:(cbn [length];lia) F) as (d & V & U).
 rewrite R in U. cbn [length] in U. replace (q+4+1) with (q+5) in U by lia.
 exists d. split;[exact V|exact U].
Qed.
End lin3i05_unit.

Module lin3w02_s16gen.
Import lin3e27_geo lin3e699_guard lin3e699_pin lin3e547_amount.
Local Open Scope Z_scope.
Lemma lam2_num : lam2=68317413376.
Proof. vm_compute. reflexivity. Qed.
Lemma measured_pos k q : 0<lin3e699_pin.measured k q.
Proof.
 unfold lin3e699_pin.measured. apply Z.mul_pos_pos.
 - refine (Z.lt_le_trans _ _ _ _ (proj1 (firstY k))). apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;[rewrite lam2_num;reflexivity|lia].
Qed.
Lemma charge_measured k q : charge k q=160*1021*256*1021*lin3e699_pin.measured k q.
Proof. unfold charge,lin3e699_pin.measured. reflexivity. Qed.
End lin3w02_s16gen.

Module lin3xh4_ser.
(* A merge hides one token. The stop index and the age determine
   the whole series, for any value of the hidden head. *)
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e221_full lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law
 lin3e92_crossz lin3f11_walk lin3h94_tail lin3h94_fold lin3h05_origin lin3e227_relay.
Local Open Scope nat_scope.
Definition mergeHead (four:bool) m := if four then S (S (S (S m))) else S (S m).
Definition mergeAge (four:bool) d := if four then S (S d) else S d.
Definition mergeIndex (four:bool) j := if four then j+6 else j+2.
Theorem merge_series o n Q (four:bool) :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=mergeHead four k in let t:=mergeAge four d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in let x:=mergeIndex four j in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 enables ka x t -> ~mergeOK ka x t ->
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=160*Yq ka i (2+t))%Z /\ i=x) /\
 (valOKh ka x (2+t) /\ valOKh ka x (t+1) /\ (capK ka<=tokJ ka x (t+1))%Z) /\
 forall g,(L6K ka<=g)%N ->
 seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\ 2*t+2*u<=cntA m o+2.
Proof.
 intros ka m k j d h t a u i x L Room En No.
 set (c:=if four then 4 else 2).
 assert (H:h=k+c /\ 1<=t /\ t<=d+c /\ t<=d+2 /\ x+2=j+2*c /\ 4*j+8*t<=4*x+8*d /\ 2*h+4<=cntA m o).
 { unfold h,t,x,c,mergeHead,mergeAge,mergeIndex. destruct four;repeat split;lia. }
 destruct H as (H & T & T1 & T2 & Xi & Small & N).
 destruct (lin3h96_stop.stop_index o n Q c h t L H T1 T2) as (K & A4 & X & Ei & Td & Lg & Ex).
 fold ka j d a i in K,A4,X,Ei,Lg,Ex.
 assert (E:i=x) by lia.
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V0.
 pose proof (V0 x t Small) as V.
 pose proof (V0 x (t-1) ltac:(lia)) as V1. replace (2+(t-1)) with (t+1) in V1 by lia.
 pose proof (lin3h96_stop.stop_price _ _ _ K V No) as (Pos & P).
 pose proof (proj2 (lin3e221_blocks.enable_down _ _ _ (t+1) K En ltac:(lia))) as C.
 split;[rewrite E in Ex|-*;exact (conj A4 (conj X (conj Ex (conj P eq_refl))))|].
 split;[exact (conj V (conj V1 C))|]. intros g Pay. rewrite <-E in C,P.
 destruct (lin3h96_stop.stop_series o n h t g A4 X N T Ex ltac:(fold ka a i;lia) ltac:(fold ka a i;lia) C Pay)
   as (S1 & _ & S3).
 exact (conj S1 (S3 Td)).
Qed.
End lin3xh4_ser.
