(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e105_to_e707_train e110_to_h08_path e115_to_e362_gate e17_to_f74_low e184_to_e227_upper
 e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e227_to_e335_child e227_to_e610_mature e232_to_e493_land e234_to_h08_back e239_to_e506_start
 e246_to_h10_exit e246_to_h81_walk e252_to_e391_range e259_to_i38_budget e307_to_xi2_seed e308_factor_to_test e33_to_e115_p10 e343_to_e695_law
 e36_to_e78_old e445_to_i49_final e448_to_f23_slots e477_to_f03_head e491_to_e706_join e499_to_e512_hit e544_to_h24_row e650_to_xv4_visit
 e674_to_i47_put e678_to_e716_rear e679_to_e695_base e703_balance_to_balance e74_to_e196_spill e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor
 f02_to_zq_fold.
From L3 Require lin3v09_head.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e450_amount.
Import lin3e83_law lin3e35_kap lin3e92_crossz lin3e92_inv lin3e449_law lin3e89_climb lin3e89_tokj lin3e134_tok.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Wider.
Variables A u z : Z.
Hypothesis HA : 1024 <= A.
Hypothesis Hu : 0 <= u <= A.
Hypothesis Hz : 0 <= z.
Notation Y := (5 * z + 2).
Lemma ar_wide : 28 * Y + 1 <= A -> 440 * (A * A * A * A) + 6 <= TA A u z.
Proof.
 intro H. unfold TA.
 assert (C:1048576*A<=A*A*A) by (apply ar_c;assumption).
 assert (H3 : 16 * (A * A * A * (4 * A - 15 * Y)) >= A * A * A * (55 * A + 9))
  by (rewrite Z.mul_assoc, (Z.mul_comm 16), <- Z.mul_assoc; apply Z.le_ge, Z.mul_le_mono_nonneg_l; nia).
 assert (H4:28*(A*A*Y)<=A*A*A).
 { assert (X:A*A*(28*Y)<=A*A*A) by (apply Z.mul_le_mono_nonneg_l;nia). lia. }
 assert (H5:0<=A*Y) by (apply Z.mul_nonneg_nonneg;lia).
 replace (A * A * A * (55 * A + 9)) with (55 * (A * A * A * A) + 9 * (A * A * A)) in H3 by ring.
 set (c4 := A * A * A * A) in *. set (c3 := A * A * A) in *. set (q := A * A * Y) in *. set (w := A * Y) in *.
 set (e := c3 * (4 * A - 15 * Y)) in *. lia.
Qed.
End Wider.
Lemma wide_Y ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 28*Yq ka i j<2^pK ka -> wide_band ka i j.
Proof.
 intros K J E H. destruct (Yq_form ka i j J E) as (z & Z0 & U).
 pose proof (tok_div3 ka K i j J E) as R.
 rewrite (KR_val ka K), (tokJ_TA ka i j z ltac:(lia) Z0) in R.
 rewrite Z0 in H. pose proof (ar_wide _ _ _ (proj1 (A_big ka K)) (u_le ka K) U ltac:(lia)) as B.
 unfold wide_band. unfold KRv in R. rewrite p2_pow in R.
 assert (P:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,pK;lia).
 rewrite P. set (a:=2^pK ka) in *.
 replace (2^(4*pK ka+9)) with (512*(a*a*a*a)) in R.
 2:{ unfold a. replace (4*pK ka+9) with (pK ka+pK ka+pK ka+pK ka+9) by lia.
     rewrite !Z.pow_add_r by (unfold pK;lia). change (2^9) with 512. ring. }
 replace (4^(2*pK ka+2)) with (16*(a*a*a*a)).
 2:{ unfold a. change 4 with (2^2). rewrite <-Z.pow_mul_r by (unfold pK;lia).
     replace (2*(2*pK ka+2)) with (pK ka+pK ka+pK ka+pK ka+4) by lia.
     rewrite !Z.pow_add_r by (unfold pK;lia). change (2^4) with 16. ring. }
 lia.
Qed.
End lin3e450_amount.

Module lin3e699_walk.
Import lin3e221_loop lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3e223_place lin3e525_bridge lin3e526_path lin3e672_lean
 lin3e673_left lin3e540_touch lin3e502_date lin3e445_root lin3e699_shift.
Local Opaque upperP.
Theorem walk_exact n Fb R Q z c T post :
 let k:=level n in
 first_date k<=Q -> root_budget n false 2 Q -> freeAt n Fb R Q z c ->
 walks (upperP k) (atDate k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAt n Fb T (S Q) post dst.
Proof.
 intros k L Budget H W.
 pose proof H as A. unfold freeAt in A. fold k in A. rewrite (proj2 (Nat.ltb_ge _ _) L) in A.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as Next.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDate in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (shift_root n Fb Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ T post
    L Budget Next C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
End lin3e699_walk.

Module lin3e699_close.
Import Individual62 lin3e41_tow lin3e221_loop lin3e257_measured lin3e504_hist lin3e669_origin lin3e676_root lin3e570_row lin3e669_entry lin3e91_chain
 lin3e525_plan lin3e674_clock lin3e696_room lin3e699_guard lin3e699_bound lin3e699_space lin3e699_walk lin3e502_date.
Local Opaque lin3e606_gate.LevelInv lin3e659_bound.wideMarker lin3e573_order.capital rowPrice lin3e573_order.valueAt lastRoom lastTurn.
Lemma root_walker n :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> walkingVisits (dP d) (rowIn d r) (lastTurn k) (onRoot n).
Proof.
 intros k d r K R j t c w T B H Act.
 destruct (lt_dec j (lastRoom k)) as [D|D].
 - exact (root_walk n (S j) K (proj2 (room_exact n (S j) K) ltac:(fold k;lia)) R j t c w T (le_n _) H Act).
 - pose proof (mature_room k K).
   assert (Y:first_date k<=j) by lia.
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   exact (walk_exact n (Fb1R (S n)) R j t c T w Y
    (proj2 (exact_budget n j K Y) (proj2 (proj2 (turn_spec k K)) j B)) H Act).
Qed.
End lin3e699_close.

Module lin3e716_rise.
Import Individual62 lin3b2_rle lin3e20_zone lin3e716_iter lin3e221_loop lin3e257_measured lin3e504_hist lin3e671_law lin3e716_seed lin3e91_chain
 lin3e703_shift lin3e712_rest.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter rootSeed.
Definition rootRear k q T :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 exists u m B,rootSeed k C u m B /\ u<q /\
 T=rearAfter d r u m (S (q-u)) B.
Definition upWith n q T c :=
 upperArrival n (Fb1R (S n)) (S q)
   (den (trailRuns (previousGaps (level n) q) T) 0inf) c.
End lin3e716_rise.

Module lin3e787_visit.
Import Individual62 lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e672_lean lin3e716_rear lin3e716_turn lin3e716_iter lin3e221_loop
 lin3e223_place lin3e257_measured lin3e504_hist lin3e525_plan lin3e669_origin lin3e669_entry lin3e669_first lin3e671_law lin3e695_base lin3e696_law
 lin3e716_seed lin3e696_room lin3e699_guard lin3e699_bound lin3e699_close lin3e712_rest lin3e716_rise lin3e540_touch lin3e786_fields lin3e787_seed.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lastRoom lastTurn rearAfter rootSeed seedAt.
Definition lastRear k U :=
 let '(u,m,base):=seedAt k U in
 rearAfter (lowD k 3) (due k 0) u m (S (lastTurn k-u)) base.
Definition lastVisit n U c :=
 let k:=level n in let q:=lastTurn k in
 exists Y pre T post,onRoot n Y q pre c /\
 walks (upperP k) (atDate k q) pre Y post T /\
 runsZ (upperP k) post T=trailRuns (previousGaps k q) (lastRear k U).
Local Transparent rearAfter.
Theorem root_visit n U c :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 6<=k -> rootCase k C -> atRoot n U c ->
 rootRear k q (lastRear k U) /\ exists mid,c -[tm]->* mid /\ lastVisit n U mid.
Proof.
 intros k C q K Choice H.
 destruct (place_root _ _ _ K H Choice) as (y & Begin & u & m & B & R & z & Eq0 & Seed & Start & Old).
 fold k C in Eq0,Seed.
 set (d:=lowD k 3). set (r:=due k 0).
 pose proof (root_date k K) as F.
 destruct (seed_ready k C u m B K F Seed) as [Range Ready].
 pose proof (room_past k C K F). pose proof (proj1 (turn_spec k K)).
 assert (J:u<q) by (unfold q;lia). set (t:=q-u).
 split.
 { exists u,m,B. split;[exact Seed|]. split;[exact J|]. unfold lastRear. rewrite Eq0. reflexivity. }
 assert (D:u+t=q) by (unfold t;lia).
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 destruct (run_kept (onRoot n) d r u m R z y B q t (root_split n)
   (root_walker n K) V Rap L Ready Start Old ltac:(lia))
   as (T & w & mid & Path & At & I).
 destruct (Ready t) as (M & Fit & Force & Digit & Land).
 rewrite D in M,Fit,Force,Digit,Land,At,I.
 destruct (turn_kept _ _ _ _ _ _ _ V Rap L Land I M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 pose proof (root_split n T q w mid Y pre At Eq) as A.
 change (walks (dP d) (rowIn d r q) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 exists mid. split;[exact (evstep_trans _ _ _ _ Begin Path)|].
 exists Y,pre,T1,post. split;[exact A|]. split;[exact Act|].
 change (runsZ (upperP k) post T1=trailRuns (previousGaps k q)
      (putRear d r q (savedCount d r u m t) (rearAfter d r u m t B))) in Out.
 unfold lastRear. fold k. rewrite Eq0. fold q t d r.
 cbn [rearAfter]. rewrite D. exact Out.
Qed.
End lin3e787_visit.

Module lin3e787_shift.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e9_ret lin3e20_asc lin3e20_zone lin3e223_place lin3e525_bridge lin3e526_path lin3e673_left
 lin3e540_touch lin3e700_space lin3e223_cycle lin3e224_rear lin3e91_chain lin3e699_guard lin3e699_bound lin3e669_entry lin3e696_law lin3e671_law
 lin3e712_rest lin3e716_rise lin3e786_fields lin3e787_visit.
Local Opaque upperP lastTurn lastRear previousGaps.
Definition beforeShift n q rear c :=
 let k:=level n in let Fb:=Fb1R (S n) in
 let b:=20+8*q+8 in let u:=S (S (3+2*q)) in
 gates k b u /\
 exists s x Bs a R,carryData k b u s x /\ ge2 Bs /\ (2<=a)%N /\
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den R 0inf)=
   [S0]^^(N.to_nat (bigToken s x-2)) *> den (trailRuns (previousGaps k q) rear) 0inf /\
 c=Walk (freeLeft n Fb q) Bs a R.
Definition atFailure n U c :=
 let k:=level n in let q:=lastTurn k in
 rootRear k q (lastRear k U) /\ partialSpace n q /\
 ~ gates k (20+8*(q+2)) (3+2*(q+2)) /\ beforeShift n q (lastRear k U) c.
Theorem visit_shift n U c :
 let k:=level n in let q:=lastTurn k in
 6<=k -> lastVisit n U c ->
 exists dst,c -[tm]->+ dst /\ beforeShift n q (lastRear k U) dst.
Proof.
 intros k q K (R & z & T & post & H & W & Out).
 fold k q in H,W,Out. unfold onRoot in H.
 pose proof (proj1 (room_to_cross n K)) as L. fold k q in L.
 pose proof H as A. unfold freeAt in A. fold k in A. rewrite (proj2 (Nat.ltb_ge _ _) L) in A.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as Next.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDate in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n (Fb1R (S n)) q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 unfold denZ in Gap. rewrite Out in Gap.
 eexists. split;[exact Run|]. split;[exact Next|].
 exists s,x,Bs,b,R0. exact (conj C (conj Ge (conj B (conj Gap eq_refl)))).
Qed.
Theorem root_failure n U c :
 let k:=level n in 6<=k -> rootCase k (rootDate k) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ atFailure n U dst.
Proof.
 intros k K Choice A.
 destruct (root_visit n U c K Choice A) as (Rear & mid & Run & Visit).
 destruct (visit_shift n U mid K Visit) as (dst & Step & At).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Step)|].
 pose proof (room_to_cross n K) as Room. fold k in Room.
 split;[exact Rear|]. split;[exact Room|]. split;[|exact At].
 intro Bad. pose proof (proj1 Room) as L. fold k in L.
 pose proof (proj1 (gates_exact k (lastTurn k) K ltac:(lia)) Bad) as E.
 rewrite (proj1 (proj2 (turn_spec k K))) in E. discriminate.
Qed.
End lin3e787_shift.

Module lin3e787_pair.
Import Individual62 lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e526_path lin3r_round lin3w_wipe
 lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3e700_space lin3b2_rle lin3e221_blocks lin3e223_token lin3e91_chain
 lin3e712_rest lin3e787_shift lin3e787_stop lin3e787_first lin3e787_after lin3e93_sweep.
Local Opaque previousGaps afterFirst.
Definition pairSite n q rear mode dst :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let b:=20+8*q+8 in let u:=S (S (3+2*q)) in
 let out:=den (trailRuns (previousGaps ka q) rear) 0inf in
 gates ka b u /\ exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 afterFirst n false k d w (Lres (S n) (Fb1R (S n))) out mode dst.
Theorem reach_pair n Q rear c mode :
 let ka:=level n in let j:=20+8*(Q+2) in let d:=3+2*(Q+2) in
 partialSpace n Q -> stopSpec ka j d mode -> enables ka j d ->
 beforeShift n Q rear c -> exists dst,c -[tm]->+ dst /\ pairSite n Q rear mode dst.
Proof.
 intros ka j d (L & Count & F) Test B (A & s & m & Bs & a & R & C & G & Ge & Gap & ->).
 fold ka in L,F,A,C,Gap.
 set (Fb:=Fb1R (S n)) in *.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
 set (b:=i+8) in *. set (u:=S (S t)) in *.
 assert (H:i0K ka+4<=firstIndex false k).
 { apply correct_date in L. unfold firstIndex,origin,k,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 assert (E:nextEight b=firstIndex false k) by (unfold nextEight,b,i,firstIndex,k,origin;lia).
 assert (D:twoExtra u=d) by (unfold twoExtra,u,t,d;lia).
 assert (J:j=nextEight b) by (unfold j,nextEight,b,i;lia).
 rewrite J,<-D in B,Test.
 rewrite E in Test.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a-2)) _) in Gap.
 destruct (place_first n false k _ b u (Lres (S n) Fb) _ s m (repeat Tp (S (N.to_nat (a-2)))) Bs _
    H E Count F (le_n _) A B C eq_refl G Gap)
   as (Bound & mid & Run & Placed).
 rewrite E in Bound,Placed,B.
 destruct (run_after_first n false k _ (twoExtra u) _ _ _ _ mode ltac:(fold ka;lia) Count F (le_n _)
   Test B Bound Placed) as (dst & Move & End).
 exists dst. split.
 - refine (progress_evstep_trans _ _ _ _ _ Move).
   unfold Walk,freeLeft. fold ka i t k. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Run.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a-2))) [] (den R 0inf)) as V.
   rewrite app_nil_r in V. rewrite V in Run.
   replace (N.to_nat a) with (S (S (N.to_nat (a-2)))) by lia. exact Run.
 - split;[exact A|]. exists s,m. split;[exact C|]. fold ka k d. rewrite <-D. exact (conj Bound End).
Qed.
End lin3e787_pair.

Module lin3e787_site.
Import lin3e221_loop lin3r_rules lin3e700_space lin3e699_guard lin3e696_law lin3e671_law lin3e716_rise lin3e786_fields lin3e787_visit lin3e221_blocks
 lin3e720_second lin3e730_pass lin3e786_switch lin3e787_shift lin3e787_stop lin3e787_pair.
Local Opaque lin3e223_place.upperP lastTurn lastRear lin3e712_rest.previousGaps secondToll pairSite beforeShift.
Definition selected n q rear mode dst :=
 match mode with
 | CrossOne=>beforeShift n q rear dst
 | _=>pairSite n q rear mode dst
 end.
Definition siteAt n U dst :=
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 rootRear k q (lastRear k U) /\
 (secondToll k=true -> startTwo k (rowBase k U)) /\
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\
 selected n q (lastRear k U) mode dst.
Theorem select_pair n q rear c mode :
 let k:=level n in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec k j d mode -> beforeShift n q rear c ->
 exists dst,c -[tm]->* dst /\ selected n q rear mode dst.
Proof.
 intros k j d Room Test A.
 assert (Next:mode=CrossOne \/ enables k j d).
 { destruct mode;[left;reflexivity| | | | |];right;try exact (proj1 Test).
   exact (proj1 (proj1 Test)). }
 destruct Next as [->|Next].
 - exists c. exact (conj (evstep_refl _ _) A).
 - destruct (reach_pair n q rear c mode Room Test Next A) as (dst & P & End).
   exists dst. split;[exact (progress_evstep _ _ _ P)|].
   destruct mode;try exact End. exfalso. exact (Test Next).
Qed.
Theorem root_site n U c :
 let k:=level n in 6<=k -> rootCase k (rootDate k) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ siteAt n U dst.
Proof.
 intros k K Choice H.
 destruct (root_failure n U c K Choice H) as (mid & Run & Rear & Room & _ & At).
 pose proof (stop_exact k _ K eq_refl) as Which.
 destruct (select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run P)|].
 split;[exact Rear|]. split;[|exact (conj Which End)].
 intro Toll. destruct (proj2 (proj2 H) Toll) as (R & w & _ & Base & _). exact Base.
Qed.
End lin3e787_site.

Module lin3f01_site.
Import lin3e221_loop lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e9_inv lin3e20_zone lin3e699_guard lin3e712_rest lin3e787_visit lin3e37_lean
 lin3e137_cnt lin3e220_choice lin3e221_full lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_gate
 lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e449_law lin3e450_trail lin3e502_date lin3e525_relay
 lin3e700_space lin3e703_open lin3e703_balance lin3e704_size lin3e704_hidden lin3e787_after lin3e787_site lin3e450_amount lin3e548_count
 lin3e699_bound lin3e92_crossz lin3e96_ind lin3e526_path lin3e224_class lin3e91_chain lin3e787_stop lin3e787_shift lin3e787_pair lin3f01_trail
 lin3f01_enter.
Local Opaque upperP lastTurn lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt headFits.
Definition tailData n q rear mode (h a t:nat) (g:N) (R:list run) :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let b:=20+8*q+8 in let u:=S (S (3+2*q)) in
 let O:=trailRuns (previousGaps ka q) rear in
 a=trailIndex ka h /\
 exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 let cr:=cycleRear ka j d w in
 match mode with
 | CrossOne=>h=k /\ t=d /\ g=(bigToken s m-2)%N /\ R=O
 | CrossTwo=>h=S k /\ t=S d /\ g=N.of_nat (6*Lp (PK ka)) /\ R=trainRuns (PK ka) w O
 | CrossThree=>h=S (S k) /\ t=S d /\
    g=N.of_nat (countM ka (j+2) (S (2+d))+3) /\ R=olderRuns ka cr O
 | CrossFour=>h=S (S (S k)) /\ t=S (S d) /\ g=N.of_nat (6*Lp (PK ka)) /\
    R=trainRuns (PK ka) (produced ka j d) (olderRuns ka cr O)
 | MergeTwo=>h=S (S k) /\ t=S d /\
    g=N.of_nat (countM ka (j+2) (2+S d)+3) /\
    den R 0inf=frozenM ka (j+2) (S d) w (den O 0inf)
 | MergeFour=>False
 end.
Definition tailSite n q rear mode dst :=
 exists h a t g R,tailData n q rear mode h a t g R /\ (L6K (level n)<=g)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) h a t g R dst.
Definition tailGuard n q mode :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 match mode with
 | CrossOne=>headFits n k d
 | CrossTwo=>headFits n (S k) (S d)
 | CrossThree=>headFits n (S (S k)) (S d)
 | CrossFour=>headFits n (S (S (S k))) (S (S d))
 | MergeTwo=>(28*lin3e308_gate.amount ka (j+2) (S d)<2^pK ka)%Z
 | MergeFour=>False
 end.
Lemma turn_facts n q :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 partialSpace n q ->
 3<=ka /\ j=20+8*(q+2) /\ largeExp ka j d /\ i0K ka+4<=firstIndex false k /\
 fitsK ka (pairBase ka false k+10) /\ 2*k+8<=cntA (S n) false.
Proof.
 intros ka k j d (L & Count & F). fold ka in L,F. fold k in Count,F.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (J:j=20+8*(q+2)) by (unfold j,firstIndex,origin,k;lia).
 split;[exact K|]. split;[exact J|]. split.
 { rewrite J. apply current_range. apply correct_date. apply correct_date in L. lia. }
 split.
 { apply correct_date in L. unfold firstIndex,origin,k,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 split;[exact F|]. unfold fourMore in Count. lia.
Qed.
Lemma index_facts ka k x :
 i0K ka+4<=firstIndex false k ->
 i0K ka+4<=firstIndex false (k+x) /\
 4<=trailIndex ka (k+x) /\
 firstIndex false (k+x)=i0K ka+trailIndex ka (k+x) /\
 i0K ka+(trailIndex ka (k+x)-2)+2=firstIndex false k+2*x /\
 trailIndex ka (k+x)=pairBase ka false k+2+2*x.
Proof.
Local Transparent trailIndex.
unfold trailIndex,pairBase,firstIndex,origin. lia.
Local Opaque trailIndex.
Qed.
Theorem tail_one n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossOne ->
 tailGuard n q CrossOne -> beforeShift n q rear c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossOne dst.
Proof.
 intros ka Room Test Guard (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 destruct Room as (L & _ & _).
 fold ka in K,J,E,I0,F,L,A,C,Gap |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d in Guard.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 0 I0) as (_ & A4 & X & Ei & Ea).
 replace (k+0) with k in A4,X,Ei,Ea by (clear - k;lia).
 set (a:=trailIndex ka k) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i+2=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (g:=(bigToken s x-2)%N).
 set (l:=Lres (S n) (Fb1R (S n))).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C))). }
 assert (V1:valOKh ka i (d+1)).
 { replace (d+1) with (2+(d-1)) by (unfold d;lia). apply V. unfold d in *. clear - A4 Ei a i j k;lia. }
 assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct A as (_ & _ & _ & (En & _)).
   replace (20+8*q+8+6) with i in En by lia.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d;lia))). }
 pose proof (hidden_trail ka _ a d g O
    (restAt ka false (cntA (S n) false) k l) Bs a0 R0
    K F ltac:(clear - A4 Ea a k ka;lia) ltac:(unfold d;(clear - A4 a;lia))) as Start.
 cbv zeta in Start. fold i in Start. specialize (Start V1 Cap G Ge Gap).
 assert (Ex:expOK i (2+d)).
 { unfold largeExp in E. unfold expOK. lia. }
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Test]. }
 assert (Ec:freeLeft n (Fb1R (S n)) q=
   ls (restAt ka false (cntA (S n) false) k l) (btoks (blocks ka i d))).
 { cbv beta iota zeta delta [freeLeft]. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   replace (20+8*q+8+6) with i by lia.
   replace (S (S (S (S (3+2*q))))) with d by (unfold d;lia). reflexivity. }
 rewrite Ec.
 destruct (finish_cross n l k a d g O _ A4 ltac:(unfold d;(clear - A4 a;lia)) X ltac:(clear - Count k;lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists k,a,d,g,O. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,x. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_two n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossTwo ->
 tailGuard n q CrossTwo -> pairSite n q rear CrossTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossTwo dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & Bad).
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 1 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+1) with (S k) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S k)) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. clear - d j;lia. }
 destruct (placed_trail n (S k) (S d) w l O c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Bad]. }
 destruct (finish_cross n l (S k) a (S d) _ _ c A4 ltac:(clear - d;lia) X ltac:(clear - Count k;lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S k),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_three n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossThree ->
 tailGuard n q CrossThree -> pairSite n q rear CrossThree c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossThree dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & _ & Bad).
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+2) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (returned_trail n (S (S k)) (S d) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[|exact Ex|].
   - replace (i+2) with (j+4) by lia. apply V. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 destruct (finish_cross n l (S (S k)) a (S d) _ _ c A4 ltac:(clear - d;lia) X ltac:(clear - Count k;lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S k)),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_four n q rear c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossFour ->
 tailGuard n q CrossFour -> pairSite n q rear CrossFour c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossFour dst.
Proof.
 intros ka Room Room2 Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & _ & _ & Bad).
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 3 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+3) with (S (S (S k))) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S (S k)))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+4) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S (S d)+1)).
 { rewrite Ej. replace (S (S d)+1) with (2+S d) by lia. apply V. clear - d j;lia. }
 destruct (placed_trail n (S (S (S k))) (S (S d)) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S (S d))) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S (S d)))%Z).
 { apply (cross_fail ka i (S (S d)) K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 destruct (finish_cross n l (S (S (S k))) a (S (S d)) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S (S k))),a,(S (S d)). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_merge n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 tailGuard n q MergeTwo -> pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear MergeTwo dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & Two & NoPay).
 cbv beta iota zeta delta [tailGuard] in Guard. fold ka k d j in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (Data & ->).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *.
 assert (Ej:j+2=i0K ka+(a-2)) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 assert (Ex:expOK (j+2) (2+S d)) by (exact (valOKh_exp ka K _ _ V2)).
 assert (Wide:wide_band ka (j+2) (2+S d)).
 { apply (wide_Y ka (j+2) (2+S d) K ltac:(lia) Ex). exact Guard. }
 destruct (wide_truncated ka (pairBase ka false k+10) a (j+2) (S d) w
    (restAt ka false (cntA (S n) false) (S (S k)) l) O K F ltac:(lia) Ej ltac:(lia)
    V2 Two Wide Data Bound) as (Pay & _ & Rt & H & Path & Start).
 assert (P160:(2^pK ka<=160*Yq ka (j+2) (2+S d))%Z).
 { pose proof (proj2 (merge_amount ka (j+2) (S d) K V2)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+2) (2+S d)) (2^pK ka)) as [L|L];[exfalso;exact (NoPay (M L))|exact L]. }
 rewrite Ej in Ex,P160.
 pose proof (head_slack n (S (S k)) a (S d) A4 ltac:(lia) X ltac:(lia) Ex P160) as Fits.
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(clear;lia) ltac:(unfold pK;(clear - ka;lia))). lia. }
 destruct (finish_cross n l (S (S k)) a (S d) _ Rt _ A4 ltac:(lia) X ltac:(lia) Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exists (S (S k)),a,(S d). eexists. exists Rt. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;try reflexivity. symmetry. exact H.
Qed.
Theorem selected_tail n q rear mode c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) mode -> tailGuard n q mode ->
 selected n q rear mode c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear mode dst.
Proof.
 intros ka Room Room2 Test Guard Site. destruct mode;cbn [selected] in Site.
 - exact (tail_one n q rear c Room Test Guard Site).
 - exact (tail_two n q rear c Room Test Guard Site).
 - exact (tail_merge n q rear c Room Test Guard Site).
 - exact (tail_three n q rear c Room Test Guard Site).
 - exact (tail_four n q rear c Room Room2 Test Guard Site).
 - destruct Guard.
Qed.
Lemma last_room n :
 let k:=level n in 6<=k -> 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof.
 intros k K. destruct (turn_spec k K) as (L & _ & B).
 pose proof (charge_late k _ (B (lastTurn k-1) ltac:(lia))) as U.
 pose proof (stack_size n) as A. fold k in A.
 pose proof (psize k ltac:(lia)) as P. unfold pK in *. lia.
Qed.
Theorem site_tail n U c :
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 6<=k -> tailGuard n q mode -> siteAt n U c ->
 exists dst,c -[tm]->* dst /\ tailSite n q (lastRear k U) mode dst.
Proof.
 intros k q mode K Guard (_ & _ & Test & Site).
 exact (selected_tail n q _ mode c (room_to_cross n K) (last_room n K) Test Guard Site).
Qed.
End lin3f01_site.

Module lin3f01_guard.
Import lin3e221_loop lin3e134_tok lin3e137_cnt lin3e308_gate lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e224_class
 lin3e787_stop lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site.
Local Opaque lin3e223_place.upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3e787_pair.pairSite
 lin3e787_shift.beforeShift trailIndex headFits measured.
Definition tailArith k q mode :=
 let y:=measured k q in let a:=(2^pK k)%Z in
 match mode with
 | CrossOne=>(1021*a<=1280*y \/ 4*a<=15*y)%Z
 | CrossTwo=>(a<=1280*y \/ 4*a<=15*1021*y)%Z
 | CrossThree=>(a<=1280*256*y \/ 4*a<=15*256*1021*y)%Z
 | CrossFour=>(a<=1280*256*1021*y \/ 4*a<=15*1021*256*1021*y)%Z
 | MergeTwo=>(28*1021*y<a)%Z
 | MergeFour=>False
 end.
End lin3f01_guard.

Module lin3i08_join.
Import Individual62 lin3e41_tow lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e707_train lin3e716_iter lin3e259_index lin3e695_law
 lin3e716_fields lin3e705_end lin3f01_guard lin3e787_stop lin3e700_space lin3e223_cycle lin3e221_blocks lin3e227_relay lin3e223_place lin3e221_loop
 lin3e137_cnt lin3e699_guard.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lin3e27_geo.lam2.
Lemma root_scale k : dP (lowD k 3)=upperP k.
Proof. reflexivity. Qed.
Local Transparent lin3e787_visit.lastRear lin3e787_seed.seedAt lin3e786_fields.rootBottom.
Lemma first_rear k U :
 let C:=rootDate k in
 lin3e695_law.rootFirst k C ->
 lin3e787_visit.lastRear k U=
 rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) (S (lastTurn k-C)) (lin3e786_fields.rootBottom k U).
Proof.
 intros C F. unfold lin3e787_visit.lastRear,lin3e787_seed.seedAt. cbv zeta. fold C.
 destruct (lin3e787_seed.first_dec k C) as [_|N];[reflexivity|contradiction].
Qed.
Lemma bottom_slots k U :
 lin3e786_fields.rootBottom k U=
 lin3e729_slots.slotRuns (upperP k) (lin3e720_land.slots k (rootDate k)) (lin3e786_switch.secondOut k (rootDate k) U).
Proof.
 unfold lin3e786_fields.rootBottom,lin3e716_fields.originalRear,lin3e729_slots.slotRuns. cbv zeta.
 destruct (lin3e720_land.slots k (rootDate k)) as [[[a G] x] b]. reflexivity.
Qed.
Definition trailOK n : Prop :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let u:=turnsLeft m (S (18+4*q)) in let j:=wideMarker d r q in
 partialSpace n q /\ 2*(18+4*q)+12<=cntA m false /\
 tailArith k q CrossTwo /\
 gates k (20+8*q+8) (S (S (3+2*q))) /\
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) /\
 4<=u /\ (Nat.even u=true -> 0<j) /\ j<=lin3e707_train.ceiling k.
End lin3i08_join.

Module lin3f01_sweep.
Import lin3e221_loop lin3f01_enter lin3f01_site.
Local Opaque lin3e223_place.upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3e787_pair.pairSite lin3e787_shift.beforeShift lin3f01_trail.headFits lin3f01_trail.tailAt.
Lemma data_index n q rear mode h a t g R :
 let ka:=level n in let k:=18+4*q in
 tailData n q rear mode h a t g R -> a=trailIndex ka h /\ k<=h<=k+3.
Proof.
 intros ka k (A & s & m & _ & H). split;[exact A|]. cbv zeta in H.
 destruct mode;try (destruct H as (H & _);fold k in H;lia). destruct H.
Qed.
End lin3f01_sweep.

Module lin3f02_site.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e787_visit lin3e37_lean lin3e108_l1s lin3e368_origin lin3e36_res lin3e700_space lin3e787_site
 lin3e91_chain lin3e787_stop lin3f01_enter lin3e705_end lin3e706_single lin3f01_site lin3f01_sweep lin3f02_child lin3f02_last.
Local Opaque lin3e223_place.upperP lastTurn lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3e787_pair.pairSite
 lin3e787_shift.beforeShift lin3f01_trail.headFits lin3f01_trail.tailAt atChild rearRuns finalPlan.
Definition childSite n q rear mode dst :=
 let m:=S n in let k:=level n in
 exists h a t g R,tailData n q rear mode h a t g R /\ (L6K k<=g)%N /\
 atChild m (Fb1R m) (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) dst.
Lemma four_single n : level n mod 4=0 -> Nat.even (S n)=false /\ leftCount (S n)=1.
Proof.
 intro H0. assert (H:(n+4) mod 4=0) by (replace (n+4) with (level n) by (unfold level;lia);exact H0).
 pose proof (Nat.div_mod_eq (n+4) 4) as D. rewrite H in D.
 set (d:=(n+4)/4) in *.
 assert (M:S n mod 4=1).
 { symmetry. apply (Nat.mod_unique _ 4 (d-1) 1);lia. }
 split;[|apply left_one;right;exact M].
 assert (Z:Nat.odd (S n)=true) by (apply Nat.odd_spec;exists (2*(d-1));lia).
 unfold Nat.odd in Z. destruct (Nat.even (S n));[discriminate|reflexivity].
Qed.
Theorem site_child n U c :
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 7<=k -> k mod 4=0 ->
 tailGuard n q mode -> siteAt n U c ->
 exists dst,c -[tm]->+ dst /\ childSite n q (lastRear k U) mode dst.
Proof.
 intros k q mode K Four Guard Site.
 destruct (four_single n Four) as (E & One).
 destruct (site_tail n U c (PeanoNat.Nat.lt_le_incl _ _ K) Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (turn_facts n q (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:firstIndex false h=i0K k+a).
 { rewrite Ea. unfold trailIndex,pairBase,firstIndex,origin in *. lia. }
 destruct (tail_child n (Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
End lin3f02_site.

Module lin3v09_site.
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair
 lin3f01_trail lin3f01_enter lin3f01_site lin3v09_head.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Lemma room_more k i t g g' : (g<=g')%N -> exactRoom k i t g -> exactRoom k i t g'.
Proof. unfold exactRoom. intros L H. lia. Qed.
Definition roomGuard n q mode :=
 let ka:=level n in let k:=18+4*q in let d:=3+2*(q+2) in
 match mode with
 | CrossThree=>headFits n (S (S k)) (S d) \/
    exactRoom ka (i0K ka+(trailIndex ka (S (S k))-2)) (S d) (L6K ka)
 | CrossFour=>headFits n (S (S (S k))) (S (S d)) \/
    exactRoom ka (i0K ka+(trailIndex ka (S (S (S k)))-2)) (S (S d)) (L6K ka)
 | _=>tailGuard n q mode
 end.
Lemma guard_room n q mode : tailGuard n q mode -> roomGuard n q mode.
Proof. destruct mode;intro H;try exact H;left;exact H. Qed.
Theorem tail_three_room n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossThree ->
 roomGuard n q CrossThree -> pairSite n q rear CrossThree c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossThree dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & _ & Bad).
 cbv beta iota zeta delta [roomGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+2) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (returned_trail n (S (S k)) (S d) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[|exact Ex|].
   - replace (i+2) with (j+4) by lia. apply V. lia.
   - replace (i+2) with (j+4) by lia. exact Bad. }
 assert (Fits:forall g,(L6K ka<=g)%N -> headFits n (S (S k)) (S d) \/ exactRoom ka i (S d) g).
 { intros g0 P0. destruct Guard as [G|G];[left;exact G|right]. fold a i in G. exact (room_more _ _ _ _ _ P0 G). }
 destruct (finish_cross_room n l (S (S k)) a (S d) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price (Fits _ Pay) Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S k)),a,(S d). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem tail_four_room n q rear c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossFour ->
 roomGuard n q CrossFour -> pairSite n q rear CrossFour c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossFour dst.
Proof.
 intros ka Room Room2 Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & _ & _ & Bad).
 cbv beta iota zeta delta [roomGuard] in Guard. fold ka k d in Guard.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 3 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+3) with (S (S (S k))) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S (S k)))) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j+4) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 rewrite <-older_runs in After.
 assert (V1:valOKh ka i (S (S d)+1)).
 { rewrite Ej. replace (S (S d)+1) with (2+S d) by lia. apply V. lia. }
 destruct (placed_trail n (S (S (S k))) (S (S d)) _ l _ c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S (S d))) by (rewrite Ej;unfold largeExp in E;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S (S d)))%Z).
 { apply (cross_fail ka i (S (S d)) K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 assert (Fits:forall g,(L6K ka<=g)%N -> headFits n (S (S (S k))) (S (S d)) \/ exactRoom ka i (S (S d)) g).
 { intros g0 P0. destruct Guard as [G|G];[left;exact G|right]. fold a i in G. exact (room_more _ _ _ _ _ P0 G). }
 destruct (finish_cross_room n l (S (S (S k))) a (S (S d)) _ _ c A4 ltac:(lia) X ltac:(lia) Ex Price (Fits _ Pay) Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact Run|].
 exists (S (S (S k))),a,(S (S d)). eexists. eexists. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;reflexivity.
Qed.
Theorem selected_tail_room n q rear mode c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) mode -> roomGuard n q mode ->
 selected n q rear mode c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear mode dst.
Proof.
 intros ka Room Room2 Test Guard Site. destruct mode;cbn [selected] in Site.
 - exact (tail_one n q rear c Room Test Guard Site).
 - exact (tail_two n q rear c Room Test Guard Site).
 - exact (tail_merge n q rear c Room Test Guard Site).
 - exact (tail_three_room n q rear c Room Test Guard Site).
 - exact (tail_four_room n q rear c Room Room2 Test Guard Site).
 - destruct Guard.
Qed.
End lin3v09_site.

Module lin3xi2_rear.
(* The rear of lin3e787_visit with the bottom under the root row a variable. *)
Import Individual62 lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e672_lean lin3e716_rear lin3e716_turn lin3e716_iter lin3e221_loop
 lin3e223_place lin3e257_measured lin3e504_hist lin3e525_plan lin3e669_origin lin3e669_entry lin3e669_first lin3e671_law lin3e695_base lin3e696_law
 lin3e716_seed lin3e696_room lin3e699_guard lin3e699_bound lin3e699_close lin3e712_rest lin3e716_rise lin3e540_touch lin3e786_fields lin3xi2_seed.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lastRoom lastTurn rearAfter rootSeed seedB.
Definition lastRearB k U :=
 let '(u,m,base):=seedB k U in
 rearAfter (lowD k 3) (due k 0) u m (S (lastTurn k-u)) base.
Definition lastVisitB n U c :=
 let k:=level n in let q:=lastTurn k in
 exists Y pre T post,onRoot n Y q pre c /\
 walks (upperP k) (atDate k q) pre Y post T /\
 runsZ (upperP k) post T=trailRuns (previousGaps k q) (lastRearB k U).
Local Transparent rearAfter.
Theorem root_visitB n U c :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 6<=k -> rootCase k C -> atRootB n U c ->
 rootRear k q (lastRearB k U) /\ exists mid,c -[tm]->* mid /\ lastVisitB n U mid.
Proof.
 intros k C q K Choice H.
 destruct (place_rootB _ _ _ K H Choice) as (y & Begin & u & m & B & R & z & Eq0 & Seed & Start & Old).
 fold k C in Eq0,Seed.
 set (d:=lowD k 3). set (r:=due k 0).
 pose proof (root_date k K) as F.
 destruct (seed_ready k C u m B K F Seed) as [Range Ready].
 pose proof (room_past k C K F). pose proof (proj1 (turn_spec k K)).
 assert (J:u<q) by (unfold q;lia). set (t:=q-u).
 split.
 { exists u,m,B. split;[exact Seed|]. split;[exact J|]. unfold lastRearB. rewrite Eq0. reflexivity. }
 assert (D:u+t=q) by (unfold t;lia).
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 destruct (run_kept (onRoot n) d r u m R z y B q t (root_split n)
   (root_walker n K) V Rap L Ready Start Old ltac:(lia))
   as (T & w & mid & Path & At & I).
 destruct (Ready t) as (M & Fit & Force & Digit & Land).
 rewrite D in M,Fit,Force,Digit,Land,At,I.
 destruct (turn_kept _ _ _ _ _ _ _ V Rap L Land I M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 pose proof (root_split n T q w mid Y pre At Eq) as A.
 change (walks (dP d) (rowIn d r q) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 exists mid. split;[exact (evstep_trans _ _ _ _ Begin Path)|].
 exists Y,pre,T1,post. split;[exact A|]. split;[exact Act|].
 change (runsZ (upperP k) post T1=trailRuns (previousGaps k q)
      (putRear d r q (savedCount d r u m t) (rearAfter d r u m t B))) in Out.
 unfold lastRearB. fold k. rewrite Eq0. fold q t d r.
 cbn [rearAfter]. rewrite D. exact Out.
Qed.
End lin3xi2_rear.

Module lin3xi2_shift.
(* The definitions of lin3e787_shift with the bottom a variable. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e9_ret lin3e20_asc lin3e20_zone lin3e223_place lin3e525_bridge lin3e526_path lin3e673_left
 lin3e540_touch lin3e700_space lin3e223_cycle lin3e224_rear lin3e91_chain lin3e699_guard lin3e699_bound lin3e669_entry lin3e696_law lin3e671_law
 lin3e712_rest lin3e716_rise lin3e786_fields lin3xi2_seed lin3xi2_rear.
Local Opaque upperP lastTurn lastRearB previousGaps.
Definition atFailureB n U c :=
 let k:=level n in let q:=lastTurn k in
 rootRear k q (lastRearB k U) /\ partialSpace n q /\
 ~ gates k (20+8*(q+2)) (3+2*(q+2)) /\ lin3e787_shift.beforeShift n q (lastRearB k U) c.
Theorem visit_shiftB n U c :
 let k:=level n in let q:=lastTurn k in
 6<=k -> lastVisitB n U c ->
 exists dst,c -[tm]->+ dst /\ lin3e787_shift.beforeShift n q (lastRearB k U) dst.
Proof.
 intros k q K (R & z & T & post & H & W & Out).
 fold k q in H,W,Out. unfold onRoot in H.
 pose proof (proj1 (room_to_cross n K)) as L. fold k q in L.
 pose proof H as A. unfold freeAt in A. fold k in A. rewrite (proj2 (Nat.ltb_ge _ _) L) in A.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as Next.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDate in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n (Fb1R (S n)) q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 unfold denZ in Gap. rewrite Out in Gap.
 eexists. split;[exact Run|]. split;[exact Next|].
 exists s,x,Bs,b,R0. exact (conj C (conj Ge (conj B (conj Gap eq_refl)))).
Qed.
Theorem root_failureB n U c :
 let k:=level n in 6<=k -> rootCase k (rootDate k) -> atRootB n U c ->
 exists dst,c -[tm]->+ dst /\ atFailureB n U dst.
Proof.
 intros k K Choice A.
 destruct (root_visitB n U c K Choice A) as (Rear & mid & Run & Visit).
 destruct (visit_shiftB n U mid K Visit) as (dst & Step & At).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Step)|].
 pose proof (room_to_cross n K) as Room. fold k in Room.
 split;[exact Rear|]. split;[exact Room|]. split;[|exact At].
 intro Bad. pose proof (proj1 Room) as L. fold k in L.
 pose proof (proj1 (gates_exact k (lastTurn k) K ltac:(lia)) Bad) as E.
 rewrite (proj1 (proj2 (turn_spec k K))) in E. discriminate.
Qed.
End lin3xi2_shift.

Module lin3xi2_site.
(* The site of lin3e787_site with the bottom a variable. *)
Import lin3e221_loop lin3r_rules lin3e700_space lin3e699_guard lin3e696_law lin3e671_law lin3e716_rise lin3e786_fields lin3xi2_seed lin3xi2_rear
 lin3e221_blocks lin3e720_second lin3e730_pass lin3e786_switch lin3e787_shift lin3xi2_shift lin3e787_stop lin3e787_pair.
Local Opaque lin3e223_place.upperP lastTurn lastRearB lin3e712_rest.previousGaps secondToll pairSite beforeShift.
Definition siteB n U dst :=
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 rootRear k q (lastRearB k U) /\
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\
 lin3e787_site.selected n q (lastRearB k U) mode dst.
Theorem root_siteB n U c :
 let k:=level n in 6<=k -> rootCase k (rootDate k) -> atRootB n U c ->
 exists dst,c -[tm]->+ dst /\ siteB n U dst.
Proof.
 intros k K Choice H.
 destruct (root_failureB n U c K Choice H) as (mid & Run & Rear & Room & _ & At).
 pose proof (stop_exact k _ K eq_refl) as Which.
 destruct (lin3e787_site.select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run P)|].
 exact (conj Rear (conj Which End)).
Qed.
End lin3xi2_site.
