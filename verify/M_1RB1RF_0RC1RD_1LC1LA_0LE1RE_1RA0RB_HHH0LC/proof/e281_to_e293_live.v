(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e224_to_e483_uniform e227_to_e335_child
 e227_to_e610_mature e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e250_to_e282_funded
 e264_to_e297_weight e267_to_e581_range e279_to_h90_tick e27_to_e38_up e293_to_e347_tail e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow
 e74_to_e196_spill e84_to_zq_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e281_timing.
Import lin3e263_age lin3e263_scheme lin3e263_rule lin3e277_rows lin3e281_clear.
Lemma time_moves mode Q :
 fullAt Q=true -> fullAt (upperTime mode Q)=true ->
 upperTime mode (Q+1)=upperTime mode Q+1.
Proof.
 unfold fullAt. rewrite !Nat.eqb_eq. intros H U. apply next_full;[exact H|].
 destruct (le_dec (omitted mode) (Q/4));[assumption|].
 unfold upperTime in U. replace (Q/4-omitted mode) with 0 in U by lia. discriminate.
Qed.
Local Opaque lin3e280_gap.coin empty_row lin3e258_forecast.forecast.
Theorem retained_dates ds ss mode Q top r a :
 timed ds ss mode Q top -> stop_checks ds mode Q r top ->
 timed ds (cleared ds ss r a) mode (Q+1) (empty_top top a).
Proof.
 assert (Aux:forall ds ss mode Q top x r,
   timed ds ss mode Q top -> stop_checks ds mode Q x top ->
   timed ds (cleared ds ss r a) mode (Q+1) (empty_top top a)).
 { clear ds ss mode Q top r. induction ds as [|d ds IH];intros ss mode Q top x r T H;[contradiction|].
   destruct ss as [|s t];[contradiction|].
   destruct T as (A & T). destruct H as (C & _ & B).
   split;[exact (empty_dated _ _ _ _ _ _ A C)|].
   destruct ds as [|f ds].
   - destruct T as (-> & <-). split;[reflexivity|apply empty_fields].
   - cbn [cleared]. rewrite (time_moves _ _ C (proj1 B)).
     exact (IH _ _ _ _ _ _ T B). }
 exact (Aux _ _ _ _ _ r r).
Qed.
End lin3e281_timing.

Module lin3e282_links.
Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e263_age lin3e38_up lin3e257_budget lin3e273_local lin3e257_free lin3e257_link
 lin3e280_gap lin3e259_linked lin3e257_counts lin3e263_tick lin3e259_shape lin3e281_clear lin3e273_lift lin3e282_row lin3e258_scale.
Local Opaque forecast lin3e257_gate.outR lin3e9_unit.KR payable lin3e230_cost.thirdGap lin3e259_origin.recover empty_row last_test.
Theorem tower_links d ds mode Q r top s t a :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 timed (d::ds) (s::t) mode Q top ->
 stop_checks (d::ds) mode Q r top ->
 top_reserve (d::ds) a ->
 let out:=cleared (d::ds) (s::t) r a in
 TInv (d::ds) out /\ match out with []=>False | st::_=>begins st r end.
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t D K T F X B Z0.
 - destruct X as (A & -> & <-).
   cbn [stop_checks valueAt] in B. destruct B as (C & L & V).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   pose proof (proj1 (paid_room _ _ _ _ _ _ (proj1 D) (proj1 T) F L)) as R.
   destruct (row_link d r _ a (proj1 D) (proj1 T) F R Z0) as (I0 & Hd).
   split;[exact (conj I0 (conj I I))|exact Hd].
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (proj1 (linked_summary d f s u r (proj1 D) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   rewrite P,M in E.
   cbn [stop_checks valueAt] in B. rewrite E in B.
   destruct B as (C & L & V).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   pose proof (paid_forecast d f rs G g gf z u r (proj1 D) J (proj1 T) F Init L) as W.
   rewrite <-W in Init.
   destruct (IH f (older mode) (upperTime mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y V Z0)
      as (T1 & Hd1).
   destruct (paid_room _ _ _ _ _ _ (proj1 D) (proj1 T) F L) as (R & Z & Fund & _ & Cap).
   set (s:=(rs,G,Some g,Some gf)) in *.
   destruct (row_link d r s (coin d r s) (proj1 D) (proj1 T) F R Cap) as (I0 & Hd).
   pose proof (proj2 (routed d f rs G g gf z r _ (proj1 D) J Init F R
      (proj1 (proj2 (proj2 Fund))))) as Link. rewrite Z in Link.
   split;[|exact Hd]. split;[exact I0|]. split;[|exact T1].
   cbn [cleared] in Hd1 |- *. apply (outgoing_link d f ds _ _ _ (forecast d r (brief s)) J).
   + exact (Link I0).
   + exact Hd1.
Qed.
End lin3e282_links.

Module lin3e282_reserve.
Import lin3e213_train lin3e214_end lin3e216_room lin3e233_train lin3e247_paid lin3e41_tow lin3e38_lvl lin3e279_rows lin3e20_zone lin3e227_room
 lin3e282_row lin3e42_fast lin3e93_sweep.
Local Opaque lin3e9_unit.KR lin3e34_tr.B0of lin3e35_kap.PK.
Lemma funded_size d p v a :
 let P:=dP d in let f:=size5 (S (Pnx P)) p in
 LvD d -> RegA P -> (p4 (v+f)<=Z.of_N (a-2))%Z -> reserve d a.
Proof.
 intros P f D A B. apply large_B0;[exact A| |].
 - destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & U & _). lia.
 - assert (Q:S (S (S (S (S (S (P+P))))))<=v+f) by (unfold f,size5,z3,Pnx;lia).
   pose proof (compare_p4 _ _ Q) as H. rewrite !fourS,p4plus in H.
   pose proof (four_pos P). fold P. nia.
Qed.
Local Opaque size5 Pnx.
Theorem funded_top d t ka i p v a :
 3<=ka -> dP d=PL ka i -> TowD (d::t) ->
 (p4 (v+size5 (child_size (d::t)) p)<=Z.of_N (a-2))%Z ->
 top_reserve (d::t) a.
Proof.
 revert d i. induction t as [|e t IH];intros d i K E D B.
 - refine (funded_size d p v a (proj1 D) _ B).
   rewrite E. exact (regA_PL ka i K).
 - refine (IH e (S i) K _ (proj2 (proj2 D)) B).
   rewrite (proj1 (proj1 (proj2 D))),E. reflexivity.
Qed.
End lin3e282_reserve.

Module lin3e282_live.
Import lin3e247_paid lin3e277_rows lin3e258_forecast lin3e41_tow lin3e259_block lin3e263_scheme lin3e263_age lin3r_rules lin3b2_rle lin3e38_up
 lin3e227_relay lin3e257_budget lin3e279_rows lin3e235_link lin3e20_zone lin3e280_gap lin3e280_walk lin3e38_k2 lin3e223_cycle lin3e257_measured
 lin3e221_loop lin3e281_timing lin3e282_links lin3e282_reserve lin3e263_live lin3e281_clear lin3e282_funded lin3e93_sweep.
Local Opaque coin forecast lin3e9_unit.KR Pnx balanceAt rebuild.
Theorem rejoin n N l w f ds s t A b Q top span v c :
 let ka:=level n in let d:=lowD ka w in let tower:=d::f::ds in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 let r':=forecast d r (brief s) in
 2<=A -> TowD tower -> TInv tower (s::t) -> Firstd d r (rsOf s) ->
 timed tower (s::t) mode Q top -> stop_checks tower mode Q r top ->
 (exists a R, residue (f::ds) span v R /\ (2<=a)%N /\
   (p4 (v+size5 (child_size (f::ds)) span)<=Z.of_N (a-2))%Z /\
   resumed n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l
    (rebuild (f::ds) t r' a R) s (coin d r s) c) ->
 exists a R dst, residue tower span v R /\ (2<=a)%N /\ c -[tm]->+ dst /\
   LiveInv n N l R tower A 1 b (Q+1) (empty_top top a) dst.
Proof.
 intros ka d tower mode r r' HA D H F X B
   (a & R & E & G & Price & _ & _ & mid & dst & token & _ & Run & Move & End).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (funded_top d (f::ds) ka 1 span v a K eq_refl D Price) as Cap.
 pose proof (proj1 (tower_links d (f::ds) mode Q r top s t a D (hres2_K ka K) H F X B Cap)) as U.
 pose proof (retained_dates tower (s::t) mode Q top r a X B) as Z0.
 exists a,R,dst. split;[exact E|]. split;[exact G|].
 split;[exact (progress_trans _ _ _ _ Run Move)|].
 refine (enter_live n N l R (ka+5) (ka+6) w (f::ds)
   (cleared tower (s::t) r a) A 1 b (Q+1) _ dst D Z0 _).
 split;[exact U|].
 replace (pairsAt A (Q+1)) with (fourMore (pairsAt A Q)) by (unfold fourMore,pairsAt;lia).
 replace (indexAt A (Q+1)) with (nextEight (indexAt A Q)) by
   (clear - HA;unfold indexAt,nextEight,pairsAt;lia).
 replace (waitingAt A (Q+1)) with (twoExtra (waitingAt A Q)) by
   (clear - HA;unfold waitingAt,twoExtra;lia).
 split;[exact (proj1 End)|].
 change (Relay n N (fourMore (pairsAt A Q)) (nextEight (indexAt A Q)) (twoExtra (waitingAt A Q)) l
   (den (runsZ (dP d) (zoneT tower (cleared tower (s::t) r a) []) R) 0inf) dst).
 rewrite <-(installed_zone d (f::ds) _ R D),installed. exact (proj2 End).
Qed.
End lin3e282_live.

Module lin3e282_turn.
Import lin3e277_rows lin3e277_live lin3e258_forecast lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e279_suffix
 lin3e263_age lin3r_rules lin3e38_up lin3e279_rows lin3e137_cnt lin3e228_loop lin3e264_step lin3e255_base lin3e41_fin lin3e280_walk lin3e259_linked
 lin3e257_counts lin3e263_tick lin3e38_k2 lin3e223_cycle lin3e257_measured lin3e259_shape lin3e270_complete lin3e221_loop lin3e279_law lin3e263_live
 lin3e281_clear lin3e282_funded lin3e282_live.
Local Opaque cntA lin3e9_unit.KR lin3e20_zone.Pnx lin3e273_local.payable forecast buildAt lin3e259_origin.recover lin3e227_relay.balanceAt.
Theorem turn_rejoin n irr l Rt w0 x u y a j w A b Q top span gap v c mid look :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka w0 in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> train_room (child_size (layout d f p b Q)) span gap v ->
 window ka (indexAt A Q) (waitingAt A Q) look ->
 2*pairsAt A (Q+1)<=N -> stop_turn ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top mid ->
 sent_turn n N l d f p A b Q top span gap v c ->
 let tower:=layout d f p b Q in
 exists token R dst, residue tower span v R /\ (2<=token)%N /\ c -[tm]->+ dst /\
   LiveInv n N l R tower A 1 b (Q+1) (empty_top top token) dst.
Proof.
 intros ka N d f p HA Tr W L B H S0 tower. unfold tower.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (J:2*pairsAt A Q<=N) by (clear - L;unfold pairsAt in *;lia).
 pose proof (level_profile (S n) irr Q A b a j w w0 x u y J) as D.
 cbv zeta in D. replace (S n+3) with ka in D by (unfold ka,level;lia).
 unfold compactInv,LiveInv in H. unfold sent_turn in S0. fold ka in S0 |- *.
 set (ds:=layout d f p b Q) in *.
 set (r:=currentR ka A Q) in *.
 set (ss:=buildAt ds (established A 1 b) Q r top) in *.
 change (timed ds ss (established A 1 b) Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss mid) in H.
 destruct H as (X & T & Al & R).
 unfold stop_turn in B. fold ds r in B.
 unfold ds,layout in D,B,X,T. fold ka d f p in D.
 destruct ss as [|s t];[contradiction|].
 pose proof X as Dates. pose proof B as Checks. destruct X as [C Y]. destruct t as [|z t];[contradiction|].
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 destruct (link_exists _ _ _ _ _ _ (proj1 (proj2 D)) T) as (u0 & Init).
 pose proof (proj1 (linked_summary d f s u0 r (proj1 D) (hres2_K ka K) (proj1 Init) F)) as E.
 destruct (proj2 C) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
 rewrite P,M in E. cbn [stop_checks valueAt] in B. rewrite E in B.
 destruct B as (Clock & Pay & _).
 destruct (full_form _ _ _ C Clock) as (rs & G & g & gf & ->).
 refine (rejoin n N l w0 f (map p (seq 0 (extraCount b Q))) _ (z::t) A b Q top span v c
   HA D T F Dates Checks _).
 refine (funded_restart n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l w0 f
   (map p (seq 0 (extraCount b Q))) rs G g gf z t span gap v c look Tr
   (proj1 R) (proj1 (proj2 (proj2 R))) _ W Al Pay S0).
 clear - L. unfold fourMore,pairsAt in *. lia.
Qed.
End lin3e282_turn.

Module lin3e282_join.
Import lin3e277_live lin3e255_depth lin3e259_block lin3e264_layout lin3e268_profile lin3e273_turn lin3e279_suffix lin3r_rules lin3b2_rle lin3e279_rows
 lin3e137_cnt lin3e228_loop lin3e264_step lin3e41_fin lin3e280_walk lin3e255_run lin3e257_measured lin3e273_depth lin3e221_loop lin3e277_block
 lin3e264_forecast lin3e279_law lin3e263_live lin3e281_clear lin3e282_turn.
Definition RejoinBlock q :=
 forall n irr l Rt w0 x u y a j w A b Q top c look i span gap v,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka w0 in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=predict i ka d f p A b Q top in
 i<q -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i+1)<=N -> fees i ka d f p A b Q top ->
 stop_turn ka d f p A b (Q+i) z ->
 compactInv n N l Rt d f p A b Q top c ->
 train_room (child_size (layout d f p b (Q+i))) span gap v ->
 den Rt 0inf=train_suffix span gap v ->
 exists token R dst, let ds:=layout d f p b (Q+i) in
   residue ds span v R /\ (2<=token)%N /\ c -[tm]->+ dst /\
   LiveInv n N l R ds A 1 b (Q+i+1) (empty_top z token) dst.
Local Opaque compactInv predict stopped_turn fees stop_turn cntA train_room LiveInv.
Lemma rejoin_one : RejoinBlock 1.
Proof.
 intros n irr l Rt w0 x u y a j w A b Q top c look i span gap v ka N d f p z
    I0 B L W V J F T H R E.
 subst z. replace i with 0 in * by lia. rewrite Nat.add_0_r in J,T,R |- *.
 assert (Bound:2*pairsAt A Q<=N) by (clear - J;unfold pairsAt in *;lia).
 destruct (level_stop n irr l Rt w0 x u y a j w A b Q top c Bound T H)
   as (odd & Run & Stop).
 destruct (turn_send n N l Rt d f p A b Q top span gap v odd R E Stop)
   as (send & Move & Sent).
 destruct (turn_rejoin n irr l Rt w0 x u y a j w A b Q top span gap v send c look
   B R V J T H Sent) as (token & right & dst & Z0 & G & Walk & End).
 exists token,right,dst. split;[exact Z0|]. split;[exact G|].
 exact (conj (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run Move) Walk) End).
Qed.
Theorem rejoin_compose h q :
 Block h -> RejoinBlock h -> RejoinBlock q -> RejoinBlock (h+q).
Proof.
 intros H F G n irr l Rt v x u y a j w A b Q top c look i span gap V ka N d f p z L B C D W J M S0 T R E.
 destruct (Nat.lt_ge_cases i h) as [Small|Large].
 - exact (F n irr l Rt v x u y a j w A b Q top c look i span gap V Small B C D W J M S0 T R E).
 - subst z. set (t:=i-h). replace i with (h+t) in W,J,M,S0,R |- * by (unfold t;lia).
   rewrite predict_add,Nat.add_assoc in S0 |- *. rewrite Nat.add_assoc in J,R.
   destruct (split_fees h t ka d f p A b Q top M) as [M1 M2].
   assert (W1:window ka (indexAt A Q) (waitingAt A Q) (h-1+look))
     by (eapply window_shrink;[exact W|lia|lia]).
   assert (J1:2*pairsAt A (Q+h)<=N) by (unfold pairsAt in *;lia).
   destruct (H n irr l Rt v x u y a j w A b Q top c look B C D W1 J1 M1 T)
      as (mid & Run & I0).
   assert (W2:window ka (indexAt A (Q+h)) (waitingAt A (Q+h)) (t+look)).
   { replace (indexAt A (Q+h)) with (indexAt A Q+8*h) by (unfold indexAt,pairsAt;lia).
     replace (waitingAt A (Q+h)) with (waitingAt A Q+2*h) by (unfold waitingAt;lia).
     apply window_tail;[rewrite Nat.add_assoc;exact W|lia]. }
   destruct (G n irr l Rt v x u y a j w A b (Q+h) _ mid look t span gap V ltac:(unfold t;lia)
      B ltac:(lia) D W2 J M2 S0 I0 R E) as (token & right & dst & Z0 & Ge & Short & End).
   exists token,right,dst. split;[exact Z0|]. split;[exact Ge|]. exact (conj (progress_trans _ _ _ _ Run Short) End).
Qed.
Definition RejoinDepthInv depth := StopDepthInv depth /\ RejoinBlock (turns depth).
Theorem rejoin_successor depth :
 3<=depth -> RejoinDepthInv depth -> RejoinDepthInv (S depth).
Proof.
 intros D [B H]. split;[exact (stop_successor depth D B)|].
 rewrite double_turns by exact D. exact (rejoin_compose _ _ (proj1 B) H H).
Qed.
Theorem rejoin_induction depth : 3<=depth -> RejoinDepthInv depth.
Proof.
 intro D. induction D;[exact (conj (stop_induction 3 (le_n _)) rejoin_one)|apply rejoin_successor;assumption].
Qed.
End lin3e282_join.

Module lin3e293_reserve.
Import lin3e213_train lin3e214_end lin3e216_room lin3e41_tow lin3e38_lvl lin3e279_rows lin3e20_zone lin3e227_room lin3e282_row lin3e42_fast
 lin3e93_sweep.
Local Opaque lin3e9_unit.KR lin3e34_tr.B0of lin3e35_kap.PK.
Lemma direct_size d p a :
 let P:=dP d in let f:=S (Pnx P) in
 LvD d -> RegA P -> (p4 (p+f)<=Z.of_N (a-2))%Z -> reserve d a.
Proof.
 intros P f D A B. apply large_B0;[exact A| |].
 - destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & U & _). lia.
 - assert (Q:S (S (S (S (S (S (P+P))))))<=p+f) by (unfold f,Pnx;lia).
   pose proof (compare_p4 _ _ Q) as H. rewrite !fourS,p4plus in H.
   pose proof (four_pos P). fold P. nia.
Qed.
Local Opaque lin3e247_paid.size5 Pnx.
Theorem direct_top d t ka i p a :
 3<=ka -> dP d=PL ka i -> TowD (d::t) ->
 (p4 (p+child_size (d::t))<=Z.of_N (a-2))%Z ->
 top_reserve (d::t) a.
Proof.
 revert d i. induction t as [|e t IH];intros d i K E D B.
 - refine (direct_size d p a (proj1 D) _ B).
   rewrite E. exact (regA_PL ka i K).
 - refine (IH e (S i) K _ (proj2 (proj2 D)) B).
   rewrite (proj1 (proj1 (proj2 D))),E. reflexivity.
Qed.
End lin3e293_reserve.

Module lin3e293_live.
Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e259_block lin3e263_scheme lin3e263_age lin3r_rules lin3b2_rle lin3e38_up lin3e227_relay
 lin3e257_budget lin3e235_link lin3e20_zone lin3e280_gap lin3e38_k2 lin3e223_cycle lin3e257_measured lin3e221_loop lin3e281_timing lin3e282_links
 lin3e263_live lin3e281_clear lin3e282_funded lin3e293_unwind lin3e293_reserve.
Local Opaque coin forecast lin3e9_unit.KR Pnx balanceAt rebuild.
Theorem direct_rejoin n N l w f ds s t A b Q top p answer c :
 let ka:=level n in let d:=lowD ka w in let tower:=d::f::ds in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 let r':=forecast d r (brief s) in
 2<=A -> TowD tower -> TInv tower (s::t) -> Firstd d r (rsOf s) ->
 timed tower (s::t) mode Q top -> stop_checks tower mode Q r top ->
 (exists R mid, rebuilt_tail (f::ds) p answer R /\ c -[tm]->+ mid /\
   resumed n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l
    (rebuild (f::ds) t r' (snd answer) R) s (coin d r s) mid) ->
 exists R dst, rebuilt_tail tower p answer R /\ c -[tm]->+ dst /\
   LiveInv n N l R tower A 1 b (Q+1) (empty_top top (snd answer)) dst.
Proof.
 intros ka d tower mode r r' HA D H F X B
   (R & send & (E & G & Price) & Path & _ & _ & mid & dst & token & _ & Run & Move & End).
 set (a:=snd answer) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (direct_top d (f::ds) ka 1 p a K eq_refl D Price) as Cap.
 pose proof (proj1 (tower_links d (f::ds) mode Q r top s t a D (hres2_K ka K) H F X B Cap)) as U.
 pose proof (retained_dates tower (s::t) mode Q top r a X B) as Z0.
 exists R,dst. split;[exact (conj E (conj G Price))|].
 split;[exact (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run Move))|].
 refine (enter_live n N l R (ka+5) (ka+6) w (f::ds)
   (cleared tower (s::t) r a) A 1 b (Q+1) _ dst D Z0 _).
 split;[exact U|].
 replace (pairsAt A (Q+1)) with (fourMore (pairsAt A Q)) by (unfold fourMore,pairsAt;lia).
 replace (indexAt A (Q+1)) with (nextEight (indexAt A Q)) by
   (clear - HA;unfold indexAt,nextEight,pairsAt;lia).
 replace (waitingAt A (Q+1)) with (twoExtra (waitingAt A Q)) by
   (clear - HA;unfold waitingAt,twoExtra;lia).
 split;[exact (proj1 End)|].
 change (Relay n N (fourMore (pairsAt A Q)) (nextEight (indexAt A Q)) (twoExtra (waitingAt A Q)) l
   (den (runsZ (dP d) (zoneT tower (cleared tower (s::t) r a) []) R) 0inf) dst).
 rewrite <-(installed_zone d (f::ds) _ R D),installed. exact (proj2 End).
Qed.
End lin3e293_live.
