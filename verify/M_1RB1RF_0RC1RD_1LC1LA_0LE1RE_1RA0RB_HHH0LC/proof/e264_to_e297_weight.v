(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import e17_to_f74_low e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e232_to_e493_land e235_to_e538_residue
 e239_to_e506_start e246_to_i25_sizes e252_to_e391_range e267_to_e581_range e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e292_account_to_send
 e30_to_e40_chk e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow e74_to_e196_spill e84_to_zq_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e264_forecast.
Import lin3e264_step.
Local Open Scope nat_scope.
Fixpoint predict (q:nat) ka d f profile A b Q top {struct q} :=
 match q with
 | 0 => top
 | S p => predict p ka d f profile A b (Q+1) (advanceTop ka d f profile A b Q top)
 end.
Local Opaque advanceTop.
Lemma predict_add p q ka d f profile A b Q top :
 predict (p+q) ka d f profile A b Q top =
 predict q ka d f profile A b (Q+p) (predict p ka d f profile A b Q top).
Proof.
 revert Q top. induction p as [|p IH];intros Q top.
 - rewrite Nat.add_0_r. reflexivity.
 - cbn [Nat.add predict]. replace (Q+S p) with (Q+1+p) by lia. apply IH.
Qed.
End lin3e264_forecast.

Module lin3e273_turn.
Import lin3r_rules lin3e41_fin lin3e263_age lin3e259_block lin3e273_action lin3e221_loop lin3e228_loop lin3e264_layout lin3e264_step lin3e264_forecast
 lin3e273_relay lin3e257_measured lin3e268_profile lin3e137_cnt lin3e270_complete.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fees q ka d f p A b Q top :=
 forall i,i<q ->
 let j:=Q+i in
 permitted (layout d f p b j) (p (extraCount b j)) (established A 1 b) j
    (currentR ka A j) (predict i ka d f p A b Q top).
Local Opaque predict permitted.
Lemma split_fees h q ka d f p A b Q top :
 fees (h+q) ka d f p A b Q top ->
 fees h ka d f p A b Q top /\
 fees q ka d f p A b (Q+h) (predict h ka d f p A b Q top).
Proof.
 intro H. split;intros i L.
 - apply H. lia.
 - specialize (H (h+i) ltac:(lia)). cbv zeta in H |- *.
   rewrite predict_add,Nat.add_assoc in H. exact H.
Qed.
Local Opaque cntA higher.
Local Transparent predict.
Lemma paid_turn n irr l Rt v x u y a j w A b Q top c look :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> 16*b<=Q -> window ka (indexAt A Q) (waitingAt A Q) look ->
 2*pairsAt A (Q+1)<=N -> fees 1 ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->+ dst /\
 compactInv n N l Rt d f p A b (Q+1) (predict 1 ka d f p A b Q top) dst.
Proof.
 intros ka N d f p B S0 W J G H.
 pose proof (level_profile (S n) irr (Q+1) A b a j w v x u y J) as D.
 cbv zeta in D. replace (S n+3) with ka in D by (unfold ka,level;lia).
 fold d f p in D.
 pose proof (layout_next d f p A b Q S0) as E. rewrite <-E in D.
 specialize (G 0 (le_n 1)). cbv zeta in G. rewrite Nat.add_0_r in G.
 destruct (live_action n N l Rt (ka+5) (ka+6) v (f::map p (seq 0 (extraCount b Q)))
   (p (extraCount b Q)) A 1 b Q top c look B D W J G H) as (_ & dst & U & M).
 exists dst. split;[exact U|]. unfold compactInv. rewrite <-E. exact M.
Qed.
End lin3e273_turn.

Module lin3e273_depth.
Import lin3r_rules lin3e41_fin lin3e259_block lin3e221_loop lin3e228_loop lin3e264_step lin3e255_depth lin3e255_run lin3e264_forecast
 lin3e257_measured lin3e268_profile lin3e137_cnt lin3e273_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Block q :=
 forall n irr l Rt v x u y a j w A b Q top c look,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A (Q+q)<=N -> fees q ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->+ dst /\
 compactInv n N l Rt d f p A b (Q+q) (predict q ka d f p A b Q top) dst.
Lemma single_block : Block 1.
Proof.
 intros n irr l Rt v x u y a j w A b Q top c look ka N d f p B L _.
 exact (paid_turn n irr l Rt v x u y a j w A b Q top c look B L).
Qed.
Local Opaque fees predict cntA compactInv.
Theorem compose_blocks h q :
 0<h -> 0<q -> Block h -> Block q -> Block (h+q).
Proof.
 intros C D H I0 n irr l Rt v x u y a j w A b Q top c look ka N d f p B L U W R G T.
 destruct (split_fees h q ka d f p A b Q top G) as [G1 G2].
 assert (W1:window ka (indexAt A Q) (waitingAt A Q) (h-1+look))
    by (eapply window_shrink;[exact W|lia|lia]).
 assert (W2:window ka (indexAt A (Q+h)) (waitingAt A (Q+h)) (q-1+look)).
 { replace (indexAt A (Q+h)) with (indexAt A Q+8*h) by (unfold indexAt,pairsAt;lia).
   replace (waitingAt A (Q+h)) with (waitingAt A Q+2*h) by (unfold waitingAt;lia).
   apply window_tail;[replace (h+(q-1+look)) with (h+q-1+look) by lia;exact W|lia]. }
 rewrite predict_add,Nat.add_assoc. rewrite Nat.add_assoc in R.
 assert (J:2*pairsAt A (Q+h)<=N) by (unfold pairsAt in *;lia).
 destruct (H n irr l Rt v x u y a j w A b Q top c look B L U W1 J G1 T)
    as (mid & P & St).
 destruct (I0 n irr l Rt v x u y a j w A b (Q+h) _ mid look B ltac:(lia) U W2 R G2 St)
    as (dst & P' & End).
 exists dst. exact (conj (progress_trans _ _ _ _ P P') End).
Qed.
Theorem all_blocks q : 0<q -> Block q.
Proof.
 induction q as [|q IH];[lia|]. intro H. destruct q as [|q];[exact single_block|].
 exact (compose_blocks 1 (S q) (le_n _) ltac:(lia) single_block (IH ltac:(lia))).
Qed.
Definition MixedDepthInv depth := Block (turns depth).
Theorem mixed_successor depth :
 3<=depth -> MixedDepthInv depth -> MixedDepthInv (S depth).
Proof.
 intros D H. unfold MixedDepthInv. rewrite double_turns by exact D.
 assert (P:0<turns depth) by (unfold turns;pose proof (Nat.pow_nonzero 2 (depth-3) ltac:(lia));lia).
 exact (compose_blocks _ _ P P H H).
Qed.
End lin3e273_depth.

Module lin3e277_block.
Import lin3r_rules lin3e221_loop lin3e259_block lin3e264_step lin3e268_profile lin3e257_measured lin3e137_cnt lin3e41_fin lin3e255_depth
 lin3e264_forecast lin3e273_turn lin3e273_depth lin3e228_loop lin3e277_live lin3e255_run.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ShortBlock q :=
 forall n irr l Rt v x u y a j w A b Q top c look i,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let z:=predict i ka d f p A b Q top in
 i<q -> 2<=A -> 16*b<=Q -> 2<=look ->
 window ka (indexAt A Q) (waitingAt A Q) (i+look) ->
 2*pairsAt A (Q+i)<=N -> fees i ka d f p A b Q top ->
 stop_turn ka d f p A b (Q+i) z ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->+ dst /\ stopped_turn n N l Rt d f p A b (Q+i) z dst.
Local Opaque cntA compactInv stop_turn stopped_turn fees.
Lemma first_turn : ShortBlock 1.
Proof.
 intros n irr l Rt v x u y a j w A b Q top c look i ka N d f p z L _ _ _ _ J _ B H.
 subst z. replace i with 0 in * by lia. rewrite Nat.add_0_r in J,B |- *.
 exact (level_stop n irr l Rt v x u y a j w A b Q top c J B H).
Qed.
Local Opaque predict.
Theorem short_compose h q :
 Block h -> ShortBlock h -> ShortBlock q -> ShortBlock (h+q).
Proof.
 intros H F G n irr l Rt v x u y a j w A b Q top c look i ka N d f p z L B C D W J M S0 T.
 destruct (Nat.lt_ge_cases i h) as [Small|Large].
 - exact (F n irr l Rt v x u y a j w A b Q top c look i Small B C D W J M S0 T).
 - subst z. set (t:=i-h). replace i with (h+t) in W,J,M,S0 |- * by (unfold t;lia).
   rewrite predict_add,Nat.add_assoc in S0 |- *. rewrite Nat.add_assoc in J.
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
   destruct (G n irr l Rt v x u y a j w A b (Q+h) _ mid look t ltac:(unfold t;lia)
      B ltac:(lia) D W2 J M2 S0 I0) as (dst & Short & End).
   exists dst. exact (conj (progress_trans _ _ _ _ Run Short) End).
Qed.
Definition StopDepthInv depth := MixedDepthInv depth /\ ShortBlock (turns depth).
Theorem stop_successor depth :
 3<=depth -> StopDepthInv depth -> StopDepthInv (S depth).
Proof.
 intros D [B H]. split;[exact (mixed_successor depth D B)|].
 rewrite double_turns by exact D. exact (short_compose _ _ B H H).
Qed.
Theorem stop_induction depth : 3<=depth -> StopDepthInv depth.
Proof.
 intro D. induction D;[exact (conj single_block first_turn)|apply stop_successor;assumption].
Qed.
End lin3e277_block.

Module lin3e295_lift.
Import lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e263_age lin3e38_up lin3e257_budget lin3e259_origin lin3e259_index lin3e263_rule
 lin3e259_linked lin3e259_shape lin3e258_scale lin3e288_class lin3e288_lifts lin3e294_gate lin3e290_peak lin3e287_orbit lin3e257_jump.
Local Open Scope nat_scope.
Definition prior_income d mode Q r := incoming d 0 (countAt mode Q) r.
Fixpoint lower_sizes n (D:nat->ldat) mode Q r i {struct n} :=
 match n with
 | 0=>True
 | S k=>fits_at (D 0) mode Q r (S i) /\
    lower_sizes k (fun j=>D (S j)) (older mode) (upperTime mode Q)
         (prior_income (D 0) mode Q r) (i/4)
 end.
Fixpoint summit n (D:nat->ldat) mode Q r i {struct n} :=
 match n with
 | 0=>affineAt (D 0) r i
 | S k=>summit k (fun j=>D (S j)) (older mode) (upperTime mode Q)
         (prior_income (D 0) mode Q r) (i/4)
 end.
Lemma upper_add mode Q i :
 clockAt Q=0 -> omitted mode<=Q/4 ->
 upperTime mode (Q+i)=upperTime mode Q+i/4.
Proof.
 unfold upperTime,clockAt. intros C L.
 assert (H:(Q+i)/4=i/4+Q/4).
 { replace (Q+i) with (i+Q/4*4) by (pose proof (Nat.div_mod Q 4 ltac:(lia));lia).
   rewrite Nat.div_add by lia. reflexivity. }
 lia.
Qed.
Local Opaque incoming lin3e257_gate.outR affineAt.
Lemma income_step d f mode Q r i s u :
 LvD d -> LvD f -> fixedClass d -> ChD d f -> regular d -> gates d ->
 InvLd d s -> Firstd d r (rsOf s) -> betweenD d f s u ->
 dated mode Q (brief s) -> clockAt Q=0 -> fullAt (Q+i)=true ->
 fits_at d mode Q r (S i) ->
 prior_income d mode Q r=u /\
 rise d mode (Q+i) (affineAt d r i)=affineAt f u (i/4).
Proof.
 intros L V K J W G H F B A C Z0 Test.
 split.
 - pose proof (proj2 (linked_summary _ _ _ _ _ L K B F)) as R.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   rewrite P,M,C in R. exact R.
 - pose proof (proj2 (row_maximum _ _ _ _ _ _ _ _ L V K J H F B A W G) Test) as Paid.
   destruct (orbit d f s r u mode Q i L V K J H F B A C (fun j I0=>Paid j ltac:(lia)))
     as (t & T & R & U & [_ [P M]] & _).
   pose proof (proj2 (linked_summary _ _ _ _ _ L K U R)) as E.
   rewrite brief_phase in P. rewrite marker_brief in M.
   unfold fullAt in Z0. apply Nat.eqb_eq in Z0.
   rewrite P,M,Z0,balance_index in E by exact (proj1 (proj2 L)). exact E.
Qed.
End lin3e295_lift.

Module lin3e296_summit.
Import lin3e255_clock lin3e257_free lin3e259_linked lin3e257_counts lin3e258_scale lin3e287_orbit lin3e257_jump lin3e295_lift lin3e38_up lin3e41_tow
 lin3e263_age.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma top_unique d r u rs :
 length rs=1 -> Firstd d r rs -> Firstd d u rs -> r=u.
Proof.
 destruct rs;[discriminate|]. intros _ [_ [_ E]] [_ [_ F]]. exact (eq_trans E (eq_sym F)).
Qed.
Local Opaque lin3e259_origin.incoming affineAt lin3e257_budget.betweenD TInv.
Theorem three_counter d f g s t top r v mode Q (D:nat->ldat) :
 D 0=d -> D 1=f -> D 2=g ->
 TowD [d;f;g] -> fixedClass d -> TInv [d;f;g] [s;t;top] ->
 Firstd d r (rsOf s) -> Firstd g v (rsOf top) -> length (rsOf top)=1 ->
 digit s=0 -> digit t=0 ->
 length (rsOf s)=countAt mode Q ->
 length (rsOf t)=countAt (older mode) (upperTime mode Q) ->
 summit 2 D mode Q r 15=v.
Proof.
 intros <- <- <- L K T F V Len A B M N.
 pose proof (proj1 (proj2 L)) as J.
 pose proof (proj1 (proj2 (proj2 (proj2 L)))) as J1.
 destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
 destruct (link_exists _ _ _ _ _ _ J1 (proj2 (proj2 T))) as (x & Init1).
 pose proof (proj2 (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) F)) as E.
 pose proof (proj2 (linked_summary _ _ _ _ _ (proj1 (proj2 (proj2 L))) (proj2 (proj2 (proj2 J)))
    (proj1 Init1) (initial_first _ _ _ _ _ J Init))) as E1.
 rewrite A,M in E. rewrite B,N in E1.
 cbn [summit]. unfold prior_income. rewrite E,E1.
 change (affineAt (D 2) x 0=v).
 rewrite affine_zero by exact (proj1 (proj2 (proj2 (proj2 (proj2 L))))).
 exact (top_unique _ _ _ _ Len (initial_first _ _ _ _ _ J1 Init1) V).
Qed.
End lin3e296_summit.

Module lin3e297_weight.
Import lin3e213_train lin3e216_room lin3e229_hit lin3e239_charge lin3e38_sz lin3e38_lvk lin3e39_sz lin3e42_fast lin3e20_zone lin3e16_child
 lin3e237_value lin3e257_div lin3e274_return lin3e233_middle lin3e292_price lin3e232_high lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.PEc lin3e27_merge.OGc lin3e27_law.CD.
Lemma narrow_read P x g G :
 let q:=S (Pnx P) in
 RegA P -> 0<=hitValue P x (Z.of_N g) ->
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) ->
 2*Z.of_N G<p4 q ->
 lin3e233_middle.middle q (reading P x g G).
Proof.
 intros q R H U V. pose proof (proj1 (proj1 R)) as L.
 unfold hitValue in H,U. pose proof (high_region _ _ ltac:(exact (Nat.le_trans 5 976 P ltac:(lia) L)) U) as M.
 pose proof (high_ceiling _ _ H) as D.
 unfold reading,price3,pc3,lin3e233_middle.middle. fold q in M,D |- *. rewrite fourS.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q,Pnx;lia)) as X. rewrite <-p4_eq in X. lia.
Qed.
Lemma weight_limit P x g G :
 let q:=S (Pnx P) in
 RegA P -> 4*x<=4^Z.of_nat P -> 0<=hitValue P x (Z.of_N g) ->
 2*Z.of_N G<p4 q ->
 Z.of_nat (weight P x g G)<=8*p4 q.
Proof.
 intros q [R _] U H D.
 pose proof (proj1 (exact_fees P x g)) as E. unfold yield3 in E.
 pose proof (next_scale P) as S0a. fold q in S0a.
 pose proof (compare_p4 (pc3 P+2) q ltac:(unfold q,Pnx,pc3;lia)) as W.
 rewrite p4_eq in W at 1. fold (FF (pc3 P)) in W.
 pose proof (proj2 (charge_limits P R)) as T.
 pose proof (OGPE_R _ R). pose proof (A_big _ R). pose proof (L_A _ R). pose proof (n_A _ R).
 unfold hitValue in H. unfold weight.
 rewrite p4_eq in S0a; set (a:=4^Z.of_nat P) in *;
   assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia);
   assert (B:128*a*x<=32*(a*a)) by
     (replace (128*a*x) with (32*a*(4*x)) by ring;rewrite (Z.mul_assoc 32 a a);apply Z.mul_le_mono_nonneg_l;lia);
   replace ((128*a+1)*x) with (128*a*x+x) in E by ring;unfold pc3 in *.
 lia.
Qed.
End lin3e297_weight.
