(* 38 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e103_to_xv8_ftr e110_to_h08_path e17_to_f74_low e184_to_e227_upper
 e185_to_e650_third e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e264_to_e297_weight
 e267_to_e581_range e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e304_to_e309_five e305_to_e311_small
 e305_to_e312_root e305_to_e568_ratio e308_clock_to_five e308_factor_to_test e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input
 e343_to_e695_law e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e40_to_e108_tow e426_to_f44_endv e437_to_e566_core
 e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e558_to_h89_step e565_to_exv_law
 e570_to_e617_path e577_to_h36_gate e630_to_e674_lift e74_to_e196_spill e83_to_e89_tokj e89_to_e701_range m1_to_m2_reent.
From L3 Require lin3e310_window lin3e318_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e259_compute.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma dependent_pair_iff (P U V:Prop) : (P -> (U <-> V)) -> (P /\ U <-> P /\ V).
Proof. intros H. split; intros [A B]; split;[exact A|apply (proj1 (H A));exact B|exact A|apply (proj2 (H A));exact B]. Qed.
End lin3e259_compute.

Module lin3e284_depth.
Import lin3e259_block lin3e228_loop lin3e255_depth lin3e255_run lin3e268_sizes lin3e284_shelf lin3e284_flow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque charges fields lin3e137_cnt.cntA lin3e283_live.DatedInv due.
Theorem join_spans h q :
 0<h -> 0<q -> PaidSpan h -> PaidSpan q -> PaidSpan (h+q).
Proof.
 intros C D H I0 n irr l Rt v x u y a j w A b m s Q top c look ka N d f p ds z B L M V U W R G T.
 destruct (charges_cut h q ka ds (p m) A z Q top G) as [G1 G2].
 assert (W1:window ka (indexAt A Q) (waitingAt A Q) (h-1+look))
    by (eapply window_shrink;[exact W|lia|lia]).
 assert (W2:window ka (indexAt A (Q+h)) (waitingAt A (Q+h)) (q-1+look)).
 { replace (indexAt A (Q+h)) with (indexAt A Q+8*h) by (unfold indexAt,pairsAt;lia).
   replace (waitingAt A (Q+h)) with (waitingAt A Q+2*h) by (unfold waitingAt;lia).
   apply window_tail;[replace (h+(q-1+look)) with (h+q-1+look) by lia;exact W|lia]. }
 rewrite fields_add,Nat.add_assoc. rewrite Nat.add_assoc in R.
 assert (J:2*pairsAt A (Q+h)<=N) by (unfold pairsAt in *;lia).
 destruct (H n irr l Rt v x u y a j w A b m s Q top c look B L M ltac:(lia) U W1 J G1 T)
    as (mid & P & St).
 assert (E:after_due m b s (Q+h)=m).
 { unfold after_due. destruct (Nat.ltb_spec (due m b s) (Q+h));[lia|reflexivity]. }
 rewrite E in St.
 destruct (I0 n irr l Rt v x u y a j w A b m s (Q+h) _ mid look B ltac:(lia)
    (Nat.le_trans _ _ _ M (extra_mono b Q (Q+h) ltac:(lia))) ltac:(lia) U W2 R G2 St)
    as (dst & P' & End).
 exists dst. exact (conj (progress_trans _ _ _ _ P P') End).
Qed.
Theorem all_spans q : 0<q -> PaidSpan q.
Proof.
 induction q as [|q IH];[lia|]. intro H. destruct q as [|q];[exact one_span|].
 exact (join_spans 1 (S q) (le_n _) ltac:(lia) one_span (IH ltac:(lia))).
Qed.
Definition SpanDepthInv depth := PaidSpan (turns depth).
Theorem span_successor depth :
 3<=depth -> SpanDepthInv depth -> SpanDepthInv (S depth).
Proof.
 intros D H. unfold SpanDepthInv. rewrite double_turns by exact D.
 assert (P:0<turns depth) by (unfold turns;pose proof (Nat.pow_nonzero 2 (depth-3) ltac:(lia));lia).
 exact (join_spans _ _ P P H H).
Qed.
End lin3e284_depth.

Module lin3e285_group.
Import lin3e263_rule lin3e283_age lin3e283_test lin3e273_local lin3e285_index.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast lin3e259_origin.recover.
Lemma skip_history d f ds e z Q F top i j :
 Q mod 4=0 -> j<4 ->
 history (4*i+j) (d::f::ds) e z Q F top=history (4*i) (d::f::ds) e z Q F top.
Proof.
 intros H. induction j as [|j IH];intro J;[rewrite Nat.add_0_r;reflexivity|].
 rewrite Nat.add_succ_r. cbn [history].
 assert (E:fullAt (Q+(4*i+j))=false).
 { unfold fullAt. rewrite clock_position by lia. apply Nat.eqb_neq. lia. }
 cbn [newFields]. rewrite E. apply IH. lia.
Qed.
Lemma visit_history d f ds e z Q F top i :
 ready_date z Q ->
 history (4*i) (d::f::ds) e z Q F top=
 history i (f::ds) e (over z) (age z Q) (pass_up d z Q F) top.
Proof.
 intros L. induction i as [|i IH];[reflexivity|].
 replace (4*S i) with (S (4*i+3)) by lia. cbn [history].
 rewrite skip_history by (destruct L;lia). rewrite IH.
 assert (E:fullAt (Q+(4*i+3))=true).
 { unfold fullAt. rewrite clock_position by (destruct L;lia). reflexivity. }
 cbn [newFields]. rewrite E,upper_position by exact L. reflexivity.
Qed.
Lemma fourth_at d f ds e z Q F top i :
 ready_date z Q ->
 let t:=4*i+3 in let r:=F t in
 canPay (d::f::ds) e z (Q+t) r (history t (d::f::ds) e z Q F top) <->
 payable d r (lower_fields d z (Q+t) r) /\
 canPay (f::ds) e (over z) (age z Q+i) (pass_up d z Q F i)
   (history i (f::ds) e (over z) (age z Q) (pass_up d z Q F) top).
Proof.
 intros L. cbv zeta. rewrite skip_history by (destruct L;lia). rewrite visit_history by exact L.
 assert (E:fullAt (Q+(4*i+3))=true).
 { unfold fullAt. rewrite clock_position by (destruct L;lia). reflexivity. }
 assert (B:lost z<=(Q+(4*i+3))/4).
 { eapply Nat.le_trans;[exact (proj2 L)|]. apply Nat.div_le_mono;lia. }
 cbn [canPay]. rewrite E,upper_position by exact L.
 split;intros [P T];split;try exact P;[exact (proj2 T)|exact (conj B T)].
Qed.
End lin3e285_group.

Module lin3e287_last.
Import lin3e41_tow lin3e257_forget lin3e259_index lin3e261_pay lin3e263_age lin3e263_scheme lin3e263_rule lin3e283_age lin3e283_test lin3e273_local
 lin3e285_index lin3e257_jump lin3e287_orbit lin3e287_feed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque atR lin3e257_gate.scaleR lin3e257_budget.localNext payable affineAt birthOK.
Lemma top_history d e z Q r F v i :
 LvD d -> clockAt Q=0 -> affine_feed 4 d r F -> i<4 ->
 history i [d] e z Q F v=snd (atR d i (r,v)).
Proof.
 intros D C A H. induction i as [|i IH];[reflexivity|].
 assert (L:fullAt (Q+i)=false).
 { unfold fullAt. rewrite quarter_date by exact C. rewrite Nat.mod_small by lia.
   apply Nat.eqb_neq. lia. }
 change (newFields [d] e z (Q+i) (F i) (history i [d] e z Q F v)=snd (atR d (S i) (r,v))).
 rewrite IH by lia. cbn [newFields valueAt]. rewrite L,A by lia.
 rewrite <-(balance_index d r v i (proj1 (proj2 D))). reflexivity.
Qed.
Lemma top_payment d e z Q r F v i :
 let x:=atR d i (r,v) in
 LvD d -> clockAt Q=0 -> affine_feed 4 d r F -> i<4 ->
 (canPay [d] e z (Q+i) (F i) (history i [d] e z Q F v) <->
 payable d (fst x) (snd x) /\
 (i=3 -> source (over z)=created /\ age z (Q+4)=1 /\ birthOK d e (fst x) (snd x))).
Proof.
 intros x D C A H. rewrite (top_history d e z Q r F v i D C A H),A by lia.
 rewrite <-(balance_index d r v i (proj1 (proj2 D))).
 cbn [canPay valueAt]. fold x. apply and_iff_compat_l.
 unfold fullAt. rewrite quarter_date by exact C. rewrite Nat.mod_small by exact H.
 destruct (Nat.eqb_spec i 3) as [->|N].
 - replace (Q+3+1) with (Q+4) by lia. tauto.
 - tauto.
Qed.
End lin3e287_last.

Module lin3e289_top.
Import lin3e41_tow lin3e257_forget lin3e259_index lin3e263_scheme lin3e263_rule lin3e283_test lin3e285_index lin3e257_jump lin3e257_peak lin3e287_feed
 lin3e287_limit lin3e289_part.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque atR lin3e257_gate.scaleR lin3e257_budget.localNext lin3e273_local.payable affineAt lin3e261_pay.birthOK.
Lemma before_hit Q i : clockAt Q+i<3 -> fullAt (Q+i)=false.
Proof.
 intro L. unfold fullAt,clockAt in *. apply Nat.eqb_neq.
 rewrite Nat.add_mod by lia. rewrite (Nat.mod_small i 4) by lia.
 rewrite Nat.mod_small by lia. lia.
Qed.
Lemma short_history d e z Q r F v i :
 LvD d -> affine_feed i d r F -> clockAt Q+i<4 ->
 history i [d] e z Q F v=snd (atR d i (r,v)).
Proof.
 intros D. induction i as [|i IH];intros A H;[reflexivity|].
 assert (L:fullAt (Q+i)=false).
 { apply before_hit. lia. }
 change (newFields [d] e z (Q+i) (F i) (history i [d] e z Q F v)=snd (atR d (S i) (r,v))).
 rewrite IH by (try lia;intros j B;apply A;lia). cbn [newFields valueAt]. rewrite L,A by lia.
 rewrite <-(balance_index d r v i (proj1 (proj2 D))). reflexivity.
Qed.
Lemma early_cost d e z Q r F v i q :
 LvD d -> phaseR v=clockAt Q -> affine_feed q d r F -> clockAt Q+q<4 -> i<q ->
 (canPay [d] e z (Q+i) (F i) (history i [d] e z Q F v) <->
   (sizeTest d (atR d i (r,v))<=dM d)%Z).
Proof.
 intros D P A H I0.
 rewrite (short_history d e z Q r F v i D (fun j B=>A j ltac:(lia)) ltac:(lia)),A by lia.
 rewrite <-(balance_index d r v i (proj1 (proj2 D))).
 assert (L:fullAt (Q+i)=false).
 { apply before_hit. lia. }
 cbn [canPay valueAt]. rewrite L,pay_split.
 assert (B:collision d (atR d i (r,v))).
 { apply at_collision. rewrite phase_at,P,Nat.mod_small by lia. lia. }
 tauto.
Qed.
Lemma top_partial d e z Q r F v q :
 LvD d -> phaseR v=clockAt Q -> nonneg d (r,v) ->
 affine_feed q d r F -> clockAt Q+q<4 ->
 (payable_at q [d] e z Q F v <-> maximum d q r v) /\
 history q [d] e z Q F v=snd (jumpR d r v q).
Proof.
 intros D P N A H. pose proof (proj1 (proj2 D)) as L. split.
 - split.
   + intros X T. rewrite jump_exact by exact L.
     exact (proj1 (early_cost d e z Q r F v (q-1) q D P A H ltac:(lia)) (X (q-1) ltac:(lia))).
   + intros M i I0. exact (proj2 (early_cost d e z Q r F v i q D P A H I0)
        (earlier d q r v D N M i I0)).
 - rewrite jump_exact by exact L. exact (short_history _ _ _ _ _ _ _ _ D A H).
Qed.
End lin3e289_top.

Module lin3e289_zero.
Import lin3e263_age lin3e263_rule lin3e273_action lin3e264_layout lin3e264_step lin3e264_forecast lin3e283_age lin3e283_test lin3e283_request
 lin3e268_sizes lin3e273_turn lin3e284_shelf lin3e284_flow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma lost_zero m n : lost (Stamp m n 0)=omitted m.
Proof. destruct n;unfold lost;cbn [source before lag];apply Nat.add_0_r. Qed.
Lemma age_zero m n Q : age (Stamp m n 0) Q=upperTime m Q.
Proof. unfold age. rewrite lost_zero. reflexivity. Qed.
Local Opaque lin3e273_local.payable lin3e258_forecast.forecast lin3e263_scheme.valueAt lin3e261_pay.birthOK.
Lemma zero_fields ds e m n Q r top :
 newFields ds e (Stamp m n 0) Q r top=topAfter ds e m Q r top.
Proof.
 revert m n Q r. induction ds as [|d ds IH];intros m n Q r;[reflexivity|].
 cbn [newFields topAfter source]. rewrite age_zero.
 destruct (fullAt Q);[apply IH|reflexivity].
Qed.
Lemma zero_pay ds e m n Q r top :
 canPay ds e (Stamp m n 0) Q r top <-> permitted ds e m Q r top.
Proof.
 revert m n Q r. induction ds as [|d ds IH];intros m n Q r;[reflexivity|].
 cbn [canPay permitted source]. apply and_iff_compat_l.
 destruct (fullAt Q);[|reflexivity]. destruct ds as [|f ds].
 - rewrite age_zero. reflexivity.
 - rewrite lost_zero,age_zero. apply and_iff_compat_l. apply IH.
Qed.
Lemma keep_height b m Q q i :
 extraCount b Q=m -> extraCount b (Q+q)=m -> i<=q ->
 extraCount b (Q+i)=m.
Proof.
 intros B E H. pose proof (extra_mono b Q (Q+i) ltac:(lia)).
 pose proof (extra_mono b (Q+i) (Q+q) ltac:(lia)). lia.
Qed.
Local Opaque extraCount topAfter newFields permitted canPay.
Lemma same_fields q ka d f p A b m Q top :
 extraCount b Q=m -> extraCount b (Q+q)=m ->
 fields q ka (shelf d f p m) (p m) A (delayed A b m 0) Q top=
 predict q ka d f p A b Q top.
Proof.
 revert Q top. induction q as [|q IH];intros Q top B E;[reflexivity|].
 cbn [fields predict]. rewrite IH.
 - unfold advanceTop,layout,delayed. rewrite B,zero_fields. reflexivity.
 - exact (keep_height b m Q (S q) 1 B E ltac:(lia)).
 - replace (Q+1+q) with (Q+S q) by lia. exact E.
Qed.
Theorem same_cost q ka d f p A b m Q top :
 extraCount b Q=m -> extraCount b (Q+q)=m ->
 (charges q ka (shelf d f p m) (p m) A (delayed A b m 0) Q top <->
  fees q ka d f p A b Q top).
Proof.
 intros B E. split;intros C i I0;specialize (C i I0);cbv zeta in C |- *;
   pose proof (keep_height b m Q q i B E ltac:(lia)) as T.
 - unfold layout. rewrite T. rewrite (same_fields _ _ _ _ _ _ _ _ _ _ B T) in C.
   exact (proj1 (zero_pay _ _ _ _ _ _ _) C).
 - unfold layout in C. rewrite T in C. rewrite (same_fields _ _ _ _ _ _ _ _ _ _ B T).
   exact (proj2 (zero_pay _ _ _ _ _ _ _) C).
Qed.
End lin3e289_zero.

Module lin3e295_tower.
Import lin3e41_tow lin3e263_scheme lin3e263_age lin3e38_up lin3e257_free lin3e263_rule lin3e257_counts lin3e258_scale lin3e289_lower lin3e288_table
 lin3e283_age lin3e287_test lin3e294_gate lin3e257_jump lin3e289_zero lin3e295_lift.
Local Open Scope nat_scope.
Local Opaque prior_income rise affineAt lin3e257_gate.outR lin3e290_peak.fits_at.
Theorem summit_correct n (D:nat->ldat) mode Q r i top s t e :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 timed ds (s::t) mode Q top -> uniform n D ->
 synced n (Stamp mode n 0) Q i -> extra ds e mode (Q+i)=[e] ->
 lower_sizes n D mode Q r i ->
 fits_below n D mode (Q+i) (affineAt (D 0) r i) /\
 last_counter n D mode (Q+i) (affineAt (D 0) r i)=summit n D mode Q r i.
Proof.
 revert D mode Q r i s t. induction n as [|n IH];intros D mode Q r i s t ds L K T F X U Y Full Test.
 - exact (conj I eq_refl).
 - destruct X as [A Next]. destruct t as [|z t];[contradiction|].
   unfold ds in Full. cbn [extra row_tail] in Full.
   destruct (fullAt (Q+i)) eqn:C;[|discriminate].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   destruct (U 0 ltac:(lia)) as [W G].
   destruct Y as [[Clock Low] Y]. rewrite age_lower in Y. rewrite lost_zero in Low.
   destruct Test as [Fit Rest].
   destruct (income_step _ _ _ _ _ _ _ _ (proj1 L) (proj1 (proj2 (proj2 L))) K J W G
       (proj1 T) F (proj1 Init) A Clock C Fit) as [B R].
   pose proof (upper_add mode Q i Clock Low) as Eq.
   rewrite Eq in Full. rewrite B in Rest.
   destruct (IH (fun j=>D (S j)) (older mode) (upperTime mode Q) u (i/4) z t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Next (fun j I0=>U (S j) ltac:(lia)) Y Full Rest)
     as [Fits Same].
   assert (El:forall x0 x1 x2 x3 x4,last_counter (S x0) x1 x2 x3 x4=ltac:(let t:=eval cbn [last_counter] in (last_counter (S x0) x1 x2 x3 x4) in exact t)) by (intros;unfold last_counter at 1;cbv beta iota;reflexivity). assert (Es:forall x0 x1 x2 x3 x4 x5,summit (S x0) x1 x2 x3 x4 x5=ltac:(let t:=eval cbn [summit] in (summit (S x0) x1 x2 x3 x4 x5) in exact t)) by (intros;unfold summit at 1;cbv beta iota;reflexivity). rewrite El,Es. cbn [fits_below]. rewrite R,Eq,B.
   split;[split;[|exact Fits]|exact Same].
   specialize (Fit (Nat.lt_0_succ i)). replace (S i-1) with i in Fit by lia. exact Fit.
Qed.
End lin3e295_tower.

Module lin3e299_action.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e257_link lin3e258_forecast lin3e257_free lin3e261_pay lin3e257_counts lin3e30_carry
 lin3e273_local lin3e273_row lin3e273_lift lin3e42_fast lin3e20_zone lin3e299_loose lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition leaves d ds r s t out z' :=
 TowD (d::ds) -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 TInv (d::ds) out /\
 (exists z t', out=z::t' /\ match rsOf z with []=>True | x::_=>x=r end) /\
 forall X, AscV (dP d) (Z.of_N X) r (zoneT (d::ds) (s::t) []) X (zoneT (d::ds) out z').
Lemma untracked_place d r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 let u:=forecast d r v in let P:=Pnx (dP d) in
 RegA P -> 8*p4 (S P)<u<200*p4 (P+P) -> payable d r v ->
 leaves d [] r s [] [retained d r rs v] [loose P u].
Proof.
 intros s v u P R Band B [D _] [H _] F.
 destruct (paid_row d r rs G g gf [] [loose P u] D H F B
   (proj1 (proj2 (untracked _ _ R Band)) (payment d r v))) as (I0 & Hd & Act).
 split;[exact (conj I0 (conj I I))|]. split;[do 2 eexists;exact (conj eq_refl Hd)|exact Act].
Qed.
Local Opaque lin3e257_gate.outR lin3e9_unit.KR lin3e257_div.token forecast betweenD.
Theorem lift_suffix suf d e ds r rs G g gf z t out :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 payable d r v -> leaves e ds (forecast d r v) z t out suf ->
 leaves d (e::ds) r s (z::t) (retained d r rs v::out) suf.
Proof.
 intros s v B U (D & C & T) I0 F.
 pose proof (proj1 I0) as H.
 destruct (link_exists _ _ _ _ _ _ C I0) as (u & J).
 pose proof (paid_forecast d e rs G g gf z u r D C H F J B) as E.
 fold s v in E. subst u.
 destruct (U T (proj2 (proj2 I0)) (initial_first _ _ _ _ _ C J))
    as (I1 & (a & b & -> & Hd) & A).
 destruct (paid_room _ _ _ _ _ _ D H F B) as (M & X & Y & L & _).
 fold s v in L.
 assert (Z0:above d r v (zoneT (e::ds) (z::t) []) (zoneT (e::ds) (a::b) suf)).
 { specialize (A (Z.to_N (payment d r v))). rewrite Z2N.id in A by lia.
   unfold above. rewrite <- (proj1 C). exact A. }
 destruct (paid_row d r rs G g gf _ _ D H F B Z0) as (V & Hd0 & R).
 pose proof (proj2 (routed d e rs G g gf z r _ D C J F M
   (proj1 (proj2 (proj2 Y))))) as W.
 rewrite X in W.
 split.
 - split;[exact V|]. split;[|exact I1].
   exact (outgoing_link d e ds _ a b (forecast d r v) C (W V) Hd).
 - split;[do 2 eexists;exact (conj eq_refl Hd0)|exact R].
Qed.
End lin3e299_action.

Module lin3e299_pay.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e258_forecast lin3e261_pay lin3e273_local lin3e42_fast lin3e20_zone lin3e299_loose
 lin3e299_action lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint full_payment ds ss r P u {struct ds} : Prop :=
 match ds,ss with
 | d::tail,((_,_,Some _,Some _) as s)::t =>
   let v:=brief s in let a:=forecast d r v in
   payable d r v /\
   match tail,t with
   | [],[]=>P=Pnx (dP d) /\ u=a
   | _::_,_::_=>full_payment tail t a P u
   | _,_=>False
   end
 | _,_=>False
 end.
Fixpoint reset_rows ds ss r {struct ds} : list lst :=
 match ds,ss with
 | d::tail,s::t =>
    let v:=brief s in
    retained d r (rsOf s) v::reset_rows tail t (forecast d r v)
 | _,_=>[]
 end.
Local Opaque forecast payable retained.
Theorem full_action d ds s t r P u :
 let out:=reset_rows (d::ds) (s::t) r in
 RegA P -> (8*p4 (S P)<u<200*p4 (P+P))%Z ->
 full_payment (d::ds) (s::t) r P u ->
 P=ptop (dP d) (d::ds) /\ length out=length (d::ds) /\
 leaves d ds r s t out [loose P u].
Proof.
 revert d s t r. induction ds as [|e ds IH];intros d [[[rs G] [g|]] [gf|]] t r out R B H;
    try solve [contradiction].
 - destruct t;[|exact (False_rect _ (proj2 H))].
   destruct H as [Y [J K]]. subst P u. split;[reflexivity|]. split;[reflexivity|].
   exact (untracked_place d r rs G g gf R B Y).
 - destruct t as [|a b];[exact (False_rect _ (proj2 H))|].
   destruct H as [Y H].
   destruct (IH e a b _ R B H) as (A & L & U).
   split;[exact A|]. split;[exact (f_equal S L)|].
   exact (lift_suffix _ d e ds r rs G g gf a b _ Y U).
Qed.
End lin3e299_pay.

Module lin3e299_suffix.
Import lin3e41_tow lin3e34_tr lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma append_suffix ds P ss z Rt :
 TowD ds -> match ds with []=>True | d::_=>dP d=P end ->
 length ss=length ds ->
 runsZ P (zoneT ds ss z) Rt=runsZ P (zoneT ds ss []) (runsZ (ptop P ds) z Rt).
Proof.
 revert P ss. induction ds as [|d t IH];intros P [|s ss] H D L;try discriminate.
 - reflexivity.
 - subst P. cbn [zoneT ptop]. destruct (lvOf (dP d) s) as [[g a] b].
   cbn [runsZ]. destruct H as [_ [B H]].
   rewrite (IH (Pnx (dP d)) ss H);[reflexivity|destruct t;[exact I|exact (proj1 B)]|now inversion L].
Qed.
End lin3e299_suffix.

Module lin3e299_step.
Import lin3r_rules lin3e41_tow lin3e255_tick lin3e255_base lin3e221_loop lin3e227_relay lin3e42_fast lin3e20_zone lin3e299_loose lin3e299_suffix
 lin3e228_loop lin3e223_cycle lin3e228_capacity lin3e228_free lin3e223_place lin3e299_pay lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem place_step n N k i t l Rt a b e tail s rows c j P u :
 let ka:=level n in let ds:=root ka a b e::tail in
 let z:=[loose P u] in
 let out:=reset_rows ds (s::rows) (balanceAt ka i t) in
 TowD ds -> RegA P -> (8*p4 (S P)<u<200*p4 (P+P))%Z ->
 full_payment ds (s::rows) (balanceAt ka i t) P u ->
 window ka i t j -> 2*fourMore k<=N ->
 TowerAt n N k i t l Rt ds (s::rows) c ->
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l (runsZ P z Rt) ds out dst.
Proof.
 intros ka ds z out D G Band E W J (T & Al & R).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (B:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (full_action _ _ _ _ _ _ _ G Band E) as (Size & Len & Act).
 destruct (Act D T (proj2 Al)) as (T' & (s' & t' & Eq & Head) & A).
 fold ds out in T',Len,Eq,A. rewrite Eq in T',Len,A |- *.
 change (TInv (root ka a b e::tail) (s'::t')) in T'.
 pose proof (align_next _ _ _ _ K (proj1 (proj2 (proj2 (proj2 R)))) B (proj1 T') Head) as U.
 assert (Z0:upperStep ka i t (zoneT ds (s::rows) []) (zoneT ds (s'::t') z)).
 { intros x y _. exact (A (bigToken x y)). }
 destruct (relay_step n N k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & Path & Q & Next).
 exists dst.
 split;[exact (progress_trans _ _ _ _ Path Q)|].
 split;[exact T'|]. split;[exact U|].
 unfold denZ. fold ka. change (P=ptop (upperP ka) ds) in Size.
 rewrite Size.
 rewrite <- (append_suffix ds (upperP ka) (s'::t') z Rt D eq_refl Len).
 exact Next.
Qed.
End lin3e299_step.

Module lin3e305_chunks.
Import lin3e35_kap lin3e224_class lin3e224_margin lin3e228_loop lin3e259_block lin3e83_law lin3e221_loop lin3e221_next lin3e35_hcr lin3e137_cnt.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma count_gap n irr :
 let ka:=level n in let N:=cntA (S n) irr in
 4*N+2*ka+3<=P0K ka<=4*N+2*ka+9.
Proof.
 intros ka N.
 pose proof (lK_Z ka ltac:(unfold ka,level;lia)) as D.
 replace ka with (S (S n+2)) in D at 1 by (unfold ka,level;lia).
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in D by lia.
 pose proof (kL_closed (S n)) as E.
 assert (F:(Z.of_nat (P0K ka)=23*Z.of_N (lK ka)+4)%Z).
 { unfold P0K. lia. }
 assert (J:ka=S n+3) by (unfold ka,level;lia).
 unfold N,cntA. destruct (Nat.even (S n));destruct irr;lia.
Qed.
Local Opaque P0K cntA level.
Theorem window_chunks n irr A Q j p :
 window (level n) (indexAt A Q) (waitingAt A Q) j ->
 p<=j -> 2*pairsAt A (Q+p)<=cntA (S n) irr.
Proof.
 intros [_ [_ W]] L. pose proof (count_gap n irr) as B. cbv zeta in B.
 unfold margin,smallIndex,pK,indexAt,pairsAt in *. lia.
Qed.
Lemma forward_window A Q i look ka :
 2<=A -> window ka (indexAt A Q) (waitingAt A Q) (i+look) -> 3<=look ->
 window ka (indexAt A (Q+i+1)) (waitingAt A (Q+i+1)) (look-1).
Proof.
 unfold window,indexAt,pairsAt,waitingAt,margin,smallIndex,largeExp. lia.
Qed.
End lin3e305_chunks.

Module lin3e310_entry.
Import lin3e224_class lin3e92_inv lin3e35_wok lin3e223_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma exp_from_gates ka i t : gates ka i t -> largeExp ka i t.
Proof.
 intros [[_ [V _]] _]. unfold valOKh,hK in V. unfold largeExp.
 destruct (Nat.odd ka) eqn:E;[|lia].
 apply Nat.odd_spec in E. destruct E as [m E]. lia.
Qed.
End lin3e310_entry.

Module lin3e310_root.
Import lin3e224_class lin3e27_geo lin3e259_block lin3e308_narrow lin3e259_index lin3e302_test lin3e309_factors lin3e309_limit lin3e309_cost
 lin3e310_price.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma doubled n : 0<n -> 2*lam2^n<=muL lam2^n.
Proof.
 intro N. transitivity ((2*lam2)^n).
 - rewrite Z.pow_mul_l by lia.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;unfold lam2;lia|].
   change 2 with (2^1) at 1. apply Z.pow_le_mono_r;lia.
 - apply Z.pow_le_mono_l;unfold muL,lam2;lia.
Qed.
Local Opaque lin3e38_k2.kap2K currentR lin3e38_fin.M2K vL meter base_power root_power.
Lemma root_price ka A Q : (3<=ka)%nat ->
 largeExp ka (indexAt A Q) (waitingAt A Q) -> 0<=currentR ka A Q ->
 (0<markerAt A Q)%nat -> root_fits ka A Q ->
 2^68*meter ka A Q*muL lam2^Z.of_nat (markerAt A Q) <
 base_power ka*lam2^Z.of_nat (markerAt A Q).
Proof.
 intros K E R N F. destruct (ratio_positive _ _ _ K E) as (P & X & V).
 unfold root_fits in F. rewrite exact_fit in F by (unfold lam2;lia).
 exact (price_cut _ _ _ _ _ _ _ P X (proj1 (power_positive (markerAt A Q)))
  (doubled (Z.of_nat (markerAt A Q)) ltac:(clear -N;lia)) V
  (root_cap _ _ _ R) (proj1 (root_ratio _ _ _ K E)) F).
Qed.
End lin3e310_root.

Module lin3e310_span.
Import lin3e224_class lin3e259_block lin3e308_window lin3e228_loop lin3e259_index lin3e308_last lin3e257_measured lin3e263_age lin3e290_peak
 lin3e309_link lin3e310_root lin3e305_chunks lin3e137_cnt lin3e310_window lin3e221_loop lin3e310_early.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem root_window ka A Q a v h b j :
 3<=ka -> 2<=A -> largeExp ka (indexAt A Q) (waitingAt A Q) ->
 (0<=currentR ka A Q)%Z -> 2<=j -> mark_room (markerAt A (Q+a)) j ->
 fits_at (lowD ka v) (established A h b) Q (currentR ka A Q) (S a) ->
 window ka (indexAt A Q) (waitingAt A Q) (a+j).
Proof.
 intros K L E H J R F.
 pose proof (proj1 (root_date ka A Q a v h b K L E) F) as G.
 pose proof (forward_exp _ _ _ a L E) as B.
 pose proof (current_positive _ _ _ a K L E H) as C.
 assert (P:0<markerAt A (Q+a)).
 { unfold mark_room in R. destruct (markerAt A (Q+a));[change (22+36*Z.of_nat j<=0)%Z in R|];lia. }
 pose proof (price_window _ _ _ _ L B J R (root_price _ _ _ K B C P G)) as W.
 rewrite window_clock in W by exact L. rewrite window_clock by exact L.
 rewrite Nat.add_assoc. split;[exact E|]. split;[lia|exact (proj2 (proj2 W))].
Qed.
Theorem root_block n irr A Q q v h b :
 2<=A -> largeExp (level n) (indexAt A Q) (waitingAt A Q) ->
 (0<=currentR (level n) A Q)%Z -> 0<q ->
 (49<=markerAt A (Q+(q-1)) \/ 5<=level n) ->
 fits_at (lowD (level n) v) (established A h b) Q (currentR (level n) A Q) q ->
 window (level n) (indexAt A Q) (waitingAt A Q) (q-1+2) /\
 2*pairsAt A (Q+q)<=cntA (S n) irr.
Proof.
 intros L E H P R F.
 assert (W:window (level n) (indexAt A Q) (waitingAt A Q) (q-1+2)).
 { destruct q as [|a];[lia|]. replace (S a-1) with a in * by lia.
   destruct (le_dec 49 (markerAt A (Q+a))) as [M|M].
   - exact (root_window (level n) A Q a v h b 2 ltac:(unfold level;lia) L E H (le_n _) (two_room _ M) F).
   - exact (early_room (level n) A Q a ltac:(lia) L E ltac:(lia)). }
 split;[exact W|]. exact (window_chunks n irr A Q (q-1+2) q W ltac:(lia)).
Qed.
End lin3e310_span.

Module lin3e311_visits.
Import lin3e39_inst lin3e304_many lin3e302_test lin3e311_small lin3e311_failure lin3e311_bounds lin3e311_bits lin3e311_rows.
Local Open Scope Z_scope.
Local Opaque weight0 weight1 weight2 kapT lamT lin3e305_room.row_scale lin3e302_rise.upward threshold.
Theorem middle_early n a : (n<=24)%nat -> (a<=11)%nat ->
 fits_weight (lamT 1) (threshold 5 1) weight1 n a.
Proof.
 intros N A. destruct middle_bounds as (U & B & _).
 exact (price_small 5 1 n a weight1 1781 148 ltac:(clear;lia) U
  ltac:(clear;lia) (proj1 visit_bits) ltac:(clear -N A;lia) B).
Qed.
Theorem top_early n a : (n<=4)%nat -> (a<=2)%nat ->
 fits_weight (lamT 2) (threshold 5 2) weight2 n a.
Proof.
 intros N A. destruct top_bounds as [U B].
 exact (price_small 5 2 n a weight2 1229 596 ltac:(clear;lia) U
  ltac:(clear;lia) (proj2 visit_bits) ltac:(clear -N A;lia) B).
Qed.
Theorem middle_late :
 ~fits_weight (lamT 1) (threshold 5 1) weight1 24 12.
Proof.
 destruct middle_bounds as (U & _ & B & K).
 exact (price_large 5 1 24 12 weight1 47 1775 1810 U
   ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)
   (proj1 refusal_bits) (proj2 refusal_bits) ltac:(clear;lia) K B).
Qed.
End lin3e311_visits.

Module lin3e312_equiv.
Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e259_index lin3e257_free lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale
 lin3e257_counts lin3e283_age lin3e283_scheme lin3e287_test lin3e288_table lin3e290_sizes lin3e302_rise lin3e27_geo lin3e303_exact lin3e312_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint zero_dates n z Q :=
 match n with
 | 0=>True
 | S k=>clockAt Q=0 /\ zero_dates k (over z) (age z Q)
 end.
Local Opaque vL first_input lin3e257_budget.betweenD local_price lin3e290_peak.fits_at upward lin3e39_inst.lamT lin3e38_lvl.PL Nat.add Nat.mul Nat.pow
 Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL
 lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e270_range.span.
Theorem prices_equiv n (D:nat->ldat) z Q r s t top ka i q :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> zero_dates n z Q ->
 (forall h,numeric_row ka (i+h) (D h)) -> before z=n ->
 (sized n D z Q r q <->
   prices_fit ka i n (source z) Q (vL (dlam (D 0)) (dkap (D 0)) r) q).
Proof.
 revert D z Q r s t i q. induction n as [|n IH];intros D z Q r s t i q ds L K T R X W G Z1;
 pose proof (G 0) as Num;rewrite Nat.add_0_r in Num.
 - exact (local_equiv ka i (source z) Q q (D 0) r (proj1 L) Num).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary (D 0) (D 1) s u r (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   assert (Z0:clockAt Q=0) by exact (proj1 W). cbv zeta in E. rewrite C,M,Z0 in E.
   assert (Inc:first_input (D 0) z Q r=u) by exact (proj2 E).
   pose proof (first_weight (D 0) (D 1) s r u (proj1 L) Ch (proj1 T) R (proj1 Init)
     (eq_trans (proj1 (proj2 B)) Z0)) as Transfer.
   rewrite M in Transfer.
   pose proof (IH (fun i=>D (S i)) (over z) (age z Q) u hi t (S i) (q/4)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) X (proj2 W)) as Next.
   assert (Num1:forall h,numeric_row ka (S i+h) ((fun j=>D (S j)) h)).
   { intro h. replace (S i+h) with (i+S h) by lia. exact (G (S h)). }
   assert (U:before (over z)=n) by (unfold over;cbn [before];rewrite Z1;reflexivity).
   specialize (Next Num1 U).
   cbn [sized prices_fit]. rewrite Inc,Next,Transfer.
   apply both_tests.
   + exact (local_equiv ka i (source z) Q q (D 0) r (proj1 L) Num).
   + assert (Time:age z Q=upperTime (source z) Q).
     { destruct z as [m h a]. cbn [before] in Z1. subst h. apply age_lower. }
     unfold pass_weight. rewrite Time,(proj1 Num),(proj1 (proj2 Num)). reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP
 lin3e9_inv.mZ lin3e270_range.span.
End lin3e312_equiv.

Module lin3e312_block.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e264_layout lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile
 lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e38_k2 lin3e290_sizes lin3e289_lower lin3e303_exact lin3e312_equiv lin3e312_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma dated_budget n N l Rt ds A z Q top c :
 DatedInv n N l Rt ds A z Q top c -> 2*pairsAt A Q<=N.
Proof. intros [_ [_ [_ R]]]. exact (proj1 (proj2 R)). Qed.
Lemma sync_zero k z Q q : lin3e289_lower.synced k z Q q -> zero_dates k z Q.
Proof.
 revert z Q q. induction k;intros z Q q H;[exact I|].
 split;[exact (proj1 (proj1 H))|exact (IHk _ _ _ (proj2 H))].
Qed.
Local Opaque lin3e27_geo.vL lin3e287_test.first_input rows_at lin3e227_relay.balanceAt cntA sized lin3e312_test.prices_fit.
Theorem block_criterion n irr l Rt v x u y a j w A b m s Q top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 m<=extraCount b Q -> zero_dates (S m) z Q ->
 DatedInv n N l Rt ds A z Q top c ->
 (sized (S m) (table_at ka v x u y a j w) z Q (currentR ka A Q) q <->
  block_prices ka A b m Q q).
Proof.
 intros ka N d f p ds z M W T0.
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T0) as J. destruct T0 as [X T].
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (prices_equiv (S m) (profile d f p) z Q (currentR ka A Q) st t top ka 0 q) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D (hres2_K ka K) (proj1 T) Head X W).
 exact (G (fun h=>numeric_table ka v x u y a j w h) eq_refl).
Qed.
End lin3e312_block.

Module lin3e316_lift.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e30_carry lin3e257_budget lin3e299_pay lin3e273_local lin3e273_row lin3e273_lift lin3e261_pay
 lin3e257_counts lin3e257_free lin3e257_link lin3e258_forecast.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition replies pre d ds r s t out z' :=
 TowD (d::ds) -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 TInv (d::ds) out /\
 (exists z t', out=z::t' /\ match rsOf z with []=>True | x::_=>x=r end) /\
 forall X, AscV (dP d) (Z.of_N X) r (zoneT (d::ds) (s::t) pre) X (zoneT (d::ds) out z').
Local Opaque lin3e257_gate.outR lin3e9_unit.KR lin3e257_div.token forecast betweenD.
Theorem lift_reply pre suf d e ds r rs G g gf z t out :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 payable d r v -> replies pre e ds (forecast d r v) z t out suf ->
 replies pre d (e::ds) r s (z::t) (retained d r rs v::out) suf.
Proof.
 intros s v B U (D & C & T) I0 F.
 pose proof (proj1 I0) as H.
 destruct (link_exists _ _ _ _ _ _ C I0) as (u & J).
 pose proof (paid_forecast d e rs G g gf z u r D C H F J B) as E.
 fold s v in E. subst u.
 destruct (U T (proj2 (proj2 I0)) (initial_first _ _ _ _ _ C J))
    as (I1 & (a & b & -> & Hd) & A).
 destruct (paid_room _ _ _ _ _ _ D H F B) as (M & X & Y & L & _).
 fold s v in L.
 assert (Z0:above d r v (zoneT (e::ds) (z::t) pre) (zoneT (e::ds) (a::b) suf)).
 { specialize (A (Z.to_N (payment d r v))). rewrite Z2N.id in A by lia.
   unfold above. rewrite <- (proj1 C). exact A. }
 destruct (paid_row d r rs G g gf _ _ D H F B Z0) as (V & Hd0 & R).
 pose proof (proj2 (routed d e rs G g gf z r _ D C J F M
   (proj1 (proj2 (proj2 Y))))) as W.
 rewrite X in W.
 split.
 - split;[exact V|]. split;[|exact I1].
   exact (outgoing_link d e ds _ a b (forecast d r v) C (W V) Hd).
 - split;[do 2 eexists;exact (conj eq_refl Hd0)|exact R].
Qed.
Theorem round_trip d ds s t r P u pre post :
 let out:=reset_rows (d::ds) (s::t) r in
 full_payment (d::ds) (s::t) r P u ->
 (forall X, AscV P X u pre (Z.to_N X) post) ->
 P=ptop (dP d) (d::ds) /\ length out=length (d::ds) /\
 replies pre d ds r s t out post.
Proof.
 revert d s t r. induction ds as [|e ds IH];intros d [[[rs G] [g|]] [gf|]] t r out H U;
    try solve [contradiction].
 - destruct t;[|exact (False_rect _ (proj2 H))].
   destruct H as [Y [J K]]. subst P u. split;[reflexivity|]. split;[reflexivity|].
   intros [L _] [A _] F.
   destruct (paid_row d r rs G g gf pre post L A F Y (U _)) as (V & M & Act).
   split;[exact (conj V (conj I I))|]. split;[do 2 eexists;exact (conj eq_refl M)|exact Act].
 - destruct t as [|a b];[exact (False_rect _ (proj2 H))|].
   destruct H as [Y H].
   destruct (IH e a b _ H U) as (A & L & V).
   split;[exact A|]. split;[exact (f_equal S L)|].
   exact (lift_reply pre post d e ds r rs G g gf a b _ Y V).
Qed.
End lin3e316_lift.

Module lin3e316_relay.
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e30_carry lin3e299_suffix lin3e299_pay lin3e316_lift lin3e228_loop lin3e223_cycle lin3e228_capacity
 lin3e228_free lin3e223_place lin3e227_relay lin3e255_base lin3e255_tick lin3e221_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem reply_step n N k i t l Rt a b e tail s rows c j P u pre post :
 let ka:=level n in let ds:=root ka a b e::tail in
 let out:=reset_rows ds (s::rows) (balanceAt ka i t) in
 TowD ds -> length (s::rows)=length ds ->
 (forall X, AscV P X u pre (Z.to_N X) post) ->
 full_payment ds (s::rows) (balanceAt ka i t) P u ->
 window ka i t j -> 2*fourMore k<=N ->
 TowerAt n N k i t l (runsZ P pre Rt) ds (s::rows) c ->
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l (runsZ P post Rt) ds out dst.
Proof.
 intros ka ds out D Len0 Act0 E W J (T & Al & R).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (B:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (round_trip _ _ _ _ _ _ _ pre post E Act0) as (Size & Len & Act).
 destruct (Act D T (proj2 Al)) as (T' & (s' & t' & Eq & Head) & A).
 fold ds out in T',Len,Eq,A. rewrite Eq in T',Len,A |- *.
 change (TInv (root ka a b e::tail) (s'::t')) in T'.
 pose proof (align_next _ _ _ _ K (proj1 (proj2 (proj2 (proj2 R)))) B (proj1 T') Head) as U.
 assert (Z0:upperStep ka i t (zoneT ds (s::rows) pre) (zoneT ds (s'::t') post)).
 { intros x y _. exact (A (bigToken x y)). }
 unfold denZ in R. fold ka in R.
 change (P=ptop (upperP ka) ds) in Size.
 rewrite Size in R. rewrite <- (append_suffix ds (upperP ka) (s::rows) pre Rt D eq_refl Len0) in R.
 destruct (relay_step n N k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & Path & Q & Next).
 exists dst.
 split;[exact (progress_trans _ _ _ _ Path Q)|].
 split;[exact T'|]. split;[exact U|].
 unfold denZ. fold ka.
 rewrite Size.
 rewrite <- (append_suffix ds (upperP ka) (s'::t') post Rt D eq_refl Len).
 exact Next.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e316_relay.

Module lin3e323_base.
Import lin3b2_rle lin3e41_tow lin3e11_inv lin3e20_zone lin3e316_cross lin3e227_relay lin3e221_loop lin3e259_block lin3e257_measured.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma split_trail a b Rt :
 trailRuns (a++b) Rt=trailRuns a (trailRuns b Rt).
Proof. induction a;[reflexivity|]. cbn [app trailRuns]. rewrite IHa. reflexivity. Qed.
End lin3e323_base.

Module lin3e322_half.
Import lin3e27_geo lin3e302_slope lin3e38_lvl lin3e20_zone lin3e305_transfer lin3e39_inst lin3e39_sz lin3e321_band lin3e305_room lin3e305_poly
 lin3e311_bounds lin3e42_fast lin3e40_w4.
Local Open Scope Z_scope.
Lemma row_half l x p k :
 2<=l -> 1<=x -> 0<=p -> 0<=k<=l*x ->
 2*spread l*((l-1)*(64*x-18*p-17)+10*k)<=lamNext l*(2^16*x^4).
Proof.
 intros L X P K. pose proof (spread_size l L) as [U V].
 assert (D: (l-1)*(64*x-18*p-17)+10*k<=74*l*x) by nia.
 eapply Z.le_trans with (64*l^3*(74*l*x)).
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[lia|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|lia].
 - replace (64*l^3*(74*l*x)) with (l^4*(4736*x)) by ring.
   apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;lia.
   + unfold lamNext. replace (l^4) with ((l*l)^2) by ring.
     apply Z.pow_le_mono_l;unfold muL;nia.
   + lia.
   + assert (B:x^1<=x^4) by (apply Z.pow_le_mono_r;lia).
     rewrite Z.pow_1_r in B. lia.
Qed.
Local Opaque kapLv.
Theorem next_half ka i : (3<=ka)%nat -> kapT ka i<=row_scale ka i ->
 2*kapT ka (S i)<=row_scale ka (S i).
Proof.
 intros K H. unfold row_scale in *.
 change (2*kapLv (lamT i) (kapT ka i) (PL ka (S i)) <=
   lamNext (lamT i)*4^Z.of_nat (Pnx (PL ka (S i)))).
 rewrite quartic_size.
 pose proof (kapLv_form (lamT i) (kapT ka i) (PL ka (S i)) 0) as B.
 rewrite Z.mul_0_r, Z.add_0_r in B. rewrite B, Z.mul_assoc.
 pose proof (cost_all _ (regA_PL ka (S i) K)) as T.
 replace (0-4-CONL (PL ka (S i))) with
    (64*4^Z.of_nat (PL ka (S i))-18*Z.of_nat (PL ka (S i))-17) by lia.
 apply row_half;[apply lamT_ge|apply (Z.pow_le_mono_r 4 0);lia|lia|].
 exact (conj (kap_all _ _ K) H).
Qed.
Lemma transfer_half ka : (3<=ka)%nat -> kapT ka 0<=row_scale ka 0 ->
 2*kapT ka 1<=lamT 1*unit_size ka.
Proof. intros K H. exact (next_half ka 0 K H). Qed.
Lemma middle_half : 2*kapT 5 1<=lamT 1*unit_size 5.
Proof. exact (transfer_half 5 ltac:(lia) (proj2 (proj2 (proj2 start_limits)))). Qed.
End lin3e322_half.

Module lin3e636_cut.
Import lin3e91_chain lin3r_rules lin3e41_tow lin3e570_row lin3e636_ports lin3e34_tr lin3e627_cost lin3e627_scan lin3e632_row.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e628_ratio.stableSize lin3e615_edit.paidRows lin3e631_shape.evenReady
 lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e570_lift.emptySlots.
Theorem visit_cutoff n D Q A m d r u G a b t R c :
 let z:=lvOf (dP d) (rowList d r u,G,a,b)::t in
 visits n (S D) Q (dP d) (rowIn d r) m A ->
 S u<=m -> A R u z c -> failsPrice d r u -> landsUntil d r u ->
 exists! j,firstLoss d r u j /\
   exists dst,c -[tm]->+ dst /\ exactRow n (Fb1R (S n)) (Q u) (S D) d r u j G a b t R dst.
Proof.
 intros z (_ & _ & _ & Enter) U Start F L.
 destruct (row_loss _ _ _ F L) as (j & J & Only).
 destruct (Enter R u z c U Start) as (mid & w & Run & Free & T).
 destruct (depth_cut n (Fb1R (S n)) (Q u) D d r u j G a b t R w mid T J Free)
   as (hit & Path & Out).
 destruct (full_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ F J Out) as (dst & Move & End).
 exists j. split;[|intros i [I _];exact (Only i I)].
 split;[exact J|]. exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run
   (progress_evstep_trans _ _ _ _ Path Move)) End).
Qed.
End lin3e636_cut.

Module lin3e647_cut.
Import lin3r_rules lin3e41_tow lin3e570_row lin3e91_chain lin3e569_track lin3e636_ports lin3e636_cut lin3e632_row lin3e627_cost.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt rowIn present rowFund lin3e583_pass.routeActions exactRow.
Definition cutAt n R dst :=
 exists D Q d r u j G a b t,
 failsPrice d r u /\ landsUntil d r u /\ firstLoss d r u j /\
 exactRow n (Fb1R (S n)) Q (S D) d r u j G a b t R dst.
Definition stops n d r m (A:visitState) :=
 forall R z c, A R m z c -> present d r m z ->
 exists dst,c -[tm]->+ dst /\ cutAt n R dst.
Definition capped n D Q d r m A :=
 visits n (S D) Q (dP d) (rowIn d r) m A /\ stops n d r m A.
Lemma visit_le n D Q P g m A u :
 u<=m -> visits n D Q P g m A -> visits n D Q P g u A.
Proof.
 intros L (F & S0 & T & E).
 split;[intros R j t c q a p w H;exact (F R j t c q a p w ltac:(lia))|].
 split;[intros R j t c w C h s p q H;exact (S0 R j t c w C h s p ltac:(lia))|].
 split;[intros R j t c w C y v s p q H;exact (T R j t c w C y v s p ltac:(lia))|].
 intros R j t c H. exact (E R j t c ltac:(lia)).
Qed.
Local Transparent present.
Theorem first_cut n D Q d r m A u :
 visits n (S D) Q (dP d) (rowIn d r) m A -> u<m ->
 failsPrice d r u -> landsUntil d r u -> capped n D Q d r u A.
Proof.
 intros V H F L. split;[exact (visit_le _ _ _ _ _ _ _ _ ltac:(exact (Nat.lt_le_incl _ _ H)) V)|].
 intros R z c C [P _].
 destruct (ledger_shape _ _ _ _ _ _ P) as (G & a & b & t & E & _). subst z.
 destruct (visit_cutoff n D Q A m d r u G a b t R c V H C F L)
   as (j & (J & dst & Run & End) & _).
 exists dst. split;[exact Run|].
 exists D,(Q u),d,r,u. exists j,G,a,b,t. exact (conj F (conj L (conj J End))).
Qed.
End lin3e647_cut.

Module lin3e647_shift.
Import lin3r_rules lin3e41_tow lin3e42_fast lin3e570_row lin3e635_stream lin3e572_step lin3e551_read lin3e257_forget lin3e636_ports lin3e640_quiet
 lin3e647_cut.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt rowIn present rowFund lin3e583_pass.routeActions lin3e632_row.exactRow cutAt.
Lemma residual n d r A m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> stops n d r m A ->
 j<=m<=j+3 -> (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst,c -[tm]->+ dst /\ cutAt n R dst.
Proof.
 intros Flat Stop J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exact (Stop _ _ _ H P).
 - destruct (quiet_steps d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & _).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (s & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   destruct (Stop _ _ _ Next End) as (dst & Path & Out).
   exists dst. exact (conj (progress_trans _ _ _ _ Move Path) Out).
Qed.
End lin3e647_shift.

Module lin3e647_price.
Import lin3e41_tow lin3e42_fast lin3e570_row lin3e630_seed lin3e635_stream lin3e572_step lin3e636_ports lin3e627_cost lin3e573_order lin3e587_edge
 lin3e647_cut lin3e647_shift.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand
 lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn present
 rowFund lin3e583_pass.routeActions lin3e632_row.exactRow.
Definition priceStop d r m u :=
 u<=m /\ (u=m \/ (dM d<rowPrice d r u)%Z) /\
 forall i,i<u -> (rowPrice d r i<=dM d)%Z.
Lemma price_stop d r m : exists! u, priceStop d r m u.
Proof.
 assert (G:exists u,priceStop d r m u).
 { induction m as [|m [u [L [E B]]]].
   - exists 0. split;[lia|]. split;[left;reflexivity|intros;lia].
   - destruct (lt_dec u m) as [J|J].
     + exists u. split;[lia|]. split;[destruct E as [E|E];[lia|right;exact E]|exact B].
     + assert (u=m) by lia. subst u.
       destruct (Z_le_dec (rowPrice d r m) (dM d)) as [Q|Q].
       * exists (S m). split;[lia|]. split;[left;reflexivity|].
         intros i H. destruct (Nat.eq_dec i m) as [->|N];[exact Q|apply B;lia].
       * exists m. split;[lia|]. split;[right;lia|exact B]. }
 destruct G as [u U]. exists u. split;[exact U|].
 destruct U as (L & E & B). intros v (M & H & C).
 destruct (Nat.lt_trichotomy u v) as [T|[T|T]];[pose proof (C _ T)| |pose proof (B _ T)];lia.
Qed.
Definition rowRules d r h :=
 LvD d /\ (0<=capital d r)%Z /\
 (forall i,(rowPrice d r i<=dM d)%Z -> rowFund d r i) /\
 (forall j,(forall i,h+4*j<=i<h+4*j+4 -> rowFund d r i) -> fourFund d r (h+4*j)) /\
 (forall i,failsPrice d r i -> landsUntil d r i).
Lemma cut_or_keep n D Q d r m A h lo u :
 0<lo -> lo<=m -> lin3e587_edge.inRange d r (lo-1) ->
 rowRules d r h -> capped n D Q d r m A -> priceStop d r m u ->
 lo<=u /\ capped n D Q d r u A.
Proof.
 intros H L [B C] (G & Pos & _ & _ & Y) V (U & E & F).
 assert (J:lo<=u).
 { destruct E as [E|E];[lia|]. apply Nat.nlt_ge. intro W.
   pose proof (row_order _ _ u (lo-1) G Pos ltac:(lia)). lia. }
 split;[exact J|]. destruct E as [->|E];[exact V|].
 destruct (Nat.eq_dec u m) as [->|W];[exact V|].
 assert (X:failsPrice d r u).
 { split;[exact G|]. split;[exact Pos|]. split;[lia|]. split;[split;[exact B|apply F;lia]|exact E]. }
 exact (first_cut n D Q d r m A u (proj1 V) ltac:(lia) X (Y _ X)).
Qed.
End lin3e647_price.

Module lin3e653_find.
Import lin3e41_tow lin3e570_row lin3e573_order lin3e627_cost lin3e647_price.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall
 lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand
 lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_row.profile
 lin3e584_plan.amount rowIn lin3e437_six.secondD rowPrice lin3e550_first.firstPrice lin3e565_tail.thirdLength rowFund lin3e647_cut.capped firstLoss
 lin3e632_row.exactRow.
Fixpoint boundary_at (ok:nat->bool) (m:nat) :=
 match m with 0=>0 | S j=>let i:=boundary_at ok j in if ok i then S i else i end.
Lemma boundary_spec ok m :
 let u:=boundary_at ok m in u<=m /\ (u=m \/ ok u=false) /\
 forall i,i<u -> ok i=true.
Proof.
 induction m as [|m IH];[cbn;split;[lia|split;[left;reflexivity|intros;lia]]|].
 cbn [boundary_at]. destruct IH as (L & E & H).
 destruct (ok (boundary_at ok m)) eqn:G.
 - split;[lia|]. split;[destruct E;[left;lia|discriminate]|].
   intros i I. destruct (Nat.eq_dec i (boundary_at ok m)) as [->|N];[exact G|apply H;lia].
 - split;[lia|]. exact (conj (or_intror G) H).
Qed.
Definition limitAt d r := boundary_at (fun i=>(rowPrice d r i<=?dM d)%Z).
Definition lostAt d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?dM d)%Z) (u/2).
Lemma limit_spec d r m : priceStop d r m (limitAt d r m).
Proof.
 unfold limitAt. destruct (boundary_spec (fun i=>(rowPrice d r i<=?dM d)%Z) m) as (L & E & H).
 split;[exact L|]. split.
 - destruct E as [E|E];[left;exact E|right;apply Z.leb_gt;exact E].
 - intros i I. apply Z.leb_le,H,I.
Qed.
Lemma limit_eq d r m u : priceStop d r m u -> limitAt d r m=u.
Proof.
 intro U. destruct (price_stop d r m) as (w & _ & W).
 exact (eq_trans (eq_sym (W _ (limit_spec _ _ _))) (W _ U)).
Qed.
Lemma lost_eq d r u j : firstLoss d r u j -> lostAt d r u=j.
Proof.
 intros ((J & G & F) & _).
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?dM d)%Z) (u/2)) as (L & E & H).
 fold (lostAt d r u) in L,E,H.
 destruct (Nat.lt_trichotomy (lostAt d r u) j) as [T|[T|T]];[|exact T|].
 - destruct E as [E|E];[lia|]. apply Z.leb_gt in E. pose proof (F _ T). lia.
 - pose proof (H j T) as U. apply Z.leb_le in U. lia.
Qed.
End lin3e653_find.

Module lin3e659_bound.
Import lin3e41_tow lin3e573_order lin3e9_unit lin3e653_find.
Local Open Scope nat_scope.
Definition wideMarker d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2).
End lin3e659_bound.

Module lin3e661_place.
Import lin3e41_tow lin3e34_tr lin3e573_order lin3e525_tick lin3e227_upper.
Local Open Scope nat_scope.
Definition installed d r u j :=
 let P:=dP d in let x:=valueAt d r u j in
 lvOf P (map (valueAt d r u) (seq 0 j),sixGap P,Some (Z.to_N (x-tollL P)),None).
End lin3e661_place.

Module lin3e664_solid.
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e34_tr lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order
 lin3e594_prefix lin3e594_pass lin3e544_head lin3e94_trunc.
Local Open Scope nat_scope.
Definition intact d r u j := solid (dP d) (saved d r u j).
Lemma take_intact d r u m j :
 j<=m -> intact d r u m ->
 intact d r u j /\ firstn j (passGaps d r u m)=passGaps d r u j.
Proof.
 intros J X. assert (E:firstn j (saved d r u m)=saved d r u j).
 { unfold saved,ledger. rewrite firstn_map,firstn_seq94 by exact J. reflexivity. }
 split.
 - unfold intact,solid in *. rewrite <-E. rewrite <-(firstn_skipn j _) in X.
   exact (proj1 (proj1 (Forall_app _ _ _) X)).
 - unfold passGaps,gapsOf. rewrite firstn_map,E. reflexivity.
Qed.
Lemma solid_gaps d r u j :
 LvD d -> intact d r u j ->
 map gz (passGaps d r u j)=map (gOut (KR (dP d))) (saved d r u j) /\
 Forall (fun g=>(4096<=g)%N) (passGaps d r u j).
Proof.
 intros _ W. unfold passGaps,gapsOf.
 unfold intact,solid in W. rewrite Forall_forall in W. rewrite map_map,Forall_map,Forall_forall.
 split;[apply map_ext_in|];intros x X;specialize (W x X);unfold gz,gOut.
 - rewrite Z2N.id by lia. lia.
 - lia.
Qed.
Lemma solid_record d r u j :
 LvD d -> intact d r u j -> j<=u ->
 let P:=dP d in let a:=rowIn d r u in let gs:=map gz (passGaps d r u j) in
 rAt (KR P) a gs=valueAt d r u j /\
 removelast (trR (KR P) a gs)=map (valueAt d r u) (seq 0 j).
Proof.
 intros D R H P a gs. unfold gs. rewrite (proj1 (solid_gaps _ _ _ _ D R)).
 change (rAt (KR P) a (map (gOut (KR P)) (saved d r u j))=valueAt d r u j /\
  removelast (newL P a (saved d r u j))=map (valueAt d r u) (seq 0 j)).
 rewrite <-(trR_last (KR P) _ _). unfold a,saved,rowIn.
 split.
 - exact (last_ledger _ _ _ (proj1 (proj2 D)) u j P H).
 - rewrite drop_ledger by (exact (proj1 (proj2 D)) || exact H).
   unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.
Theorem solid_pass d r u j :
 LvD d -> intact d r u j -> j<=u -> paidSteps d r u j ->
 CrossG [dcl d] (dP d) (rowIn d r u) (passGaps d r u j).
Proof.
 intros D R H W. apply partial_scan;[exact (proj2 (solid_gaps _ _ _ _ D R))|].
 rewrite (proj2 (solid_record _ _ _ _ D R H)).
 rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply W. lia.
Qed.
End lin3e664_solid.

Module lin3e664_prefix.
Import lin3e9_unit lin3e9_inv lin3e15_ucls lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e544_head
 lin3e653_find lin3e659_bound lin3e316_wide lin3e38_sz lin3e577_tick lin3e40_cross lin3e227_upper lin3e661_place lin3e664_solid lin3e567_order.
Local Open Scope nat_scope.
Definition viable d r :=
 LvD d /\ RegSz (dP d) /\ (0<=capital d r /\ dlo d<=r)%Z.
Lemma usable d r u :
 let h:=wideMarker d r u in
 viable d r -> h<=u/2 /\ intact d r (S u) h /\
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
Proof.
 intros h (D & A & B & R).
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (J & _ & G).
 fold (wideMarker d r u) in J,G. fold h in J,G.
 assert (Offer:forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
 { intros i I. split;[|apply Z.leb_le,G,I].
   pose proof (Nat.Div0.mul_div_le u 2).
   pose proof (mark_order d r 0 0 u i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ R V). }
 split;[exact J|]. split;[|exact Offer].
 unfold intact,solid,saved,ledger,tagged. replace (S u-1) with u by lia.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
 pose proof (proj2 (proj2 (wide_bounds _ A))).
 pose proof (Offer i ltac:(lia)) as L. unfold valueAt in L. lia.
Qed.
Definition permit d r u :=
 forall i,i<wideMarker d r u -> LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i)).
Theorem place_again d r u m :
 let h:=wideMarker d r u in let P:=dP d in
 viable d r -> permit d r u -> intact d r u m -> h<=m ->
 (tollL P<=valueAt d r u h)%Z ->
 intact d r (S u) h /\
 goesUp P (rowIn d r u) [(firstn h (passGaps d r u m),None,None)] [installed d r u h].
Proof.
 intros h P V Test Old B Pay.
 destruct (usable _ _ u V) as (J & New & L). fold h in J,New,L.
 split;[exact New|]. destruct (take_intact _ _ _ _ _ B Old) as [R E].
 rewrite E. intro X. pose proof (Nat.Div0.mul_div_le u 2).
 destruct V as (D & A & _).
 assert (Steps:paidSteps d r u h).
 { intros i I. split;[|exact (Test _ I)].
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (L i I))). }
 pose proof (solid_pass d r u h D R ltac:(lia) Steps) as Cross.
 destruct (solid_record d r u h D R ltac:(lia)) as [V W].
 destruct D as (Bound & _ & (Ok & Run & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) H0 Cross) as Act.
 cbv zeta in Act. fold P in V,W,Pos. rewrite V,W,<- (KR_KU _ H0) in Act.
 unfold tollL in Pay. exact (Act ltac:(lia) ltac:(lia)).
Qed.
End lin3e664_prefix.

Module lin3e665_align.
Import lin3e9_unit lin3e9_inv lin3e15_ucls lin3e41_tow lin3e573_order lin3e316_wide lin3e27_geo lin3e555_order.
Local Open Scope nat_scope.
Definition durable d r u :=
 forall v i,u<=v -> i<=u/2 -> (dlo d<=valueAt d r v i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r v i)).
Lemma aged_mark d r v i :
 LvD d -> i<=v ->
 (valueAt d r (S v) i=dlam d*valueAt d r v i+dkap d)%Z.
Proof.
 intros D I.
 assert (E:(capital d (valueAt d r (S v) i)=dlam d*capital d (valueAt d r v i))%Z).
 { rewrite !mass_mark by (exact D || lia). unfold gainAt.
   replace (S v-i) with (S (v-i)) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 pose proof (proj1 (proj2 D)) as L. unfold capital,vL in E.
 apply (Z.mul_reg_l _ _ (dlam d-1) ltac:(lia)). nia.
Qed.
Local Open Scope Z_scope.
Lemma next_digit l b c m x :
 0<m -> (b+(l-1)*c) mod m=0 -> x mod m=c -> (l*x+b) mod m=c.
Proof.
 intros M F X. apply Z.mod_divide in F;[|lia]. destruct F as [t T].
 replace (l*x+b) with (x+(t+(l-1)*(x/m))*m).
 - rewrite Z.mod_add by lia. exact X.
 - pose proof (Z.div_mod x m ltac:(lia)) as A. rewrite X in A.
   replace ((t+(l-1)*(x/m))*m) with (t*m+(l-1)*(m*(x/m))) by ring.
   rewrite <-T. replace (m*(x/m)) with (x-c) by lia. ring.
Qed.
Local Open Scope nat_scope.
Theorem later_aligned d r u :
 LvD d -> wide d -> ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z ->
 (forall i,i<=u/2 -> (valueAt d r u i mod mZ (dh d)=dc d)%Z) ->
 durable d r u.
Proof.
 intros D W R Init v i H I X.
 refine (proj1 (proj2 (wide_properties _ D W)) _ _ X).
 clear X. induction H as [|v H IH];[exact (Init _ I)|].
 rewrite aged_mark by (exact D || (pose proof (Nat.Div0.mul_div_le u 2);lia)).
 exact (next_digit _ _ _ _ _ (mZ_pos _) R IH).
Qed.
End lin3e665_align.

Module lin3e672_budget.
Import lin3e41_tow lin3e664_prefix lin3e665_align lin3e318_three lin3e9_unit lin3e227_upper lin3e573_order lin3e316_wide lin3e108_end lin3e108_tow
 lin3e15_cross lin3e15_ucls lin3e38_sz lin3e9_inv lin3e657_gap.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt
 lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e584_row.profile lin3e570_row.rowFund
 lin3e578_head.rootCall lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due lin3e594_prefix.passGaps lin3e661_place.installed lin3e659_bound.wideMarker UKg KR AP valueAt.
Lemma two_landings P :
 RegSz P -> (0<AP P /\ tollL P<=2*AP P)%Z.
Proof.
 intro A. pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 unfold tollL. rewrite (AP_R P A),(UK_R P A). lia.
Qed.
Lemma short_gap d r u h :
 let P:=dP d in let x:=valueAt d r u h in let g:=gapAt d r u h in
 viable d r -> rapid d -> h<u -> (AP P<x<tollL P)%Z ->
 (4096<=g)%N /\ (0<=Z.of_N g-4*(tollL P-x)-12)%Z.
Proof.
 intros P x g [D [A _]] (L & B & _) J X.
 pose proof (proj1 D). fold P in A,H.
 pose proof (two_landings _ A).
 pose proof (aged_mark d r (u-1) h D ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. fold x in E.
 assert (Y:(3*valueAt d r (u-1) h<=x)%Z).
 { destruct (Z_le_dec 0 (valueAt d r (u-1) h));nia. }
 pose proof (KR_R P A) as F. pose proof (AP_R P A) as V.
 pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 unfold g,gapAt. fold P. unfold tollL in X |- *. rewrite (UK_R P A) in X |- *.
 split;lia.
Qed.
Definition leanAt d x K :=
 let P:=dP d in let y:=(x-tollL P+tollL K)%Z in
 1<=K<P /\ dh d<=K /\ (x mod mZ (dh d)=dc d)%Z /\ RangeZG (dcl d) K y.
Lemma lower_landing d x K :
 wide d -> leanAt d x K ->
 let y:=(UKg K-(UKg (dP d)-x))%Z in
 (0<=y)%Z /\ LandG (dcl d) K (Z.to_N y).
Proof.
 intros (_ & _ & _ & Win) (J & L & X & R) y.
 assert (E:y=(x-UKg (dP d)+UKg K)%Z) by (unfold y;lia).
 rewrite E. unfold tollL in R. rewrite <-!UKg_C in R.
 split;[exact (Z.le_trans _ _ _ (N2Z.is_nonneg _) (proj1 R))|].
 exact (landG_down _ _ _ _ _ _ (proj1 J) Win L ltac:(lia) X R).
Qed.
End lin3e672_budget.

Module lin3e699_guard.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e223_cycle lin3e308_gate lin3e308_test lin3e502_date lin3e525_relay lin3e653_find.
Local Open Scope Z_scope.
Local Opaque Yq pK P0K lin3e137_cnt.cntA.
Definition charge k q := 160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (q+2)).
Definition turnsOK k q := charge k q <? 2^pK k.
Definition lastTurn k := boundary_at (turnsOK k) (P0K k).
Local Transparent Yq.
Lemma meter_formula k q :
 lin3e308_gate.amount k (20+8*q) (3+2*q)=Yq k 20 5*lam2^Z.of_nat q.
Proof.
 unfold lin3e308_gate.amount,Yq. rewrite !p2_pow.
 replace (Z.of_nat (2+(3+2*q)-2)) with (3+2*Z.of_nat q) by lia.
 replace (4*Z.of_nat (20+8*q)-6-8*(3+2*Z.of_nat q)) with (50+16*Z.of_nat q) by lia.
 change (4*Z.of_nat 20-6-8*Z.of_nat (5-2)) with 50.
 change (Z.of_nat (5-2)) with 3. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)), !Z.pow_add_r by lia.
 rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
Lemma gates_exact k q :
 (6<=k)%nat -> (first_date k<=q+2)%nat ->
 (gates k (20+8*(q+2)) (3+2*(q+2)) <-> turnsOK k q=true).
Proof.
 intros K L. rewrite (gates_test k _ _ ltac:(lia) (current_range k _ L)).
 unfold turnsOK,charge. rewrite Z.ltb_lt,meter_formula. reflexivity.
Qed.
End lin3e699_guard.

Module lin3e766_place.
Import lin3e41_tow lin3e108_end lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean
 lin3e103_asc lin3e9_inv lin3e20_zone lin3e227_upper lin3e9_unit lin3e15_cross lin3e8_arith lin3e11_inv lin3e40_cross lin3e672_budget lin3e32_lv2
 lin3e594_pass lin3e664_solid.
Local Open Scope nat_scope.
Local Opaque tollL KR valueAt passGaps rowIn AP.
Definition crossed P x G :=
 let g:=Z.to_N (Z.of_N G-4+4*x-KR P-tollL P) in
 ([Z.to_N (KR P+4-3*x);sixGap P],Some g,@None N).
Definition crossedRear P x G T := runsZ P [crossed P x G] T.
Lemma full_record d r u h :
 LvD d -> intact d r u h -> h<=u ->
 trR (KR (dP d)) (rowIn d r u) (map gz (passGaps d r u h)) =
   map (valueAt d r u) (seq 0 h) ++ [valueAt d r u h].
Proof.
 intros D I L. rewrite lin3e32_lv2.trR_split.
 destruct (solid_record d r u h D I L) as [A B]. rewrite A,B. reflexivity.
Qed.
Lemma slot_pass d r u h G :
 LvD d -> intact d r u h -> h<=u -> paidSteps d r u (S h) -> (4096<=G)%N ->
 CrossG [dcl d] (dP d) (rowIn d r u) (passGaps d r u h++[G]).
Proof.
 intros D I L Steps Y. apply partial_scan.
 - apply Forall_app. split;[exact (proj2 (solid_gaps _ _ _ _ D I))|]. constructor;[exact Y|constructor].
 - rewrite map_app. cbn [map]. rewrite lin3e11_inv.trR_snoc,(full_record _ _ _ _ D I L).
   apply Forall_app. split.
   + rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply Steps. lia.
   + constructor;[exact (Steps h (le_n _))|constructor].
Qed.
Local Transparent tollL passGaps valueAt.
Lemma slot_walk d r u h G T :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> intact d r u h -> h<=u -> paidSteps d r u (S h) ->
 (4096<=G)%N -> (KR P+tollL P+4<=Z.of_N G)%Z ->
 exists w,walks P (rowIn d r u) [(passGaps d r u h++[G],None,None)] T w T /\
 runsZ P w T=trailRuns (passGaps d r (S u) h) (crossedRear P x G T).
Proof.
 intros P x V I L Steps Y Bound.
 destruct V as (D & Sz & _). pose proof (slot_pass _ _ _ _ _ D I L Steps Y) as C.
 pose proof (full_record _ _ _ _ D I L) as Rec. fold P x in Rec.
 pose proof (proj1 (solid_record _ _ _ _ D I L)) as Last. fold P x in Last.
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (H:1<=P) by (pose proof (proj1 Sz);unfold P;lia).
 pose proof (proj1 (Steps h (le_n _))) as Pos. fold x in Pos.
 assert (Cost:(0<=tollL P)%Z).
 { assert (E:UKg P=tollL P) by exact (UKg_C P). rewrite <- E. pose proof (AP_UKg P H). pose proof (proj1 (two_landings P Sz)). lia. }
 destruct (crossed P x G) as [[gs a] b] eqn:E.
 exists [(passGaps d r (S u) h++gs,a,b)]. split.
 - unfold crossed in E. injection E as <- <- <-.
   intros X B. apply ascV_W.
   pose proof (ascV_placeG _ _ X _ _ None [] Ok Step ltac:(lia) H C) as A.
   cbv zeta in A. fold P in A. rewrite !map_app in A. cbn [map] in A. rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.rAt_snoc,Rec,Last,
      <- (KR_KU P H),map_app in A. cbn [map] in A.
   fold (tollL P) in A. rewrite <-app_assoc in A.
   unfold passGaps,gapsOf,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
   unfold gz in A. exact (A ltac:(lia) ltac:(lia)).
 - unfold crossedRear. rewrite E. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
End lin3e766_place.

Module lin3e767_stock.
Import Individual62 lin3e9_unit lin3e41_tow lin3e530_ledger lin3e567_order lin3e570_row lin3e573_order lin3e594_pass lin3e664_prefix lin3e665_align.
Local Open Scope nat_scope.
Local Opaque KR AP rowIn.
Lemma all_steps d r u :
 viable d r -> durable d r u -> (rowPrice d r u<=AP (dP d))%Z ->
 paidSteps d r u (S (u/2)).
Proof.
 intros (D & Sz & Cap & Lo) Long B i H.
 assert (U:u/2<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (mark_order d r 0 0 u i D Cap (le_n _) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
 pose proof (mark_order d r u i u (u/2) D Cap ltac:(lia) U (le_n _) ltac:(lia)) as C.
 change (valueAt d r u i<=rowPrice d r u)%Z in C.
 assert (Q:valueAt d r 0 0=r).
 { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
 rewrite Q in A. pose proof (proj1 (proj2 (proj2 (proj2 D)))).
 split;[lia|apply Long;lia].
Qed.
End lin3e767_stock.

Module lin3h92_meter.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e137_cnt lin3e223_cycle lin3e308_gate lin3e308_test lin3e368_origin lin3e653_find.
Local Open Scope Z_scope.
Local Opaque pK P0K cntA.
Definition measuredL k q := Yq k 17 4*lam2^Z.of_nat (q+2).
Definition chargeL k q := 160*1021*256*1021*measuredL k q.
Definition turnsOKL k q := chargeL k q <? 2^pK k.
Lemma meter_formulaL k q :
 lin3e308_gate.amount k (17+8*q) (2+2*q)=Yq k 17 4*lam2^Z.of_nat q.
Proof.
 unfold lin3e308_gate.amount,Yq. rewrite !p2_pow.
 replace (Z.of_nat (2+(2+2*q)-2)) with (2+2*Z.of_nat q) by lia.
 replace (4*Z.of_nat (17+8*q)-6-8*(2+2*Z.of_nat q)) with (46+16*Z.of_nat q) by lia.
 change (4*Z.of_nat 17-6-8*Z.of_nat (4-2)) with 46.
 change (Z.of_nat (4-2)) with 2. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)), !Z.pow_add_r by lia.
 rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
Lemma gates_exactL k q :
 (7<=k)%nat -> (lin3h05_origin.first_dateO true k<=q+2)%nat ->
 (gates k (17+8*(q+2)) (2+2*(q+2)) <-> turnsOKL k q=true).
Proof.
 intros K L.
 rewrite (gates_test k _ _ ltac:(lia) (lin3h05_origin.current_rangeO true k _ L)).
 change (lin3h05_origin.indexO true (q+2)) with (17+8*(q+2))%nat.
 change (lin3h05_origin.countO true (q+2)) with (2+2*(q+2))%nat.
 unfold turnsOKL,chargeL,measuredL. rewrite Z.ltb_lt,meter_formulaL. reflexivity.
Qed.
Local Transparent pK.
Lemma count_gen (o:bool) n Q : (8*Q+45<=kL (S n))%nat -> (2*lin3h05_origin.pairsO o (S Q)<=cntA (S n) o)%nat.
Proof.
 intro H. unfold lin3h05_origin.pairsO.
Local Transparent cntA.
unfold cntA.
Local Opaque cntA.
destruct o;cbn [origin];destruct (Nat.even (S n));lia.
Qed.
Definition lastTurnL k := lin3e653_find.boundary_at (turnsOKL k) (P0K k).
End lin3h92_meter.

Module lin3i38_budget.
Import lin3e27_geo lin3e35_kap lin3e83_law.
Local Open Scope Z_scope.
Local Notation turnsOKL := lin3h92_meter.turnsOKL.
Local Opaque P0K lin3e137_cnt.cntA.
Local Transparent pK.
Lemma meter_pos k : 1<=Yq k 17 4.
Proof.
 unfold Yq,cqK,uK. rewrite !p2_pow.
 change (Z.of_nat (4-2)) with 2. change (4*Z.of_nat 17-6-8*2) with 46.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)).
 assert (1<=1021^2*2^46) by (vm_compute;discriminate). nia.
Qed.
Lemma charge_lateL k q : turnsOKL k q=true -> (35*(q+2)<P0K k)%nat.
Proof.
 unfold lin3h92_meter.turnsOKL,lin3h92_meter.chargeL,lin3h92_meter.measuredL,pK. rewrite Z.ltb_lt. intro H.
 pose proof (meter_pos k) as U.
 assert (L:2^35<=lam2) by (unfold lam2;lia).
 assert (V:2^(35*Z.of_nat (q+2))<=lam2^Z.of_nat (q+2)).
 { rewrite (Z.pow_mul_r 2 35) by lia. apply Z.pow_le_mono_l. lia. }
 assert (W:2^(35*Z.of_nat (q+2))<2^Z.of_nat (P0K k)).
 { refine (Z.le_lt_trans _ _ _ _ H).
   pose proof (Z.pow_pos_nonneg 2 (35*Z.of_nat (q+2)) ltac:(lia) ltac:(lia)) as Py.
   set (x:=lam2^Z.of_nat (q+2)) in *. clearbody x.
   set (y:=2^(35*Z.of_nat (q+2))) in *. clearbody y. set (Y:=Yq k 17 4) in *. clearbody Y. clear - U V Py.
   assert (X1:x<=Y*x) by nia. lia. }
 apply Z.pow_lt_mono_r_iff in W;lia.
Qed.
Local Opaque pK.
End lin3i38_budget.
