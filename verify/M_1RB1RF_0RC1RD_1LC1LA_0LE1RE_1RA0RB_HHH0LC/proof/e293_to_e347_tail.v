(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c2_to_c9_glue c3_to_d28_climb d0_to_e12_ret e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e197_to_e213_contact e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope e22_to_e122_dig e22_to_e55_even e232_to_e493_land
 e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e267_to_e581_range e27_to_e38_up e292_account_to_send
 e292_to_e348_band e292_to_e624_price e30_to_e40_chk e38_to_e579_speed e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e74_to_e196_spill
 m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e293_walk.
Import lin3r_round lin3b2_rle lin3c3_marker lin3e20_asc lin3e9_inv lin3e9_ret lin3c9_glue lin3e292_return lin3e25_body lin3e61_bnd lin3e197_span
 lin3e242_fall.
Definition afterWord (o:bool) e :=
 if o then lin3e52_even.fzV e 0inf
 else mk6 *> lin3e197_span.behind e 0 0inf.
Lemma as_walk o e l Bs a : (2<=a)%N ->
 exists R R0 Us b, afterWord o e=den R 0inf /\
 ge2 Us /\ (2<=b)%N /\
 backState o e (ls l (btoks Bs)) (N.to_nat a)=Walk l (Us++Bs) b R0 /\
 gapsR Us ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (a-2)) *> den R 0inf.
Proof.
 intro A. destruct o.
 - destruct (Fin_fzV61 e) as (R & E).
   exists R,R,(@nil N),a. split;[exact E|]. split;[constructor|].
   split;[exact A|]. split;[unfold backState,Walk;rewrite E;reflexivity|reflexivity].
 - assert (B:Fin (lin3e197_span.behind e 0 0inf)).
   { unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
     apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exists (@nil run);reflexivity. }
   destruct (Fin_app mk6 _ B) as (R & F). destruct B as (R0 & E).
   exists R,R0,[a],2%N. split;[exact F|].
   split;[repeat constructor;exact A|]. split;[exact (N.le_refl _)|]. split.
   + unfold Walk,backState,exit4,lin3w_wipe.CHr. rewrite <-E,btoks_app,ls_app. reflexivity.
   + rewrite <-E,<-F. reflexivity.
Qed.
End lin3e293_walk.

Module lin3e293_unwind.
Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e230_cost lin3r_rules lin3r_round lin3b2_rle lin3e257_gate lin3e257_budget lin3e20_asc
 lin3e9_inv lin3e279_rows lin3e34_tr lin3e9_ret lin3c9_glue lin3e223_place lin3e280_gap lin3m2_ahalf lin3e292_room lin3e292_return lin3e292_choose
 lin3e293_walk lin3e292_send lin3e93_sweep.
Fixpoint receipt ds (ss:list lst) r p {struct ds} : bool*N :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let far:=Z.to_N (thirdGap P gf) in
    match tail with
    | []=>(choice P x g far,amount P x g far p)
    | _::_=>receipt tail t (forecast d r (length rs,G,Some g,Some gf)) p
    end
 | _,_=>(false,0%N)
 end.
Definition rebuilt_tail ds p (answer:bool*N) R :=
 let o:=fst answer in
 afterWord o (sizeAt o (child_size ds) p)=den R 0inf /\
 (2<=snd answer)%N /\ (p4 (p+child_size ds)<=Z.of_N (snd answer-2))%Z.
Local Opaque choice amount thirdGap outR coin forecast restored bigToken lin3e276_trail.left_labels lin3e276_enter.measured_child.
Theorem direct_unwind ds ss r s n l Rt p c :
 let answer:=receipt ds ss r p in let a:=snd answer in
 separation (child_size ds) p -> WOv (S (S p)) *> 0inf=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists R R0 Bs b, rebuilt_tail ds p answer R /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l answer a A E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|e t].
 - destruct T as (-> & Stop). rewrite <-E in Stop.
   destruct (send_direct _ _ _ _ _ _ p _ _ A M Stop) as (K & V & Run).
   set (o:=fst answer).
   destruct (as_walk o (sizeAt o (child_size [d]) p) l Bs a K) as (R & R0 & Us & b & F & Ge & L & Eq & Gap).
   change (c -[tm]->+ backState o (sizeAt o (child_size [d]) p) (ls l (btoks Bs)) (N.to_nat a)) in Run.
   rewrite Eq in Run.
   exists R,R0,(Us++Bs),b. split;[exact (conj F (conj K V))|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split;[exact Run|].
   rewrite lin3e9_ret.gapsR_app,Gap. exact (restore_row _ _ _ _ _ _ a R X).
 - destruct (IH z _ u m (ls l (btoks Bs)) A E T)
     as (R & R0 & Us & b & F & Ge & L & Run & Gap).
   exists R,R0,(Us++Bs),b. split;[exact F|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact L|]. split.
   + unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
   + rewrite lin3e9_ret.gapsR_app,Gap,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r (rs,G,Some g,Some gf))
       (rebuild (e::t) z (forecast d r (brief (rs,G,Some g,Some gf))) a R) X).
Qed.
End lin3e293_unwind.

Module lin3e294_result.
Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e230_cost lin3e263_age lin3e38_up lin3e257_gate lin3e257_budget lin3e279_rows
 lin3e273_local lin3e257_free lin3e20_zone lin3e263_rule lin3e259_linked lin3e257_counts lin3e263_tick lin3e259_shape lin3e258_scale lin3e292_send
 lin3e293_unwind lin3e287_test lin3e294_gate.
Definition finish d r (v:lin3e257_budget.fields) p : bool*N :=
 match v with
 | (j,_,Some g,Some gf)=>
   let P:=dP d in let x:=outR d r j in let far:=Z.to_N (thirdGap P gf) in
   (choice P x g far,amount P x g far p)
 | _=>(false,0%N)
 end.
Lemma last_size n (D:nat->ldat) :
 child_size (D 0::row_tail n D)=S (Pnx (dP (D n))).
Proof.
 revert D. induction n as [|n IH];intro D;[reflexivity|exact (IH (fun i=>D (S i)))].
Qed.
Local Opaque forecast lin3e259_origin.incoming lin3e259_origin.recover outR payable last_test choice amount thirdGap.
Lemma edge_result n (D:nat->ldat) mode Q r top s t p :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 timed ds (s::t) mode Q top -> stop_checks ds mode Q r top ->
 receipt ds (s::t) r p=finish (D n) (last_counter n D mode Q r) top p.
Proof.
 revert D mode Q r s t. induction n as [|n IH];intros D mode Q r s t ds L K T F X Tests.
 - destruct X as [_ [_ <-]]. destruct s as [[[rs B] [g|]] [gf|]];reflexivity.
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) F) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   cbv zeta in E. rewrite P,M in E.
   unfold ds in Tests. cbn [row_tail stop_checks valueAt] in Tests. rewrite (proj1 E) in Tests.
   destruct Tests as (C & Pay & Next).
   assert (R:rise (D 0) mode Q r=u).
   { unfold rise. unfold fullAt in C. apply Nat.eqb_eq in C. rewrite <-C. exact (proj2 E). }
   destruct (full_form _ _ _ A C) as (rs & B & g & gf & ->).
   pose proof (paid_forecast _ _ _ _ _ _ _ _ _ (proj1 L) J (proj1 T) F Init Pay) as W.
   rewrite W in Next.
   unfold ds. assert (El:forall x0 x1 x2 x3 x4,last_counter (S x0) x1 x2 x3 x4=ltac:(let t:=eval cbn [last_counter] in (last_counter (S x0) x1 x2 x3 x4) in exact t)) by (intros;unfold last_counter at 1;cbv beta iota;reflexivity). rewrite El. cbn [row_tail receipt]. rewrite R.
   change (receipt (D 1::row_tail n (fun i=>D (S i))) (z::t)
    (forecast (D 0) r (brief (rs,B,Some g,Some gf))) p=finish (D (S n)) (last_counter n (fun i=>D (S i)) (older mode) (upperTime mode Q) u) top p).
   rewrite W.
   exact (IH (fun i=>D (S i)) (older mode) (upperTime mode Q) u z t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Y Next).
Qed.
End lin3e294_result.

Module lin3e294_compact.
Import lin3e277_live lin3e41_tow lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e263_age lin3e38_up lin3e279_rows lin3e137_cnt
 lin3e264_step lin3e20_zone lin3e255_base lin3e263_rule lin3e41_fin lin3e38_k2 lin3e257_measured lin3e270_complete lin3e221_loop lin3e258_scale
 lin3e293_unwind lin3e284_period lin3e287_level lin3e288_table lin3e287_test lin3e294_gate lin3e263_period lin3e294_result.
Local Opaque buildAt lin3e273_local.payable lin3e227_relay.balanceAt last_counter child_size timed cntA TInv.
Theorem compact_edge n irr l Rt v x u y a j w A b Q top c m span :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let ds:=layout d f p b Q in
 let mode:=established A 1 b in let r:=currentR ka A Q in
 let test:=edge_test (S m) D mode Q r top in
 let answer:=finish (D (S m)) (last_counter (S m) D mode Q r) top span in
 extraCount b Q=m -> Q+1=16*b+cycle_length m -> uniform (S m) D ->
 2*pairsAt A Q<=N -> compactInv n N l Rt d f p A b Q top c ->
 child_size ds=S (Pnx (dP (D (S m)))) /\
 (stop_turn ka d f p A b Q top <-> test) /\
 (test -> receipt ds (buildAt ds mode Q r top) r span=answer).
Proof.
 intros ka N d f p D ds mode r test answer C Date G L H.
 assert (E:D 0::row_tail (S m) D=ds).
 { unfold ds,layout,D,table_at. rewrite profile_tail,C. reflexivity. }
 split;[rewrite <-E;apply last_size|].
 assert (Z:extra ds d mode Q=[d]).
 { assert (Eq:Q=firstTime (length (d::f::map p (seq 0 (extraCount b Q)))) b).
   { cbn [length]. rewrite map_length,seq_length,C. unfold firstTime,cycle_length in *. lia. }
   unfold ds,layout. rewrite Eq at 2. exact (proj1 (first_growth d f _ d A b)). }
 pose proof (level_profile (S n) irr Q A b a j w v x u y L) as T.
 cbv zeta in T. replace (S n+3) with ka in T by (unfold ka,level;lia).
 change (TowD ds) in T.
 set (ss:=buildAt ds mode Q r top).
 change (timed ds ss mode Q top /\
    TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c) in H.
 destruct H as (X & B & Al & _).
 unfold stop_turn. fold ds mode r ss.
 rewrite <-E in T,X,B,Z |- *.
 destruct ss as [|s t];[contradiction|].
 assert (K:fixedClass (D 0)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (F:Firstd d r (rsOf s)) by exact (proj2 Al).
 pose proof (edge_iff (S m) D mode Q r top s t d T K B F X G Z) as I0.
 split;[exact I0|]. intro M.
 exact (edge_result (S m) D mode Q r top s t span T K B F X (proj2 I0 M)).
Qed.
End lin3e294_compact.

Module lin3e347_tail.
Import lin3k_phi lin3b1_jump lin3e123_tg lin3e51_sweepv lin3e51_vseg lin3e111_item lin3e123_chk lin3e197_span lin3e293_walk lin3e17_val lin3e0_fastphi
 lin3d25_train.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition terminal_train p :=
 [DBt (N.of_nat p) 1; DBt 3 (N.of_nat (p-3)); DBt 2 1; DBt 1 1; DBt 0 1].
Lemma terminal_split k : dtsN (3+k)=dsegN 3 k++dtsN 3.
Proof.
 induction k as [|k IH];[reflexivity|].
 rewrite Nat.add_succ_r. cbn [dtsN dsegN app]. rewrite IH. reflexivity.
Qed.
Lemma terminal_segments p : 3<=p ->
 segsOK (dtsN (S p)) (map toSeg (terminal_train p)).
Proof.
 intro H. unfold terminal_train. cbn [map toSeg]. rewrite !Nat2N.id.
 change (N.to_nat 0) with 0. change (N.to_nat 1) with 1.
 change (N.to_nat 2) with 2. change (N.to_nat 3) with 3.
 cbn [segsOK]. exists (dtsN p). split.
 - change (dtsN (S p)=(6*LpF (p+0))%N::dtsN p). rewrite Nat.add_0_r. reflexivity.
 - exists (dtsN 3). split.
   + pose proof (terminal_split (p-3)) as E. replace (3+(p-3)) with p in E by lia. exact E.
   + exists (dtsN 2). split;[reflexivity|]. exists (dtsN 1). split;[reflexivity|].
     exists ([]:list N). split;reflexivity.
Qed.
Lemma terminal_word p : 1<=p ->
 afterWord false (S p) = itemsV [XO (OA (dtsN (S p)) 0%N)] 0inf.
Proof.
 intro H. unfold afterWord,lin3e197_span.behind.
 replace (S p-1) with p by lia.
 rewrite dts_train by exact H.
 change (dtsN (S p)) with ((6*LpF p)%N::dtsN p).
 cbn [itemsV objsV map trainR]. rewrite LpF_eq,LpN_eq.
 replace (N.to_nat (6*N.of_nat (Lp p))) with (6*Lp p) by lia. reflexivity.
Qed.
End lin3e347_tail.
