From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e111_conv_to_int
 e112_to_e216_room e122_to_i44_rear e134_to_i06_rear e15_to_e17_bval e20_to_xh4_ser e221_to_e308_gate e331_to_e709_stage e33_to_e108_tow
 e37_to_e127_toti e445_to_i49_final e450_to_xw2_fold e702_to_xu6_ser e708_to_v21_tight e83_to_e105_model e89_to_e701_range f01_to_f03_head
 f10_to_f10_stage.
From BusyCoq Require BB62 Helper.
From L3 Require lin3xu6_core lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3b2_rle lin3d28_dd lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e35_kap lin3e707_cost lin3e105_skel lin3e93_sweep lin3k_phi lin3b1_jump lin3xe0_trail lin3xv8_fstep.
Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_walk lin3e707_token lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3e714_reserve
 lin3f10_guard lin3i03_meter lin3e331_unit lin3e105_skel lin3e93_sweep lin3f10_train lin3k_phi lin3b1_jump lin3xe0_trail lin3xv8_fstep lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The register reading of a fallen head. fallTrain: the token, the blocks that the fall left (bs, latest first: read in reverse), then the dead
   train of Lf+1 markers. For any chain of falls and either head digit. *)
Definition fallTrain (t:Z) (bs:list N) (Lf:nat) : list N := [Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs)++dtsN (S Lf).
Lemma fall_denE k t bs Lf g R2 : (1<=Lf)%nat ->
 den (fallObjE k t bs Lf g [] R2) 0inf=
 lin3d25_train.trainR (List.map N.to_nat (fallTrain t bs Lf)) (Dd *> [S0]^^(N.to_nat g) *> den R2 0inf).
Proof.
 intro L1. unfold fallObjE. unfold fallRuns. rewrite trailRuns_den,trRuns_den,endRuns_den.
 cbn [lin3e20_zone.trailRuns]. rewrite markers.
 unfold fallGs. change (lin3e24_law.frB (PK k-1) 0) with (@nil N). cbn [rev List.map app].
 unfold fallTrain.
 assert (E:exists x,Lf=S x) by (exists (Lf-1);lia). destruct E as (x & E). rewrite E.
 rewrite (dts_train (S x)) by lia.
 rewrite <-!lin3d31_child.trainR_app.
 rewrite !map_app. cbn [List.map app dtsN].
 replace (N.to_nat (Z.to_N t-2)) with (N.to_nat (Z.to_N (t-2))) by lia.
 replace (N.of_nat (6*Lp (S x))) with (6*LpF (S x))%N by (rewrite LpF_eq,LpN_eq;lia).
 rewrite <-!app_assoc. reflexivity.
Qed.
Theorem fall_readE r k t b0 bs Lf j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+length bs+3+Lf<=lin3e707_train.ceiling k -> S Lf<=PK k ->
 Forall (broad k) ([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 snugR r k j h q 2 s ->
 exists d,vtrain s (fallTrain t (b0::bs) Lf)=Some d /\ snugR r k j h (q+length bs+3+Lf) 2 d.
Proof.
 intros R0 K J Q C Lp0 FB B0 Rs F.
 assert (Ln:length ([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs))=1+length bs) by (rewrite length_app,length_map,length_rev;reflexivity).
 destruct (broad_train_r r k j h _ (b0-2)%N R0 K J FB B0 q 2 s Q ltac:(rewrite Ln;lia) F) as (b & Eb & D).
 rewrite Rs,Ln in D.
 destruct (units_read_r r k j h (S Lf) R0 K J Lp0 (q+(1+length bs)+1) b ltac:(lia) D) as (d & V & Tt).
 exists d. split.
 - unfold fallTrain. cbn [rev]. rewrite map_app. cbn [List.map].
   replace ([Z.to_N (t-2)]++(List.map (fun b=>(b-2)%N) (rev bs)++[(b0-2)%N])++dtsN (S Lf)) with ((([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs))++[(b0-2)%N])++dtsN (S Lf)) by (rewrite <-!app_assoc;reflexivity).
   rewrite vtrain_app,Eb. exact V.
 - replace (q+length bs+3+Lf) with (q+(1+length bs)+1+S Lf) by lia. exact Tt.
Qed.
(* the walk of the words and then the fallen head, any nesting depth m, both head digits *)
Theorem fall_walkX x m r k n t u os T b0 bs Lf g R2 : x<=1 ->
 rOK r -> 3<=k -> seriesL k n t u os -> 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 forall f q s,(x=0 -> f=false) -> 64<=q -> q+u*(PK k+3)+n+m<=lin3e707_train.ceiling k+t -> phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phaseQ r (p4 (PK k)) x b w 2 d /\
  w+1+t=q+u*(PK k+3)+n+m /\
  den (runsL k os (fallObjE k T (b0::bs) Lf g [] R2)) 0inf=obj (Dd *> [S0]^^(N.to_nat g) *> den R2 0inf).
Proof.
 intros X01 R0 K H L1 Lp1 Lb FB B0 Rs f q s Xf Q C F b.
 destruct (words_walk x r k _ _ _ _ X01 R0 K H f q s Q ltac:(lia) (start_phase _ _ _ _ _ _ Xf F)) as (d & w & obj & len & St & A & W & I & Eq). fold b in A.
 pose proof (phase_bounds x b w X01) as (Wq & _).
 destruct (fall_readE r k T b0 bs Lf (if b then KE else K1) (if b then x else 1-x) (startQ x b w) d
   R0 K ltac:(destruct b;discriminate) ltac:(lia) ltac:(lia) Lp1 FB B0 Rs A) as (e & V & P).
 replace (startQ x b w+length bs+3+Lf) with (startQ x b (w+length bs+3+Lf)) in P by (unfold startQ;lia).
 exists e,(w+length bs+3+Lf). do 2 eexists. split;[exact (StepM_trans _ _ _ _ _ _ _ St (trainM_ok _ _ _ V))|].
 split;[exact P|]. split;[clear - I Lb;lia|]. rewrite Eq,(fall_denE k T (b0::bs) Lf g R2 L1). reflexivity.
Qed.
(* Behind the walk: the closing gap g, the shorter train A of PK-1-m markers, its gap w, then any runs O: exit KV, digit x, residue 3, for any depth m and
   either head digit. *)
Theorem fall_rear m x r k f w0 nt sd u os T b0 bs Lf g w (O:list lin3b2_rle.run) d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) ->
 6<=k -> 1<=sd<=8 -> seriesL k nt sd u os -> 4<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m -> m<=P0K k ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k))%Z -> rN g=2 ->
 (p4 (P0K k)<=Z.of_nat w<=64*p4 (upperP k))%Z -> rN (N.of_nat w)=3 ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepM d0 obj len e /\ q+sd+x=w0+u*(PK k+3)+nt+PK k+4 /\ 66<=q /\ q+2*PK k+4<=lin3e707_train.ceiling k /\
  margin (r+1) (p4 (upperP k)) KV x q 3 e /\
  den (runsL k os (fallObjE k T (b0::bs) Lf g [] (lin3e20_den.trainRunsN (dtsN (PK k-S m)) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::O)))) 0inf=obj
   (den O 0inf).
Proof.
 intros X01 Xf R0 (R1 & Rc) K7 Sd Ser (U4 & Ub) Tb (W0l & W0h) FB B0 Rs L1 Lp1 Lb Mb (G1 & G2) Gr Wn Wr D1.
 assert (K:3<=k) by lia.
 destruct (lin3h96_series.scales k u K (conj U4 Ub)) as ((Big & B1 & B2) & PKe & _ & Mu & Mu4 & Sq & _ & Cl).
 destruct (fall_walkX x m r k nt _ u os T b0 bs Lf g (lin3e20_den.trainRunsN (dtsN (PK k-S m)) ([(S1,12%N);(S0,1%N);
   (S1,2%N)]++(S0,N.of_nat w)::O)) X01 R0 K Ser L1 Lp1 Lb FB B0 Rs f w0 d0 Xf
   W0l ltac:(lia) D1) as (d1 & w1 & obj & len & Step & Lv & I & Eq).
 set (b:=lastSide f u) in *.
 destruct (lin3xu6_core.close_train r k x b w1 d1 g (N.of_nat w) (PK k-S m) X01 R0 R1 Rc K
   ltac:(lia) ltac:(lia) ltac:(lia) (conj G1 G2) Gr ltac:(rewrite nat_N_Z;exact Wn) Lv)
   as (e1 & e & V1 & V & M). rewrite Wr in M.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ [] _ _ V1) (fullM_motion _ _ _ _ V))) as Run.
 eexists. do 2 eexists. exists e. split;[exact Run|]. split;[|split;[|split;[|split;[exact M|]]]].
 - clear - X01 I PKe Mb;lia.
 - clear - X01 I Sd U4 W0l;lia.
 - rewrite Cl. clear - I Mu Tb Sq W0h Sd PKe Mb;lia.
 - rewrite Eq,lin3e20_den.trainRunsN_den. reflexivity.
Qed.
