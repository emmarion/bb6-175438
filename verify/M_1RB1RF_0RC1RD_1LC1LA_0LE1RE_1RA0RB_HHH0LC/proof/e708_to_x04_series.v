(* 10 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train
 e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie
 e331_pack_to_pack e33_to_e115_p10 e451_to_e451_guard e456_branch_to_branch e477_to_f03_head e51_to_e111_item e51_to_e93_frz e52_to_e53_q3
 e708_to_e709_stage e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e89_to_e701_range
 e92_to_e509_factor e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e708_spacing.
Import List lin3e83_law lin3e134_fast lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
Local Open Scope nat_scope.
Fixpoint spaced d n (ms:list (nat*option nat)) :=
 match ms with []=>True | (m,_)::tl=>m+d<=n /\ spaced 3 (m+1) tl end.
Lemma gen_space c p v : forall x a l,
 bracket c x a ->
 (forall d n,a+d<=n -> spaced d n (map fst l)) ->
 let out:=genR c p (x+8) v a (1021^Z.of_nat a) l in
 forall d n,final_count c x a v+d<=n -> spaced d n (map fst out).
Proof.
 induction v as [|v IH];intros x a l B H out;[exact H|].
 pose proof (next_bracket _ _ _ B) as J.
 set (j:=a+stride c x a) in *.
 assert (Q:a+4<=j<=a+5) by (unfold j,stride;destruct (_ <? _)%Z;lia).
 unfold out. cbn [genR final_count]. rewrite (choose _ _ _ J 8 a ltac:(lia)).
 apply IH;[exact J|]. intros d n D. cbn [map fst spaced].
 split;[exact D|apply H;lia].
Qed.
End lin3e708_spacing.

Module lin3e709_render.
Import lin3e35_kap lin3e707_token lin3e108_l1s lin3e708_shape lin3e331_unit lin3e51_sweepv lin3e107_cfold lin3e709_body lin3e709_stage lin3b2_rle
 lin3e20_zone lin3e9_inv lin3e108_l1 lin3e12_ret lin3e17_val lin3d31_child lin3e107_sweep lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition wordSide k o := objsV [view k o].
Lemma render_word k G n m o os R :
 3<=k -> emitted k G n m o ->
 den (runsL k (o::os) R) 0inf=
 wordSide k o (trailR (pending o) (den (runsL k os R) 0inf)).
Proof.
 intros K D. pose proof (proj1 (large_scale k K)) as U.
 destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - unfold wordSide,view. cbn [runsL fst snd pending core lastG objsV].
   unfold runsA. rewrite trRuns_den,endRuns_den,trailRuns_den,dts_train by (unfold PK;lia). reflexivity.
 - unfold wordSide,view. cbn [runsL pending core lastG objsV].
   unfold leanRuns. rewrite trailRuns_den,trRuns_den,endRuns_den,trailRuns_den.
   rewrite lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
Qed.
Lemma word_law k o s d :
 vobj s (view k o)=Some d ->
 StepOKC s (wordSide k o) (olen [view k o]) d.
Proof.
 intro E. apply sweep_lawC. unfold view in *. cbn [vsweepX vobjX]. rewrite E. reflexivity.
Qed.
End lin3e709_render.

Module lin3e709_walk.
Import lin3e35_kap lin3e707_token lin3e108_l1s lin3e707_train lin3e331_unit lin3e107_cfold lin3e709_body lin3e709_stage lin3b2_rle lin3e9_inv
 lin3e709_render.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lastSide (f:bool) u := xorb f (Nat.even u).
Lemma nextSide f u : lastSide f (S u)=lastSide (negb f) u.
Proof.
 unfold lastSide. rewrite Nat.even_succ. unfold Nat.odd.
 destruct f,(Nat.even u);reflexivity.
Qed.
End lin3e709_walk.

Module lin3f11_walk.
Import lin3e105_skel lin3e35_kap lin3e37_lean lin3e707_cost lin3e707_token lin3e108_l1s lin3e707_train lin3e708_shape lin3e709_body lin3e709_stage
 lin3f10_guard lin3f10_train lin3f10_stage lin3f10_first lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition phaseM r k (f:bool) q :=
 if f then snugR r k KE 0 q 2 else snugR r k K1 1 q 2.
Definition leavingM r k (f:bool) q :=
 if f then snugR r k KV 0 q 1 else snugR r k KE 0 q 1.
Definition gainM (f:bool) := if f then 1 else 3.
Definition offM (f:bool) u := if Nat.even u then (if f then 0 else 2) else 1.
Lemma offM_step f u : 1<=u -> offM f (S u)+2=offM (negb f) u+gainM f.
Proof.
 unfold offM,gainM. rewrite Nat.even_succ. unfold Nat.odd.
 destruct f,(Nat.even u);cbn;lia.
Qed.
Theorem word_readM r k G n m o f q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> phaseM r k f q s ->
 exists d,vobj s (view k o)=Some d /\ leavingM r k f (q+length (core k o)+3) d.
Proof.
 intros R0 K Q C D F.
 destruct f;cbn [phaseM leavingM] in *.
 - destruct (large_scale k K) as (P & A & B).
   destruct (emission_counts _ _ _ _ _ D) as ((L & H) & R & J & _).
   pose proof (small_cost (P0K k) (q+length (core k o)) ltac:(lia) ltac:(unfold ceiling in C;lia)) as V.
   unfold view. cbn [vobj].
   destruct (core_read_r r k G n m o KE 0 q s R0 K ltac:(discriminate) Q C D F) as (a & E & G1).
   rewrite E. replace (q+length (core k o)+3) with (3+(q+length (core k o))) by lia.
   replace (snugR r k KV 0 (3+(q+length (core k o))) 1) with
     (snugR r k KV 0 (3+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
   apply (end_r r) with (k:=KE) (h:=0) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
 - exact (child_word r k G n m o q s R0 K Q C D F).
Qed.
Lemma wait_trainM r k f q xs s :
 rOK r -> 3<=k -> 65<=q -> q+length xs+1<=ceiling k ->
 Forall (broad k) xs -> xs<>[] -> leavingM r k f q s ->
 exists d,vtrain s (xs++[L6K k])=Some d /\
 phaseM r k (negb f) (q+length xs+1-(if f then 2 else 0)) d.
Proof.
 intros R0 K Q C B N L. destruct (last_gap k K) as (D & R).
 destruct f;cbn [phaseM leavingM negb] in *.
 - destruct xs as [|x xs];[contradiction|].
   inversion B as [|? ? (U & V) T];subst.
   destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold ceiling in C;lia)).
   destruct (unwrap_r r (p4 (PK k)) 0 q s x R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
   change (snugR r k K1 1 (q-1) (4+rN x mod 2) a) in F.
   cbn [app vtrain length] in C |- *. rewrite E.
   destruct (broad_train_r r k K1 1 _ _ R0 K ltac:(discriminate) T D (q-1) _ _ ltac:(lia) ltac:(lia) F) as (d & Y & Z).
   rewrite R in Z. replace (q+S (length xs)+1-2) with (q-1+length xs+1) by lia.
   exists d;auto.
 - destruct (broad_train_r r k KE 0 _ _ R0 K ltac:(discriminate) B D q _ _ ltac:(lia) C L) as (d & Y & Z).
   rewrite R in Z. rewrite Nat.sub_0_r. exists d;auto.
Qed.
Theorem whole_readM r k t m o f q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+3+(t-m)<=ceiling k ->
 m+3<=t -> emitted k (L6K k) t m o -> phaseM r k f q s ->
 exists a d,vobj s (view k o)=Some a /\ vtrain a (pending o)=Some d /\
 phaseM r k (negb f) (q+PK k+(t-m)+gainM f) d.
Proof.
 intros R0 K Q C M U F.
 destruct (word_readM r k _ _ _ o f q s R0 K Q ltac:(lia) U F) as (a & E & A).
 destruct (emission_counts _ _ _ _ _ U) as (_ & _ & L & I & xs & Y & B).
 rewrite Y,app_length in I. cbn [length] in I.
 assert (N:xs<>[]) by (intro W;rewrite W in I;cbn [length] in I;lia).
 destruct (wait_trainM r k f (q+length (core k o)+3) xs a R0 K ltac:(lia) ltac:(lia) B N A)
   as (d & V & D).
 exists a,d. rewrite Y. split;[exact E|]. split;[exact V|].
 replace (q+PK k+(t-m)+gainM f) with
   (q+length (core k o)+3+length xs+1-(if f then 2 else 0))
   by (unfold gainM;destruct f;lia). exact D.
Qed.
Inductive seriesW k G n : nat -> nat -> list obL -> Prop :=
| baseW m o : 1<=m -> m+1<=n -> emitted k G n m o ->
 seriesW k G n (m+1) 1 [o]
| extendW t u tail m o : seriesW k G n t u tail ->
 1<=m -> m+3<=t -> emitted k (L6K k) t m o ->
 seriesW k G n (m+1) (S u) (o::tail).
Lemma seriesW_bound k G n t u os :
 seriesW k G n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.
End lin3f11_walk.

Module lin3f13_dead.
Import lin3e111_int lin3e123_tg lin3e0_fastphi lin3e35_kap lin3e108_l1s lin3b2_rle lin3e17_val lin3f01_enter lin3e709_render lin3e707_train
 lin3e707_token lin3f10_guard lin3f10_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma six_any r k j h q c s p :
 rOK r -> 3<=k -> 64<=q -> j<>KV -> (c=2 \/ c=4) -> snugR r k j h q c s -> p<=PK k ->
 exists d,vmk s (6*LpF p)%N=Some d /\ snugR r k j h (S q) 2 d.
Proof.
 intros R0 K Q J Cc F P.
 pose proof (large_scale k K). destruct (six_bound _ _ P) as (L & U).
 assert (G:(mkGc j c q<=Z.of_N (6*LpF p))%Z).
 { destruct Cc;subst c;(destruct j;[exact (N2Z.is_nonneg _)|exact L|contradiction]). }
 pose proof (marker_r r (p4 (PK k)) j h q c s (6*LpF p)%N R0 ltac:(lia) Q J F G U) as V.
 rewrite six_res in V. exact V.
Qed.
Lemma units_any r k j h q c s p :
 rOK r -> 3<=k -> j<>KV -> 1<=p<=PK k -> 64<=q -> (c=2 \/ c=4) -> snugR r k j h q c s ->
 exists d,vtrain s (dtsN p)=Some d /\ snugR r k j h (q+p) 2 d.
Proof.
 intros R0 K J P Q Cc F. destruct p as [|p];[lia|].
 destruct (six_any r k j h q c s p R0 K Q J Cc F ltac:(lia)) as (u & E & U).
 cbn [dtsN vtrain]. rewrite E. replace (q+S p) with (S q+p) by lia.
 exact (units_read_r r k j h p R0 K J ltac:(lia) (S q) u ltac:(lia) U).
Qed.
Lemma dead_render k w Rr :
 den (trainRuns (PK k) w Rr) 0inf=wordSide k (OFull (N.of_nat w,[])) (den Rr 0inf).
Proof. rewrite train_runs. reflexivity. Qed.
End lin3f13_dead.

Module lin3f11_trail.
Import Arith List ZArith NArith Lia lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e108_l1s lin3e94_trunc lin3e708_power lin3e708_shape
 Individual62 ES_v3 lin3e134_fast lin3e708_spacing lin3e478_ratio lin3e478_seed lin3e478_moves lin3e705_trail lin3f01_tight lin3f11_walk ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem one_full k i n G m ms :
 3<=k -> m+1<=n -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 trlOK k i n G ((m,None)::ms) ->
 emitted k G n m (emit k i n G m None) /\
 expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
 trlOK k (i+2) (m+1) (L6K k) ms.
Proof.
 intros K N E C T.
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 replace (m+1+1) with (m+2) by lia.
 cbn [trlOK] in T.
 destruct T as (M & B & A & Next). split;[|split;[unfold expOK in *;lia|auto]].
 replace (m+3) with (S (m+2)) in Y,A by lia.
 destruct (full_price k (i+2) (m+2) K ltac:(lia) Y B A) as (D & R).
 unfold emit,objT. replace (m+3) with (S (m+2)) by lia.
 apply long_unit;[exact D|exact R| |].
 + apply markers_paid with (n:=n);try assumption;lia.
 + rewrite length_map,length_seq. lia.
Qed.
Lemma trail_extendW k G n ms :
 3<=k ->
 forall i t u os,
 seriesW k G n t u os -> spaced 3 t ms ->
 expOK i (t+1) -> (capK k<=tokJ k i (t+1))%Z ->
 trlOK k i t (L6K k) ms ->
 seriesW k G n (trlN t ms) (u+length ms) (trlO k i t (L6K k) os ms).
Proof.
 intro K. induction ms as [|[m a] ms IH];intros i t u os H W E C T.
 - cbn [trlN trlO length]. rewrite Nat.add_0_r. exact H.
 - destruct W as (V & W).
   destruct (one_emitted k i t _ m a ms K ltac:(lia) E C T) as (D & X & Y & R).
   assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
   pose proof (extendW _ _ _ _ _ _ _ _ H M V D) as P.
   specialize (IH _ _ _ _ P W X Y R).
   cbn [length]. replace (u+S (length ms)) with (S u+length ms) by lia.
   destruct a;exact IH.
Qed.
Theorem trail_seriesW k i n G m a ms :
 3<=k -> spaced 1 n ((m,a)::ms) -> (m+2<=n \/ a=None) -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z -> trlOK k i n G ((m,a)::ms) ->
 seriesW k G n (trlN n ((m,a)::ms)) (S (length ms)) (trlO k i n G [] ((m,a)::ms)).
Proof.
 intros K (V & W) S E C T.
 assert (M:1<=m) by (destruct a;cbn [trlOK] in T;lia).
 assert (Q:emitted k G n m (emit k i n G m a) /\
  expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
  trlOK k (i+2) (m+1) (L6K k) ms).
 { destruct S as [S|S].
   - exact (one_emitted k i n _ m a ms K S E C T).
   - subst a. exact (one_full k i n _ m ms K ltac:(lia) E C T). }
 destruct Q as (D & X & Y & R).
 pose proof (baseW k G n m _ M V D) as H.
 pose proof (trail_extendW k G n ms K _ _ _ _ H W X Y R) as P.
 destruct a;exact P.
Qed.
Lemma plan_head k y a v :
 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 exists tl,plan k y v=(firstCount k y a v,firstTag k y a v)::tl.
Proof.
 intros A B. destruct (all_schedules k y a v A B) as (_ & _ & (tl & E) & _).
 exists (List.map fst tl). unfold plan. rewrite E. reflexivity.
Qed.
Lemma plan_spaceW k y a v n :
 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 firstCount k y a v+1<=n -> spaced 1 n (plan k y v).
Proof.
 intros A B N. unfold firstCount in N. unfold plan,endW. cbn [genR].
 pose proof (choose _ _ _ B 8 0 ltac:(lia)) as T.
 change (1021^Z.of_nat 0)%Z with 1%Z in T. unfold start_at in *. rewrite T.
 refine (gen_space _ _ _ _ _ _ B _ 1 n N).
 intros d j J. cbn [spaced List.map fst]. auto.
Qed.
Theorem plan_seriesW k y b v i n G :
 3<=k -> 1<=b<8 -> bracket (cqK k) (start_at k y) b ->
 firstCount k y b v+1<=n ->
 (firstCount k y b v+2<=n \/ firstTag k y b v=None) ->
 (start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i)%Z ->
 expOK i (n+1) -> (L6K k<=G)%N -> (capK k<=tokJ k i (n+1))%Z ->
 seriesW k G n (b+1) (S v) (trlO k i n G [] (plan k y v)).
Proof.
 intros K B A T S Z E L C.
 assert (R:firstRoom k y b v n).
 { destruct S as [S|S];[exact (slack_room _ _ _ _ _ S)|exact (full_room _ _ _ _ _ S)]. }
 pose proof (tight_ready k y b v i n G K B A T R Z E L) as Ok.
 pose proof (plan_spaceW k y b v n B A T) as Sp.
 pose proof (plan_length k y v) as D.
 pose proof (last_count k y b v n B A) as Last.
 destruct (plan_head k y b v B A) as (tl & P). rewrite P in *.
 cbn [length] in D.
 pose proof (trail_seriesW k i n G _ _ tl K Sp S E C Ok) as H.
 rewrite Last in H. replace (length tl) with v in H by lia. exact H.
Qed.
End lin3f11_trail.

Module lin3i05_unit.
Import lin3e37_lean lin3e92_inv lin3e51_sweepv lin3e17_val lin3f10_stage lin3e707_train lin3e707_token lin3f10_guard lin3f10_train lin3e35_kap
 lin3e83_law lin3e89_tokj lin3e92_crossz lin3e134_tok lin3e477_index lin3e72_ind lin3e72_join lin3e76_gap lin3e96_ind lin3e137_cnt lin3e140_dth
 lin3e196_num lin3e196_train lin3e456_mar lin3e456_fit lin3e705_end lin3e706_shape lin3e707_lead lin3e707_cost lin3e108_l1s lin3e105_skel lin3e123_tg
 lin3e111_marg lin3e714_reserve lin3f13_dead lin3e36_res lin3e478_seed lin3e93_sweep.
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
 assert (Q5:4*(A*A)<=15*(A*Y)) by (clear -P5;lia).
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

Module lin3f79_base.
Import List lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d25_train lin3e17_val lin3e51_sweepv lin3e93_sweep lin3e107_sweep lin3e107_cfold
 lin3e126_dv lin3e126_foldz lin3s3_vdesc lin3e52_even lin3e131_foldw lin3e133_vlife lin3e133_foldv lin3e136_foldv lin3e709_stage lin3e709_render
 lin3f79_pot.
Local Open Scope nat_scope.
Definition StepOKL (s : sst) (obj : side -> side) (len : nat) (s' : sst) : Prop :=
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    (n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len /\ Law s len s').
Lemma StepOKL_weak s obj len s' : StepOKL s obj len s' -> StepOKC s obj len s'.
Proof.
  intros A W G HR l n r. destruct (A W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & E1 & _).
  exists W1, G1, n1. split; [exact HR1|]. split; [exact R1|exact E1].
Qed.
Lemma StepOKL_law s obj len s' W G : StepOKL s obj len s' -> Rep s W G -> Law s len s'.
Proof. intros A HR. destruct (A W G HR (const S0) 0 (const S0)) as (W1 & G1 & n1 & _ & _ & _ & L). exact L. Qed.
Lemma StepOKL_intro s obj len s' : StepOKC s obj len s' -> (forall W G, Rep s W G -> Law s len s') -> StepOKL s obj len s'.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & E1).
  exists W1, G1, n1. split; [exact HR1|]. split; [exact R1|]. split; [exact E1|exact (B W G HR)].
Qed.
Lemma StepOKL_trans s o1 a1 s1 o2 a2 s2 : StepOKL s o1 a1 s1 -> StepOKL s1 o2 a2 s2 -> StepOKL s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n (o2 r)) as (W1 & G1 & n1 & HR1 & R1 & E1 & L1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & E2 & L2). exists W2, G2, n2. split; [exact HR2|]. split; [|split;[lia|exact (Law_trans _ _ _ _ _ L1 L2)]].
  eapply evstep_trans; [exact R1|exact R2].
Qed.
Lemma StepOKL_mk s h s' : vmk s h = Some s' -> StepOKL s (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (6 + N.to_nat h) s'.
Proof. intro HV. apply StepOKL_intro; [exact (StepOKC_mk s h s' HV)|]. intros W G HR. exact (vmk_law s h s' W G HV HR). Qed.
Lemma vendC_okL s o g s' : vend s o g = Some s' -> StepOKL s (fun r => endc o *> [S0]^^(N.to_nat g) *> r) (length (endc o) + N.to_nat g) s'.
Proof. intro HV. apply StepOKL_intro; [exact (vendC_ok s o g s' HV)|]. intros W G HR. exact (vend_law s o g s' W G HV HR). Qed.
Lemma vendVC_okL s g s' : vendV s g = Some s' -> StepOKL s (fun r => Dv *> [S0]^^(N.to_nat g) *> r) (10 + N.to_nat g) s'.
Proof. intro HV. apply StepOKL_intro; [exact (vendVC_ok s g s' HV)|]. intros W G HR. exact (vendV_law s g s' W G HV HR). Qed.
Lemma vtrainC_okL hs : forall s s', vtrain s hs = Some s' -> StepOKL s (trainR (map N.to_nat hs)) (tlenN hs) s'.
Proof.
  induction hs as [|h t IH]; intros s s' H; cbn [vtrain] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|]. split; [cbn [tlenN]; lia|exact (Law_refl s)].
  - destruct (vmk s h) as [s1|] eqn:E; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (StepOKL_mk s h s1 E) (IH s1 s' H)).
Qed.
Lemma vobjXC_okL s o s' : vobjX s o = Some s' -> StepOKL s (fun r => objsV [o] r) (olen1 o) s'.
Proof.
  intro H. destruct o as [gs g|p g2|hs g]; cbn [vobjX vobj objsV olen1] in *.
  - destruct (vtrain s gs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL gs s s1 E1) (vendC_okL s1 true g s' H)).
  - destruct (vfrzX s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pX s p))) as [s2|] eqn:E2; [|discriminate].
    pose proof (StepOKL_trans s1 _ _ s2 _ _ s' (vtrainC_okL (dtsN (pX s p)) s1 s2 E2) (vendC_okL s2 false (g2 - bnX s p) s' H)) as B.
    intros W G HR l n r. destruct (vfrzXC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    pose proof (vfrzX_law s p g2 s1 W G E1 HR) as F1.
    destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
    + eapply evstep_trans; [exact R1|exact R2].
    + rewrite fbL_len in Q1, F1. change (length (endc false)) with 14 in Q2, L2. unfold Law in *. split; lia.
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL hs s s1 E1) (vendC_okL s1 false g s' H)).
Qed.
Lemma sweep_lawCL os : forall s s', vsweepX s os = Some s' -> StepOKL s (objsV os) (olen os) s'.
Proof.
  induction os as [|o t IH]; intros s s' H; cbn [vsweepX] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|]. split; [cbn [olen]; lia|exact (Law_refl s)].
  - destruct (vobjX s o) as [s1|] eqn:E; [|discriminate].
    pose proof (StepOKL_trans s _ _ s1 _ _ s' (vobjXC_okL s o s1 E) (IH s1 s' H)) as B.
    intros W G HR l n r. destruct (B W G HR l n r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split; [|exact Q2].
    destruct o; exact R2.
Qed.
Lemma vobjZC_okL s o s' : vobjZ s o = Some s' -> StepOKL s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; cbn [vobjZ objZ olenZ1] in *.
  - exact (vobjXC_okL s (OA gs g) s' H).
  - destruct (vfrzZ s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pZ s p))) as [s2|] eqn:E2; [|discriminate].
    pose proof (StepOKL_trans s1 _ _ s2 _ _ s' (vtrainC_okL (dtsN (pZ s p)) s1 s2 E2) (vendC_okL s2 false (g2 - bnZ s p) s' H)) as B.
    intros W G HR l n r. destruct (vfrzZC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    pose proof (vfrzZ_law s p g2 s1 W G E1 HR) as F1.
    destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
    + eapply evstep_trans; [exact R1|exact R2].
    + rewrite fbL_len in Q1, F1. change (length (endc false)) with 14 in Q2, L2. cbn [olen1]. unfold Law in *. split; lia.
  - exact (vobjXC_okL s (OT hs g) s' H).
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL hs s s1 E1) (vendVC_okL s1 g s' H)).
Qed.
Lemma vobjWC_okL s o s' : vobjW s o = Some s' -> StepOKL s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; try exact (vobjZC_okL s _ s' H). cbn [vobjW objZ olenZ1] in *.
  destruct (vfrzW s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pW s p))) as [s2|] eqn:E2; [|discriminate].
  pose proof (StepOKL_trans s1 _ _ s2 _ _ s' (vtrainC_okL (dtsN (pW s p)) s1 s2 E2) (vendC_okL s2 false (g2 - bnW s p) s' H)) as B.
  intros W G HR l n r. destruct (vfrzWC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  pose proof (vfrzW_law s p g2 s1 W G E1 HR) as F1.
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  + eapply evstep_trans; [exact R1|exact R2].
  + rewrite fbL_len in Q1, F1. change (length (endc false)) with 14 in Q2, L2. cbn [olen1]. unfold Law in *. split; lia.
Qed.
Lemma sweep_lawCWL its : forall s s', vsweepW s its = Some s' -> StepOKL s (itemsW its) (ilenW its) s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepW] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|]. split; [cbn [ilenW]; lia|exact (Law_refl s)].
  - destruct (vitemW s it) as [s1|] eqn:E; [|discriminate]. destruct it as [o|h]; cbn [vitemW] in E.
    + exact (StepOKL_trans s _ _ s1 _ _ s' (vobjWC_okL s o s1 E) (IH s1 s' H)).
    + exact (StepOKL_trans s _ _ s1 _ _ s' (StepOKL_mk s h s1 E) (IH s1 s' H)).
Qed.
Lemma vwordV_okL p Y : 1 <= p -> Tp :: T1 :: Y = XV p (2 * Lp p - 1) -> forall s g s', vwordV p s g = Some s' ->
  StepOKL s (fun r => fzW p Y ([S0]^^(NV p + N.to_nat g) *> r)) (8 * Lp p + 4 * p + 14 + N.to_nat g) s'.
Proof.
  intros Hp EY s g s'. unfold vwordV. destruct (vfrzV p s) as [s1|] eqn:E1; [|discriminate]. intro E2.
  pose proof (vobjZC_okL s1 _ s' E2) as B. intros W G HR l n r.
  destruct (vfrzV_ok p Y Hp EY (N.to_nat g) s s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & C1).
  pose proof (vfrzV_law p s s1 W G (N.to_nat g) E1 HR) as F1.
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & C2 & L2).
  exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|]. cbn [objZ] in R2. rewrite dts_dtsN in R2. exact R2.
  - rewrite fbVL_len, (fzWL_len p Y Hp EY) in C1. cbn [olenZ1] in C2, L2. unfold Law in *. split; lia.
Qed.
Lemma vwordV_fzVL p s g s' : 1 <= p -> vwordV p s g = Some s' ->
  StepOKL s (fun r => lin3e52_even.fzV (S p) ([S0]^^(NV p + N.to_nat g) *> r)) (8 * Lp p + 4 * p + 14 + N.to_nat g) s'.
Proof.
  intros Hp H. destruct (fzV_fzW p Hp) as (Y & EY & EF). intros W G HR l n r.
  destruct (vwordV_okL p Y Hp EY s g s' H W G HR l n r) as (W2 & G2 & n2 & A & B & C).
  exists W2, G2, n2. split; [exact A|]. split; [rewrite EF; exact B|exact C].
Qed.
Lemma vitemVC_okL s it s' : vitemV s it = Some s' -> StepOKL s (itemV it) (ilenV1 it) s'.
Proof.
  destruct it as [i|p g]; cbn [vitemV itemV ilenV1]; intro H.
  - assert (H1 : vsweepW s [i] = Some s') by (cbn [vsweepW]; rewrite H; reflexivity).
    pose proof (sweep_lawCWL [i] s s' H1) as L. cbn [itemsW ilenW] in L.
    intros W G HR l n r. destruct (L W G HR l n r) as (W' & G' & n' & A & B & C & D). exists W', G', n'. split; [exact A|]. split; [exact B|].
    unfold Law in *. split; lia.
  - destruct (1 <=? p) eqn:E; [|discriminate]. apply Nat.leb_le in E. exact (vwordV_fzVL p s g s' E H).
Qed.
Lemma word_lawL k o s d :
 vobj s (view k o)=Some d ->
 StepOKL s (wordSide k o) (olen [view k o]) d.
Proof. intro E. apply sweep_lawCL. unfold view in *. cbn [vsweepX vobjX]. rewrite E. reflexivity. Qed.
Lemma full_motionL s gs y d :
 vobj s (OA gs y)=Some d ->
 StepOKL s (objsV [OA gs y]) (olen [OA gs y]) d.
Proof. intro E. apply sweep_lawCL. cbn [vsweepX vobjX]. rewrite E. reflexivity. Qed.
End lin3f79_base.

Module lin3f80_f12_size.
Import lin3e35_kap lin3e707_token lin3e108_l1s lin3e707_train lin3e331_unit lin3e107_cfold lin3e709_body lin3e709_stage lin3b2_rle lin3e9_inv
 lin3e709_render lin3f10_guard lin3e709_walk lin3f11_walk.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem series_walkS r k G n t u os :
 rOK r -> 3<=k -> seriesW k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+1+offM f u<=ceiling k+t ->
 phaseM r k f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  lin3f79_base.StepOKL s obj len d /\ leavingM r k b w d /\ q+PK k+3<=w /\
  Forall (broad k) xs /\
  (exists pre o,os=pre++[o] /\ pending o=xs++[G]) /\
  w+length xs+1+t=q+u*(PK k+3)+n+offM f u /\
  (forall R,den (runsL k os R) 0inf=obj (trailR (xs++[G]) (den R 0inf))).
Proof.
 intros R0 K H. induction H as [m o M N D | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *. change (offM f 1) with 1 in *.
   destruct (word_readM r k G n m o f q s R0 K Q ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,length_app in I. cbn [length] in I.
   exists a,(q+length (core k o)+3),xs,(wordSide k o),(olen [view k o]).
   split;[exact (lin3f79_base.word_lawL _ _ _ _ E)|].
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   split;[exact A|]. split;[lia|]. split;[exact B|]. split;[exists (@nil obL),o;auto|]. split.
   + lia.
   + intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesW_bound _ _ _ _ _ _ H) as (Bd & U1).
   pose proof (offM_step f u U1) as OS.
   assert (G3:gainM f<=3) by (unfold gainM;destruct f;lia).
   assert (G1:1<=gainM f) by (unfold gainM;destruct f;lia).
   destruct (whole_readM r k t m o f q s R0 K Q ltac:(nia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainM f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & xs & obj & len & L & U & W0 & B & (pre & last & O & X) & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.word_lawL _ _ _ _ E)
    (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|].
   split;[exact U|]. split;[unfold q1 in W0;lia|]. split;[exact B|]. split.
   + exists (o::pre),last. rewrite O. auto.
   + split.
     * unfold q1 in I. lia.
     * intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
End lin3f80_f12_size.

Module lin3x04_series.
Import lin3e35_kap lin3e707_token lin3e108_l1s lin3e707_train lin3e331_unit lin3e107_cfold lin3e709_body lin3e709_stage lin3b2_rle lin3e9_inv
 lin3e709_render lin3f10_guard lin3e709_walk lin3f11_walk.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem series_walkT r k G n t u os :
 rOK r -> 3<=k -> seriesW k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+1+offM f u<=ceiling k+t ->
 phaseM r k f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  lin3f79_base.StepOKL s obj len d /\ leavingM r k b w d /\ q+u*(PK k+3)+offM f u<=w+1 /\
  Forall (broad k) xs /\
  (exists pre o,os=pre++[o] /\ pending o=xs++[G]) /\
  w+length xs+1+t=q+u*(PK k+3)+n+offM f u /\
  (forall R,den (runsL k os R) 0inf=obj (trailR (xs++[G]) (den R 0inf))).
Proof.
 intros R0 K H. induction H as [m o M N D | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *. change (offM f 1) with 1 in *.
   destruct (word_readM r k G n m o f q s R0 K Q ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,length_app in I. cbn [length] in I.
   exists a,(q+length (core k o)+3),xs,(wordSide k o),(olen [view k o]).
   split;[exact (lin3f79_base.word_lawL _ _ _ _ E)|].
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   split;[exact A|]. split;[change (offM f 1) with 1;lia|]. split;[exact B|]. split;[exists (@nil obL),o;auto|]. split.
   + lia.
   + intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesW_bound _ _ _ _ _ _ H) as (Bd & U1).
   pose proof (offM_step f u U1) as OS.
   assert (G3:gainM f<=3) by (unfold gainM;destruct f;lia).
   assert (G1:1<=gainM f) by (unfold gainM;destruct f;lia).
   destruct (whole_readM r k t m o f q s R0 K Q ltac:(nia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainM f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & xs & obj & len & L & U & W0 & B & (pre & last & O & X) & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.word_lawL _ _ _ _ E)
    (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|].
   split;[exact U|]. split;[unfold q1 in W0;lia|]. split;[exact B|]. split.
   + exists (o::pre),last. rewrite O. auto.
   + split.
     * unfold q1 in I. lia.
     * intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
End lin3x04_series.
