From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3e12_ret lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require lin3e24_law lin3e0_fastphi lin3e51_sweepv lin3e9_inv lin3e20_den lin3f14_child lin3xe0_num.
From L3 Require Import lin3e111_marg lin3v21_walk lin3e37_lean lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail lin3xe0_walk lin3xv3_ltr lin3xv3_lstep.
Import ListNotations.
(* lin3xv3_lwalk (by hand): THE REGISTER READING OF THE LATE OBJECT AT DEPTH e0 (twin of lin3xe0_walk.late_read / series_walkL, e0 = 0 there).
   The late train has the e0+1 markers 6 L_(PK-1) .. 6 L_(L+1) between the token and the extra marker 3 df - 12, then the dead train of L+1 markers (L = PK-2-e0): the SIZE after it does not depend on e0.
   Head digit 1 (pinch, fold, line).  Mentions the old base: rOK (and snugR / phase_r). *)
Definition midG (L e:nat) : list N := List.map (fun b => (b-2)%N) (rev (lin3e24_law.frB L e)).
Definition lateTrainE k e0 (t:Z) (Gx:N) : list N :=
 [Z.to_N (t-2)]++midG (PK k-2-e0) (S e0)++[Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)]++dtsN (S (PK k-2-e0)).
Lemma mid_dts L e : midG L e++dtsN (S L)=dtsN (S (L+e)).
Proof.
 induction e as [|e IH].
 - unfold midG. cbn. rewrite Nat.add_0_r. reflexivity.
 - unfold midG in *. rewrite lin3e24_law.frB_S,rev_app_distr. cbn [rev app List.map].
   rewrite IH. replace (L+S e) with (S (L+e)) by lia. cbn [dtsN].
   f_equal. rewrite LpF_eq,LpN_eq. lia.
Qed.
Lemma mid_len L e : length (midG L e)=e.
Proof. unfold midG,lin3e24_law.frB. rewrite length_map,length_rev,length_map,length_seq. reflexivity. Qed.
Lemma mid_in L e b : In b (midG L e) -> exists i,1<=i<=e /\ b=(6*LpF (L+i))%N.
Proof.
 unfold midG,lin3e24_law.frB. intro H. apply in_map_iff in H. destruct H as (x & <- & H). apply in_rev in H. apply in_map_iff in H.
 destruct H as (i & <- & H). apply in_seq in H. exists i. split;[lia|]. rewrite LpF_eq,LpN_eq. lia.
Qed.
Lemma late_denE k e0 t Gx R2 : 3<=k -> e0+3<=PK k -> (14<t)%Z -> (14<=3*(4*((t-14)/3)+12-Z.of_N Gx))%Z ->
 den (lin3xv3_lstep.lateObjE k e0 t Gx (6*LpF (PK k-1))%N R2) 0inf=
 lin3d25_train.trainR (List.map N.to_nat (lateTrainE k e0 t Gx)) (Dd *> [S0]^^(N.to_nat (lateGap k t Gx)) *> den R2 0inf).
Proof.
 intros K E0 T D. unfold lin3xv3_lstep.lateObjE,lateGap. set (df:=(4*((t-14)/3)+12-Z.of_N Gx)%Z) in *.
 unfold lin3xv3_ltr.lateRunsE. rewrite trailRuns_den,trRuns_den,endRuns_den.
 rewrite markers.
 set (L:=PK k-2-e0).
 assert (G:lin3xv3_ltr.lateGsE L e0 (PK k-1) 0 (Z.to_N t) (N.of_nat (3+Z.to_nat (3*df-13)))=
   [Z.to_N (t-2)]++midG L (S e0)++[Z.to_N (3*df-12);(6*LpF L)%N]).
 { unfold lin3xv3_ltr.lateGsE. change (lin3e24_law.frB (PK k-1) 0) with (@nil N). cbn [rev List.map app]. fold (midG L (S e0)).
   f_equal;[f_equal;lia|]. f_equal. f_equal;[lia|]. f_equal. rewrite LpF_eq,LpN_eq. lia. }
 rewrite G. unfold lateTrainE. fold L. fold df.
 assert (E:exists x,L=S x) by (exists (L-1);unfold L;lia). destruct E as (x & E). rewrite E.
 rewrite (dts_train (S x)) by lia. rewrite <-E.
 rewrite <-!lin3d31_child.trainR_app,<-!map_app. f_equal. f_equal. rewrite <-!app_assoc. reflexivity.
Qed.
Theorem late_readE r k e0 t Gx j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+2<=lin3e707_train.ceiling k -> e0+3<=PK k -> P0K k<PK k-2-e0 ->
 broad k (Z.to_N (t-2)) ->
 broad k (Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)) -> rN (Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12))=2 ->
 snugR r k j h q 2 s ->
 exists d,vtrain s (lateTrainE k e0 t Gx)=Some d /\ snugR r k j h (q+PK k+2) 2 d.
Proof.
 intros R0 K J Q C E0 L0 B1 B3 Rs F. unfold lateTrainE. set (e:=Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)) in *.
 set (L:=PK k-2-e0) in *.
 assert (FB:Forall (broad k) ([Z.to_N (t-2)]++midG L (S e0))).
 { apply Forall_app. split;[constructor;[exact B1|constructor]|]. apply Forall_forall. intros b I.
   destruct (mid_in L (S e0) b I) as (i & Hi & ->). apply inner_gap. unfold L in *. lia. }
 assert (Ln:length ([Z.to_N (t-2)]++midG L (S e0))=2+e0) by (rewrite length_app,mid_len;reflexivity).
 destruct (broad_train_r r k j h _ e R0 K J FB B3 q 2 s Q ltac:(rewrite Ln;unfold L in *;lia) F) as (b & Eb & D).
 rewrite Rs,Ln in D.
 destruct (units_read_r r k j h (S L) R0 K J ltac:(unfold L;lia) (q+(2+e0)+1) b ltac:(lia) D) as (d & V & Tt).
 exists d. split.
 - replace ([Z.to_N (t-2)]++midG L (S e0)++[e]++dtsN (S L)) with ((([Z.to_N (t-2)]++midG L (S e0))++[e])++dtsN (S L)) by (rewrite <-!app_assoc;reflexivity).
   rewrite vtrain_app,Eb. exact V.
 - replace (q+PK k+2) with (q+(2+e0)+1+S L) by (unfold L;lia). exact Tt.
Qed.
Theorem series_walkLE r k e0 n t u os T R2 :
 rOK r -> 3<=k -> lin3xe0_trail.seriesL k n t u os -> (14<T)%Z -> e0+3<=PK k -> P0K k<PK k-2-e0 ->
 (14<=3*(4*((T-14)/3)+12-Z.of_N (L6K k)))%Z ->
 broad k (Z.to_N (T-2)) ->
 broad k (Z.to_N (3*(4*((T-14)/3)+12-Z.of_N (L6K k))-12)) -> rN (Z.to_N (3*(4*((T-14)/3)+12-Z.of_N (L6K k))-12))=2 ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phase_r r k b w d /\
  w+1+t=q+u*(PK k+3)+n /\
  den (runsL k os (lin3xv3_lstep.lateObjE k e0 T (L6K k) (6*LpF (PK k-1))%N R2)) 0inf=
   obj (Dd *> [S0]^^(N.to_nat (lateGap k T (L6K k))) *> den R2 0inf).
Proof.
 intros R0 K H T14 E0 L0 D14 B1 B3 Rs. induction H as [N|t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (lateTrainE k e0 T (L6K k))=Some d /\ phase_r r k f (q+PK k+2) d).
   { destruct f;cbn [phase_r] in *;[apply (late_readE r k e0 T (L6K k) KE 1)|apply (late_readE r k e0 T (L6K k) K1 0)];try assumption;try discriminate;lia. }
   destruct X as (d & V & A).
   exists d,(q+PK k+2). do 2 eexists. split;[exact (trainM_ok _ _ _ V)|].
   split;[exact A|]. split;[lia|]. cbn [runsL]. exact (late_denE k e0 T (L6K k) R2 K E0 T14 D14).
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (lin3xe0_walk.lateL_bound _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
