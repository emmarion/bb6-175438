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
From L3 Require Import lin3e111_marg lin3v21_walk lin3e37_lean lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail.
Import ListNotations.
(* lin3xe0_walk: THE REGISTER READING OF THE LATE OBJECT and of train A one marker shorter.
   Against the full / lean head: the late train has ONE MORE marker (3 df - 12), train A one fewer: the size after train A is the same. *)
Definition lateTrain k (t:Z) (Gx:N) : list N :=
 [Z.to_N (t-2);(6*LpF (PK k-1))%N;Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)]++dtsN (PK k-1).
Definition lateGap k (t:Z) (Gx:N) : N := Z.to_N (Z.of_N (6*LpF (PK k-1))-4*(4*((t-14)/3)+12-Z.of_N Gx)+12).

Lemma late_den k t Gx R2 : 3<=k -> (14<t)%Z -> (14<=3*(4*((t-14)/3)+12-Z.of_N Gx))%Z ->
 den (lateObj k t Gx (6*LpF (PK k-1))%N R2) 0inf=
 lin3d25_train.trainR (List.map N.to_nat (lateTrain k t Gx)) (Dd *> [S0]^^(N.to_nat (lateGap k t Gx)) *> den R2 0inf).
Proof.
 intros K T D. unfold lateObj,lateGap. set (df:=(4*((t-14)/3)+12-Z.of_N Gx)%Z) in *.
 unfold lateRuns. rewrite trailRuns_den,trRuns_den,endRuns_den.
 rewrite markers.
 assert (G:lateGs (PK k-1) 0 (Z.to_N t) (N.of_nat (3+Z.to_nat (3*df-13)))=
   [Z.to_N (t-2);(6*LpF (PK k-1))%N;Z.to_N (3*df-12);(6*LpF (PK k-1-1))%N]).
 { unfold lateGs,lin3e24_law.frB. cbn [List.map List.seq rev app]. 
   assert (HL:forall x,N.of_nat (6*Lp x)=(6*LpF x)%N) by (intro x;rewrite LpF_eq,LpN_eq;lia).
   rewrite !HL. repeat f_equal;lia. }
 rewrite G. unfold lateTrain. fold df.
 assert (E:exists x,PK k-1=S (S x)) by (exists (2*P0K k-1);pose proof (proj1 (large_scale k K));unfold PK;lia).
 destruct E as (x & E). rewrite E. replace (S (S x)-1) with (S x) by lia.
 change (dtsN (S (S x))) with ((6*LpF (S x))%N::dtsN (S x)).
 rewrite dts_train by lia. reflexivity.
Qed.

Theorem late_read r k t Gx j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+2<=lin3e707_train.ceiling k ->
 broad k (Z.to_N (t-2)) ->
 broad k (Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)) -> rN (Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12))=2 ->
 snugR r k j h q 2 s ->
 exists d,vtrain s (lateTrain k t Gx)=Some d /\ snugR r k j h (q+PK k+2) 2 d.
Proof.
 intros R0 K J Q C B1 B3 Rs F. unfold lateTrain. set (e:=Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)) in *.
 pose proof (proj1 (large_scale k K)) as Big.
 assert (B2:broad k (6*LpF (PK k-1))%N) by (apply inner_gap;unfold PK;lia).
 destruct (broad_train_r r k j h [Z.to_N (t-2);(6*LpF (PK k-1))%N] e R0 K J ltac:(constructor;[exact B1|constructor;[exact B2|constructor]]) B3
   q 2 s Q ltac:(cbn [length];unfold PK in *;lia) F) as (b & E & D).
 rewrite Rs in D. cbn [length] in D.
 destruct (units_read_r r k j h (PK k-1) R0 K J ltac:(lia) (q+2+1) b ltac:(lia) D) as (d & V & T).
 exists d. split.
 - change ([Z.to_N (t-2);(6*LpF (PK k-1))%N;e]++dtsN (PK k-1)) with (([Z.to_N (t-2);(6*LpF (PK k-1))%N]++[e])++dtsN (PK k-1)).
   rewrite vtrain_app,E. exact V.
 - replace (q+PK k+2) with (q+2+1+(PK k-1)) by (unfold PK;lia). exact T.
Qed.

Lemma lateL_bound k n t u os : seriesL k n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.

Theorem series_walkL r k n t u os T R2 :
 rOK r -> 3<=k -> seriesL k n t u os -> (14<T)%Z ->
 (14<=3*(4*((T-14)/3)+12-Z.of_N (L6K k)))%Z ->
 broad k (Z.to_N (T-2)) ->
 broad k (Z.to_N (3*(4*((T-14)/3)+12-Z.of_N (L6K k))-12)) -> rN (Z.to_N (3*(4*((T-14)/3)+12-Z.of_N (L6K k))-12))=2 ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phase_r r k b w d /\
  w+1+t=q+u*(PK k+3)+n /\
  den (runsL k os (lateObj k T (L6K k) (6*LpF (PK k-1))%N R2)) 0inf=
   obj (Dd *> [S0]^^(N.to_nat (lateGap k T (L6K k))) *> den R2 0inf).
Proof.
 intros R0 K H T14 D14 B1 B3 Rs. induction H as [N|t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (lateTrain k T (L6K k))=Some d /\ phase_r r k f (q+PK k+2) d).
   { destruct f;cbn [phase_r] in *;[apply (late_read r k T (L6K k) KE 1)|apply (late_read r k T (L6K k) K1 0)];try assumption;try discriminate;lia. }
   destruct X as (d & V & A).
   exists d,(q+PK k+2). do 2 eexists. split;[exact (trainM_ok _ _ _ V)|].
   split;[exact A|]. split;[lia|]. cbn [runsL]. exact (late_den k T (L6K k) R2 K T14 D14).
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (lateL_bound _ _ _ _ _ H) as (Bd & U1).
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

(* the dead train of p markers behind a KV state / a KE state: any p between P0K + 1 and PK *)
Theorem dead_shortV r k p q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> P0K k<p<=PK k -> q+PK k+1<=lin3e707_train.ceiling k ->
 (64<=Y)%Z -> (r*(r+1)*(256*Y)<=2*p4 (q+(p-1)))%Z ->
 (BQ (q+(p-1))<=Z.of_N g<=64*Y)%Z -> snugR r k KV 1 q 2 s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\
 margin (r+1) Y KV 1 (q+p+2) (rN g) d.
Proof.
 intros R0 R1 K Q P C Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P1 & A & B).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 destruct p as [|x];[lia|].
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as Sc.
 pose proof (inner_gap k x ltac:(lia)) as (G1 & G2).
 replace (S x-1) with x in * by lia.
 cbn [vobj]. cbn [dtsN vtrain].
 destruct (rejoin_two r (p4 (PK k)) 1 q s _ ltac:(unfold rOK in R0;lia) ltac:(lia) ltac:(lia) ltac:(lia)
   F ltac:(exact (Z.le_trans _ _ _ Sc G1)) ltac:(lia)) as (a & E & Fa).
 rewrite E.
 assert (R2:rN (6*LpF x)=2) by apply lin3e111_int.six_res.
 rewrite R2 in Fa.
 destruct (units_any r k KE 1 q 2 a x R0 K ltac:(discriminate) ltac:(lia) Q ltac:(left;reflexivity) Fa)
   as (c & Ec & Gc).
 rewrite Ec.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf Gc) as G3.
 replace (q+S x+2) with (3+(q+x)) by lia.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=1) (q:=q+x);try assumption;try discriminate;try lia;reflexivity.
Qed.
Theorem dead_shortE r k p q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> 1<=p<=PK k ->
 (64<=Y)%Z -> (r*(r+1)*(256*Y)<=2*p4 (q+p))%Z ->
 (BQ (q+p)<=Z.of_N g<=64*Y)%Z -> snugR r k KE 1 q 2 s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\
 margin (r+1) Y KV 1 (q+p+3) (rN g) d.
Proof.
 intros R0 R1 K Q P Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P1 & A & B).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 cbn [vobj].
 destruct (units_any r k KE 1 q 2 s p R0 K ltac:(discriminate) P Q ltac:(left;reflexivity) F)
   as (c & Ec & Gc).
 rewrite Ec.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf Gc) as G3.
 replace (q+p+3) with (3+(q+p)) by lia.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=1) (q:=q+p);try assumption;try discriminate;try lia;reflexivity.
Qed.
