From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3d25_train lin3w_wipe lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e51_wake lin3e50_btrain lin3e203_ret lin3e209_supply lin3e216_room lin3e9_inv lin3e115_entry lin3e360_open lin3e359_return lin3e359_end lin3e233_mark lin3e233_train lin3e222_child lin3e222_guard lin3e366_train lin3e365_merge lin3e220_merge lin3e359_scale lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition spanD ka:= next_size (P0K ka)-2.
Definition depthD ka:=sizeD (above ka) (spanD ka).
Lemma scalesD ka : scales3 (above ka) (spanD ka).
Proof. unfold scales3,above,childWidth,PK,spanD,next_size,end_size,tsize,P0K. lia. Qed.
Lemma shapeD m R h : suffix12 m R h =
 trainR (dts (S (S (spanD (S m+2))))) (Db *> [S0]^^h *> R).
Proof.
 unfold suffix12,trainE. replace (next_size (P0K (S m+2))-1) with
 (S (spanD (S m+2))) by (unfold spanD,next_size;lia). reflexivity.
Qed.
Definition postD m Fb R a y f :=
 let ka:=S m+2 in let i:=i8K ka a in
 lin3w_wipe.CHr (ls (from_index m Fb 12) (btoks (kept ka i))) [2;y] [Tp] (end_train (depthD ka) f R).
Lemma depth_formula ka : 5*depthD ka=13*next_size (P0K ka)+20.
Proof. unfold depthD,sizeD,z3,above,childWidth,spanD,next_size,end_size,tsize,PK. lia. Qed.
Lemma depth_six : Z.of_nat (depthD 6)=408217%Z.
Proof.
 pose proof (f_equal Z.of_nat (depth_formula 6)) as E.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,scale_six in E. lia.
Qed.
Lemma reserve_D n m a : Z.of_nat n=157005%Z -> Z.of_nat m=408217%Z ->
 (408220+16<=a)%N -> (power n+2*power m<=3*p4 (N.to_nat a-16))%Z.
Proof.
 intros E M A. unfold power. rewrite <-!p4_eq.
 pose proof (compare_p4 (n+3) (N.to_nat a-16) ltac:(lia)).
 pose proof (compare_p4 (m+3) (N.to_nat a-16) ltac:(lia)). lia.
Qed.
Local Opaque power lin3e93_sweep.p4.
