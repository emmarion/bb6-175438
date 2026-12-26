From BusyCoq Require Helper.
From L3 Require lin3b1_jump lin3c3_marker lin3d25_train lin3e115_entry lin3e190_merge lin3e194_cut lin3e203_ret lin3e212_edge lin3e213_contact lin3e213_pair lin3e213_train lin3e214_end lin3e214_five lin3e215_cut lin3e215_five lin3e216_gap lin3e51_wake lin3e93_sweep lin3r13_psi lin3t_round.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3c3_marker lin3e190_merge lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_train lin3e203_ret lin3e213_pair lin3e212_edge lin3e115_entry lin3e214_end lin3e214_five lin3e215_cut lin3e216_gap lin3e215_five lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition oddU q d := (d+psi (FO q tE) 0)%Z.
Definition oddValue q d := (oddU q d-bias [0%nat] q tE)%Z.
Definition PairInvO q p d B l r c :=
 let F:=FO q tE in let U:=oddU q d in let j:=stopAt F U in
 Result F U B /\ (LpN q+1<j)%N /\ (0<d)%Z /\
 (p4 p+16*Z.of_nat q+24<=oddValue q d)%Z /\
 c=boundary F U B l (trainR (dts p) r).
Definition newDebt q p d y :=
 deficit (familyO (p+q)) (posO (p+q) (trainOut q p d) y).
Theorem next_contact q p d B y t l h r :
 10<=p /\ p<=q<=2*p -> (2*value q d<3*p4 q)%Z ->
 1<=t -> t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 testO q p d B y ->
 PairInvO (S (p+q)) t (newDebt q p d y) (massO p B y) l (endpart h r)
   (stopO q p d B l y (mk6 *> end_train t h r)).
Proof.
 intros A H T L G R.
 pose proof (next_reserve _ _ _ _ _ A H L G) as X.
 pose proof (four_pos t).
 pose proof (high_index (p+q) (trainOut q p d) y (massO p B y) R ltac:(lia)) as J.
 unfold PairInvO,oddValue. cbv zeta.
 assert (E:oddU (S (p+q)) (newDebt q p d y)=posO (p+q) (trainOut q p d) y)
  by (unfold oddU,newDebt,deficit,familyO;ring).
 rewrite E. split;[exact R|]. split;[exact J|]. split.
 - unfold newDebt. unfold testO,Result in R. cbv zeta in R.
   destruct R as (_ & _ & _ & [Z|Z]);lia.
 - split;[unfold posO;lia|]. unfold stopO. rewrite split_train by exact T. reflexivity.
Qed.
Definition height ka := countT ka+sizeM ka.
Lemma two_inputs ka a v rho n l y t h r :
 3<=ka -> EntryOKb ka a=true ->
 1<=t -> t+4<=height ka -> (Z.of_nat y<=p4 (height ka))%Z ->
 landed ka a v rho n y ->
 PairInvO (S (height ka)) t (newDebt (sizeM ka) (countT ka) (margin ka a v) y)
   (massO (countT ka) (total ka a v rho n) y)
   (waiting ka a l) (endpart h r)
   (stopped ka a v rho n l y (mk6 *> end_train t h r)).
Proof.
 intros K A L D G J.
 exact (next_contact _ _ _ _ _ _ _ _ _
    (train_sizes ka K) (high ka a v K A) L D G J).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K sizeM lin3e209_supply.tsize lin3e35_kap.PK firstT.
